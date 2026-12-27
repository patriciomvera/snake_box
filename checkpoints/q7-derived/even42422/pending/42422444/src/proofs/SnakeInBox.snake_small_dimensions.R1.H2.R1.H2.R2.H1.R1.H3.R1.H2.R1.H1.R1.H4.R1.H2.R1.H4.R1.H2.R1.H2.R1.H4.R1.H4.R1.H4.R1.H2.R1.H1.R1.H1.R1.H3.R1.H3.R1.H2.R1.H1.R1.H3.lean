import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39238 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372076526007534436538) (lf 1126007667169984520) (lf 1138821)) (node (lf 12215238823) (lf 1117002671837872200) (lf 8560172053591711318066) (lf 12215238823)) (node (lf 114912455614661) (lf 9372080988917983051816) (lf 114912455614661) (lf 114912455614661)) (node (lf 14832853149) (lf 1157506477490077708) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046286980775231620) (lf 3408145) (lf 9076491716680959082510) (lf 7527046286980775231620)) (node (lf 1089973376620331187) (lf 9150404794865009737744) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 100949364644900102929432590) (lf 9298140893534214635566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443547845) (lf 1107974028952256532) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 3227973) (lf 7231925398996240449556) (lf 99516339658901)) (node (lf 34638576115739) (lf 7895918118056491204636) (lf 34638576115739) (lf 34638576115739)) (node (lf 51132995510293) (lf 7896107285733515526202) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735727) (lf 17248993398) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237069845) (lf 3539313) (lf 127554489745446) (lf 51129237069845)) (node (lf 466993) (lf 7600833264370896437278) (lf 466993) (lf 466993)) (node (lf 14564384981) (lf 9150566958536455831630) (lf 14564384981) (lf 14564384981)) (node (lf 66528440148023) (lf 891789696731021320) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 319503) (lf 2089087) (lf 6567707499954620760076) (lf 319503)) (node (lf 1417261) (lf 6420169578360718196752) (lf 8560199085085080240196) (lf 1417261)) (node (lf 1486246156383649867) (lf 9150395803058917769260) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 6375989279) (lf 1098966829160628236) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198828687) (lf 3277083) (lf 127552879132686) (lf 113811198828687)) (node (lf 134702322573461) (lf 9150539902853831098384) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191291231262545068174) (lf 7822320306140008218676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835899561) (lf 1157552657918656538) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282224793) (lf 3457357) (lf 7231871359099246788634) (lf 12282224793)) (node (lf 1126003273486450842) (lf 6862972507520915324956) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 119311307415701) (lf 9150539925943575281722) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 1044942876494856260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8117414157133615939724) (lf 3219847) (lf 9002920926362240368678) (lf 8117414157133615939724)) (node (lf 1450145) (lf 8043600158137004769310) (lf 1450145) (lf 1450145)) (node (lf 52232909905995) (lf 9372081014206750490710) (lf 52232909905995) (lf 52232909905995)) (node (lf 1117028513516011702) (lf 882786895388639240) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 10403045515) (lf 9445881521099734106334) (lf 115458116829196) (lf 10403045515)) (node (lf 1071961176731410598) (lf 8043492064049366286352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679437) (lf 8855337969871575646252) (lf 1679437) (lf 1679437)) (node (lf 778273) (lf 1157552657113350158) (lf 778273) (lf 778273))) (node (node (lf 82209907429036952849055752) (lf 3424553) (lf 9076680867865308987406) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 8043492068447412797464) (lf 12416639143) (lf 12416639143)) (node (lf 14027448525) (lf 9150539922645040398388) (lf 14027448525) (lf 14027448525)) (node (lf 7449960523) (lf 1157559255793827878) (lf 7449960523) (lf 7449960523))) (node (node (lf 84628054252200188107194376) (lf 3424599) (lf 7748434236359582302234) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 8043618171436002656284) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215151174) (lf 8855355999663247949896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 945866983227408458) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843104910) (lf 3506559) (lf 127556503011396) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 8043699237328807100446) (lf 125907840344261) (lf 125907840344261)) (node (lf 121510733439131) (lf 137449759055994) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238745) (lf 11140382728) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 112710479093899) (lf 3285391) (lf 9076743917160580661260) (lf 112710479093899)) (node (lf 11879702673) (lf 7895981161854204739600) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989769868) (lf 9150666019036560490540) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1777873) (lf 882786895388745748) (lf 1777873) (lf 1777873))) (node (node (lf 14161240211) (lf 3424567) (lf 8559982885914686996500) (lf 14161240211)) (node (lf 3825541145) (lf 7600959361861928157208) (lf 3825541145) (lf 3825541145)) (node (lf 185823505596499) (lf 9150503894947532996662) (lf 185823505596499) (lf 185823505596499)) (node (lf 1639371844128178220) (lf 17248632906) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 120407060603027) (lf 3260771) (lf 7748542322750639390746) (lf 120407060603027)) (node (lf 8523341855) (lf 9298113862040845713436) (lf 8523341855) (lf 8523341855)) (node (lf 135804653068487) (lf 9150539935839179931724) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028021) (lf 1157559260223012968) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12148121733) (lf 981891931754414110) (lf 135253487173706) (lf 12148121733)) (node (lf 5839118407) (lf 9372080983420424912926) (lf 5839118407) (lf 5839118407)) (node (lf 9224362949183415074970) (lf 107762944606216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204713140411) (lf 16375513096) (lf 140204713140411) (lf 140204713140411))))) (node (node (node (node (lf 1597579) (lf 8389615709) (lf 1044946171204288520) (lf 1597579)) (node (lf 57727649128457) (lf 1080980471888609364) (lf 7453376416366379712562) (lf 57727649128457)) (node (lf 128107668906183) (lf 8855220876281263800364) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980353229) (lf 9395511308) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603766799) (lf 3522833) (lf 7231871352502177021966) (lf 25840603766799)) (node (lf 1482805) (lf 8855274904083629555728) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 7600878312461798129716) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642313) (lf 1157516374034399258) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626117) (lf 3211591) (lf 8560090972305744085012) (lf 99516339626117)) (node (lf 11585104751533025091610) (lf 9297870667660967264284) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 102762974726248130400632852) (lf 8043699252721969889338) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407411798191) (lf 882803394304573490) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 85837127663781805736280076) (lf 3162487) (lf 137450094542886) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 8043564129339985739806) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 9372026966613175435342) (lf 14564368585) (lf 14564368585)) (node (lf 1684412239320891446) (lf 747675606019325960) (lf 1684412239320891446) (lf 1684412239320891446)))) (node (node (node (lf 2751602697) (lf 69827243663455) (lf 9002677717688710758412) (lf 2751602697)) (node (lf 103365905588364) (lf 7600761199080276983824) (lf 9224317900536851087428) (lf 103365905588364)) (node (lf 129206509478091) (lf 9150404810258172526636) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114587355) (lf 1157506477624295438) (lf 17114587355) (lf 17114587355))) (node (node (lf 927837191354318991) (lf 3391773) (lf 137448483930126) (lf 927837191354318991)) (node (lf 12685058197) (lf 9298275985030361579536) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092016033906830) (lf 8855355988668131672116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789159081) (lf 1157560354500165658) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429708435) (lf 3490127) (lf 97866870046746) (lf 14429708435)) (node (lf 4094124077) (lf 6862999529118679597084) (lf 4094124077) (lf 4094124077)) (node (lf 9003002018649834406084) (lf 9371909862027747311674) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731607728) (lf 1098986072023400516) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 52228882915343) (lf 3375485) (lf 9224443984833743274022) (lf 52228882915343)) (node (lf 1614019) (lf 7527109338470707314718) (lf 1614019) (lf 1614019)) (node (lf 52232909840411) (lf 9298276025712291807322) (lf 52232909840411) (lf 52232909840411)) (node (lf 66528440393833) (lf 1044916484389896200) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1155085) (lf 9445881518900173848766) (lf 135249326424076) (lf 1155085)) (node (lf 3288719405) (lf 9371657637358869921808) (lf 3288719405) (lf 3288719405)) (node (lf 5167947789) (lf 8043699245025388494892) (lf 5167947789) (lf 5167947789)) (node (lf 1056857) (lf 1157559254183215118) (lf 1056857) (lf 1056857))) (node (node (lf 936836693155233932) (lf 3391789) (lf 9002920913168100835342) (lf 936836693155233932)) (node (lf 135801968418983) (lf 6641602569237720039448) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027432137) (lf 9150566944242804670516) (lf 14027432137) (lf 14027432137)) (node (lf 16846250187) (lf 11945787425) (lf 16846250187) (lf 16846250187))) (node (node (lf 1269787) (lf 3539291) (lf 7453367395972985421850) (lf 1269787)) (node (lf 16980091053) (lf 9371783744745506291740) (lf 16980091053) (lf 16980091053)) (node (lf 119311441748167) (lf 8855392028460266979400) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 1071967772794011722) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270361) (lf 900827138058944536) (lf 137452107808836) (lf 270361)) (node (lf 117111747289221) (lf 8043708244528061857822) (lf 117111747289221) (lf 117111747289221)) (node (lf 138003676356819) (lf 88520215609352) (lf 138003676356819) (lf 138003676356819)) (node (lf 2056315) (lf 909818389160312840) (lf 2056315) (lf 2056315)))) (node (node (node (lf 112709673787525) (lf 3482023) (lf 9076897039547911536652) (lf 112709673787525)) (node (lf 16174686381) (lf 9297933711458680799248) (lf 16174686381) (lf 16174686381)) (node (lf 61028331806795) (lf 8043618181331607306286) (lf 61028331806795) (lf 61028331806795)) (node (lf 1712289) (lf 1157533965818052628) (lf 1712289) (lf 1712289))) (node (node (lf 46731190542357) (lf 3391803) (lf 91269397528596) (lf 46731190542357)) (node (lf 12416639145) (lf 9372026936926361485336) (lf 12416639145) (lf 12416639145)) (node (lf 133605361377491) (lf 9298086854736732602422) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826572574799) (lf 17248698450) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120407194820747) (lf 3211625) (lf 9076707896060143026202) (lf 120407194820747)) (node (lf 17114325179) (lf 9150566931048665137180) (lf 17114325179) (lf 17114325179)) (node (lf 9076798002144061571270) (lf 8855419052257054507084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461525) (lf 1157559260625666158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 98967590600836) (lf 954870335466537012) (lf 134154512400466) (lf 98967590600836)) (node (lf 113263121064130) (lf 9371765736944066543656) (lf 113263121064130) (lf 113263121064130)) (node (lf 6241869901) (lf 141300800765960) (lf 6241869901) (lf 6241869901)) (node (lf 140204578857179) (lf 891810587452260360) (lf 140204578857179) (lf 140204578857179))))) (node (node (node (node (lf 1155205) (lf 114852675792889672658288700) (lf 1126010965704917000) (lf 1155205)) (node (lf 11879653543) (lf 1144046259834699888) (lf 9076689894855773044786) (lf 11879653543)) (node (lf 972891882211819716) (lf 6862999537914772619308) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 6376087639) (lf 882794047046451212) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863667727) (lf 3293461) (lf 9002758783581515202574) (lf 43433863667727)) (node (lf 11363716799950966136852) (lf 7600959357463881646096) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 131405532717255) (lf 9371765743541136310324) (lf 131405532717255) (lf 131405532717255)) (node (lf 1621361844068098120) (lf 801729254693158938) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7822122132367603810436) (lf 3457353) (lf 9076680871163843870740) (lf 7822122132367603810436)) (node (lf 105015911276699) (lf 6641602571436743295004) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311307530389) (lf 7822347331036307374138) (lf 119311307530389) (lf 119311307530389)) (node (lf 1080995317913600174) (lf 1157552659529269298) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 121506572230805) (lf 3375481) (lf 7305793449980110340134) (lf 121506572230805)) (node (lf 2105535) (lf 8043591150937750011934) (lf 2105535) (lf 2105535)) (node (lf 14564270233) (lf 9298140914424935563348) (lf 14564270233) (lf 14564270233)) (node (lf 140204444672215) (lf 891790796242665480) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 22541666230281) (lf 115457138711704186634747966) (lf 7305604284502109274124) (lf 22541666230281)) (node (lf 97318524477583) (lf 6346391609265000529936) (lf 8560199086184591867974) (lf 97318524477583)) (node (lf 129206375243915) (lf 8043618180232095678508) (lf 129206375243915) (lf 129206375243915)) (node (lf 14967038111) (lf 9529729038) (lf 14967038111) (lf 14967038111))) (node (node (lf 26939175854093) (lf 3522845) (lf 8781451897892126474254) (lf 26939175854093)) (node (lf 1499191) (lf 6862891440528599253016) (lf 1499191) (lf 1499191)) (node (lf 7583965263) (lf 7822347327737772490804) (lf 7583965263) (lf 7583965263)) (node (lf 1080992018976014504) (lf 17248337958) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117658348617874) (lf 3227987) (lf 115459056353306) (lf 117658348617874)) (node (lf 8389107765) (lf 9371756723147742019612) (lf 8389107765) (lf 8389107765)) (node (lf 9003002017000365523092) (lf 9371927876426256826426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 1157536168196784198) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572614550798350) (lf 3473789) (lf 115460666966066) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 8043618172535514284062) (lf 1613893) (lf 1613893)) (node (lf 67626072694811) (lf 9372063014101892137072) (lf 67626072694811) (lf 67626072694811)) (node (lf 113643749955258445950943320) (lf 882790193923571720) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 42334217805837) (lf 1056889) (lf 7453367388276404027404) (lf 42334217805837)) (node (lf 3288703017) (lf 7822176171160722800656) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849541) (lf 8855364991469339918380) (lf 121509793849541) (lf 121509793849541)) (node (lf 1827033) (lf 693635715132768276) (lf 1827033) (lf 1827033))) (node (node (lf 1220755) (lf 3277107) (lf 9076870019049658892302) (lf 1220755)) (node (lf 9076653869361651925158) (lf 8043591147639215128600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027399313) (lf 9372026952319524274228) (lf 14027399313) (lf 14027399313)) (node (lf 8389484621) (lf 13154656324) (lf 8389484621) (lf 8389484621))) (node (node (lf 50031738740763) (lf 3440993) (lf 9076680874462378754074) (lf 50031738740763)) (node (lf 4228341807) (lf 7822338307344378200092) (lf 4228341807) (lf 4228341807)) (node (lf 14564384967) (lf 8855419050058031251528) (lf 14564384967) (lf 14564384967)) (node (lf 1675405039931916340) (lf 1157562556744679498) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1319065) (lf 878288799225069596) (lf 130855172161606) (lf 1319065)) (node (lf 7822338331541218279556) (lf 8043744273325080887326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 138003407855819) (lf 141297176444936) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243499579) (lf 1125991174495322120) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 95118293049477) (lf 3211529) (lf 9002677718788222386190) (lf 95118293049477)) (node (lf 1466419) (lf 8043564121643404345360) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 7600959373956556062766) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990885) (lf 945837294265974804) (lf 1990885) (lf 1990885))) (node (node (lf 1243039678521868309) (lf 3408193) (lf 108861583835156) (lf 1243039678521868309)) (node (lf 12416622745) (lf 6420178592157042720796) (lf 12416622745) (lf 12416622745)) (node (lf 8929206032956583854226) (lf 9371900852629469298742) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13503584177088541573198) (lf 15972810785) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 8043492070650799079562) (lf 3162479) (lf 9076843004048964386842) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 9372026939125384740892) (lf 12819226783) (lf 12819226783)) (node (lf 8120901719) (lf 9372026965513663807564) (lf 8120901719) (lf 8120901719)) (node (lf 9298276040563618513076) (lf 1126034058066739316) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125356406571140) (lf 954870335600754742) (lf 134155988795496) (lf 125356406571140)) (node (lf 57729259987013) (lf 8043681228427855724584) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389369941) (lf 134151224066056) (lf 8389369941) (lf 8389369941)) (node (lf 140204578660539) (lf 1071954575231434760) (lf 140204578660539) (lf 140204578660539))))) (node (node (node (node (lf 1613957) (lf 139104664395965) (lf 7305550241306580729868) (lf 1613957)) (node (lf 128105521160359) (lf 5829855753602429288464) (lf 9002956961756329164850) (lf 128105521160359)) (node (lf 1044953874766045380) (lf 7822230229749414133804) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 6376054863) (lf 1157536164304470028) (lf 6376054863) (lf 6376054863))) (node (node (lf 113811198713999) (lf 3473689) (lf 107761669537806) (lf 113811198713999)) (node (lf 12685058227) (lf 9371864802941729341456) (lf 12685058227) (lf 12685058227)) (node (lf 131406606491847) (lf 8855274923874838855732) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905372803301) (lf 1157533966220705818) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7822230220957885309060) (lf 3260747) (lf 9224416953340374351892) (lf 7822230220957885309060)) (node (lf 855787295844221082) (lf 8043555121041219354652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134704470319301) (lf 9298086856935755857978) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211049) (lf 1157533969039278148) (lf 7584211049) (lf 7584211049))) (node (node (lf 121508719730837) (lf 3473785) (lf 9002893904764476096550) (lf 121508719730837)) (node (lf 2105533) (lf 6863008537417445982238) (lf 2105533) (lf 2105533)) (node (lf 51133398278219) (lf 9298276022413756923988) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310421687) (lf 1125977980355592200) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9740205152083657228297) (lf 140204578889967) (lf 97865930522636) (lf 9740205152083657228297)) (node (lf 131404458746023) (lf 7379409277394614468624) (lf 9224317901636362715206) (lf 131404458746023)) (node (lf 8043708269824413548682) (lf 7527172396562072010796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 778333) (lf 1157533965415399438) (lf 778333) (lf 778333))) (node (node (lf 44531361882121) (lf 3473695) (lf 7453367389375915655182) (lf 44531361882121)) (node (lf 11437512784544570728486) (lf 6641539518842936737816) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5436448785) (lf 9150512901047276126260) (lf 5436448785) (lf 5436448785)) (node (lf 909419) (lf 945847192018108454) (lf 909419) (lf 909419))) (node (node (lf 1253401) (lf 3391829) (lf 135250265948186) (lf 1253401)) (node (lf 12685107381) (lf 7527109337371195686940) (lf 12685107381) (lf 12685107381)) (node (lf 65426915254355) (lf 9298276008120105762874) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880243) (lf 1098987171535028294) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579355) (lf 3383707) (lf 137450899849266) (lf 14966579355)) (node (lf 178125984563269) (lf 9371783745845017919518) (lf 178125984563269) (lf 178125984563269)) (node (lf 104576584825608357357961242) (lf 88520619204628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 1071941381091704840) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1207006484530167821) (lf 2105593) (lf 9076689873965052117004) (lf 1207006484530167821)) (node (lf 7583703081) (lf 6862963493724590800912) (lf 7583703081) (lf 7583703081)) (node (lf 121509793800333) (lf 9298113870836938735660) (lf 121509793800333) (lf 121509793800333)) (node (lf 1810649) (lf 10805739540) (lf 1810649) (lf 1810649))) (node (node (lf 1269907) (lf 3391797) (lf 6125012668180596998164) (lf 1269907)) (node (lf 8120639543) (lf 9371765728147973521432) (lf 8120639543) (lf 8120639543)) (node (lf 50033618231379) (lf 8043618185729653817398) (lf 50033618231379) (lf 50033618231379)) (node (lf 7583932461) (lf 13288611910) (lf 7583932461) (lf 7583932461))) (node (node (lf 87421711769739) (lf 3539297) (lf 8560181047596826542106) (lf 87421711769739)) (node (lf 4228309023) (lf 9371864809538799108124) (lf 4228309023) (lf 4228309023)) (node (lf 14967038163) (lf 7896134317226884448332) (lf 14967038163) (lf 14967038163)) (node (lf 139104664576213) (lf 1157559258746617938) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15369347241) (lf 900827138327379996) (lf 115462277578826) (lf 15369347241)) (node (lf 1630279) (lf 9371927861033094037534) (lf 1630279) (lf 1630279)) (node (lf 9224371956933029675210) (lf 270344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13946306040904549089338) (lf 13556596744) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 6346382602072256233604) (lf 3178765) (lf 7305604285601620901902) (lf 6346382602072256233604)) (node (lf 168229171806259) (lf 8855247882485865283600) (lf 168229171806259) (lf 168229171806259)) (node (lf 61028197523471) (lf 9298077843139431333934) (lf 61028197523471) (lf 61028197523471)) (node (lf 133056612303042) (lf 1071945231933227028) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 117108257235091) (lf 3522881) (lf 130851816718356) (lf 117108257235091)) (node (lf 16711622809) (lf 7379409283991684235292) (lf 16711622809) (lf 16711622809)) (node (lf 64327135158341) (lf 9298276005921082507318) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203907735787) (lf 16375881844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8043618172539877081226) (lf 3309935) (lf 107763280150566) (lf 8043618172539877081226)) (node (lf 516153) (lf 6420241643651337650206) (lf 516153) (lf 516153)) (node (lf 5973385241) (lf 8043735292514105196622) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040562678857908) (lf 666609712007053320) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100617059377319) (lf 981891933633462330) (lf 137454926381166) (lf 100617059377319)) (node (lf 57729259970569) (lf 9371864816135868874792) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389369885) (lf 141304022384648) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034555501134010) (lf 1044942872669356040) (lf 9372081034555501134010) (lf 9372081034555501134010)))))) (node (node (node (node (node (lf 1204357) (lf 2072701) (lf 909835981346619400) (lf 1204357)) (node (lf 1384489) (lf 1144026468625399884) (lf 8781532982476628590642) (lf 1384489)) (node (lf 119310502125765) (lf 6641611587432091074604) (lf 119310502125765) (lf 119310502125765)) (node (lf 14832804045) (lf 1157509776025010188) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980976582788) (lf 3440913) (lf 9224065669270903930894) (lf 7527046286980976582788)) (node (lf 1089971177462849682) (lf 9371765723749927010320) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912858300615) (lf 9298239972726016966702) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007269) (lf 1157560354097512468) (lf 2007269) (lf 2007269))) (node (node (lf 117108525703317) (lf 3260741) (lf 7305712375291212873748) (lf 117108525703317)) (node (lf 67624193450011) (lf 8043492070646436053020) (lf 67624193450011) (lf 67624193450011)) (node (lf 64327135043605) (lf 8043681238323460374586) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191861423) (lf 16778215457) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 33537051025421) (lf 3178869) (lf 130853024677926) (lf 33537051025421)) (node (lf 1056825) (lf 8043555122140730982430) (lf 1056825) (lf 1056825)) (node (lf 14564384969) (lf 9298140911126400680014) (lf 14564384969) (lf 14564384969)) (node (lf 69826975031351) (lf 909804095508938760) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 581647) (lf 69827243729007) (lf 7453151215494289850380) (lf 581647)) (node (lf 1351112876781576204) (lf 6641530507245635469328) (lf 9002920942854914785348) (lf 1351112876781576204)) (node (lf 1486246157188956235) (lf 9297969755648862617644) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8523603999) (lf 1157559254048997388) (lf 8523603999) (lf 8523603999))) (node (node (lf 783713206245908618) (lf 3293467) (lf 130851414065166) (lf 783713206245908618)) (node (lf 12416622741) (lf 9298113855443775946768) (lf 12416622741) (lf 12416622741)) (node (lf 8781587041621250719886) (lf 8855337974269622157364) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 128108474212521) (lf 1157555956453589018) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429708441) (lf 3539277) (lf 7305658335394219212826) (lf 14429708441)) (node (lf 1126004372998078618) (lf 7527055294175667142684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134705007206597) (lf 9298113878533520130106) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074417) (lf 1157552660737228868) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8117414157133615890572) (lf 3244411) (lf 9076707902657212792870) (lf 8117414157133615890572)) (node (lf 2105521) (lf 9297978755151535980574) (lf 2105521) (lf 2105521)) (node (lf 67626341195859) (lf 9150666044325327929434) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144050661371592886) (lf 891794094777597960) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 13624270987) (lf 9445881521099734106302) (lf 127552744914956) (lf 13624270987)) (node (lf 1071961176731410574) (lf 8855148803294062952464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5167996997) (lf 9150485875051465343020) (lf 5167996997) (lf 5167996997)) (node (lf 761945) (lf 1071945231530573838) (lf 761945) (lf 761945))) (node (node (lf 97316511015053) (lf 3457321) (lf 9224254820455253835790) (lf 97316511015053)) (node (lf 105015642841255) (lf 9150296712871999160344) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027448521) (lf 9298113875234985246772) (lf 14027448521) (lf 14027448521)) (node (lf 8255266891) (lf 1157560355305472038) (lf 8255266891) (lf 8255266891))) (node (node (lf 12416393365) (lf 3359067) (lf 8560090975604278968346) (lf 12416393365)) (node (lf 12685058205) (lf 8855274910680699322396) (lf 12685058205) (lf 12685058205)) (node (lf 12617996333166656897094) (lf 9298077857433082495048) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2007157) (lf 1157540566511796298) (lf 2007157) (lf 2007157))) (node (node (lf 1318945) (lf 3539327) (lf 130855037943876) (lf 1318945)) (node (lf 112713432342661) (lf 8855355976573503766558) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003542139083) (lf 88520081375240) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 801731996492808200) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 112711552835723) (lf 3350935) (lf 9224317869750525509644) (lf 112711552835723)) (node (lf 16174686383) (lf 8043555114444149587984) (lf 16174686383) (lf 16174686383)) (node (lf 990904631520952460) (lf 9372026947921477763116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105561) (lf 882794047583322132) (lf 2105561) (lf 2105561))) (node (node (lf 14161436819) (lf 3506487) (lf 8781343814799604269076) (lf 14161436819)) (node (lf 8120639529) (lf 7896107267041817853976) (lf 8120639529) (lf 8120639529)) (node (lf 120410953392339) (lf 9371864823832450269238) (lf 120410953392339) (lf 120410953392339)) (node (lf 1639378441197944876) (lf 14093533217) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 102814874558603) (lf 3309923) (lf 8560199061995336056858) (lf 102814874558603)) (node (lf 12819325111) (lf 8043744272225569259548) (lf 12819325111) (lf 12819325111)) (node (lf 14967038151) (lf 9298113888429124780108) (lf 14967038151) (lf 14967038151)) (node (lf 136905641205973) (lf 1157560359734657128) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15369412781) (lf 878300894926897196) (lf 137452510462026) (lf 15369412781)) (node (lf 1468220762757857351) (lf 6641602578033813061672) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9224371956382669815962) (lf 141300398063624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067229403) (lf 16509747208) (lf 139105067229403) (lf 139105067229403))))) (node (node (node (node (lf 1597587) (lf 8389615677) (lf 1071967769371164680) (lf 1597587)) (node (lf 10920724719606218145800) (lf 1117009268907638868) (lf 7748524321546269409330) (lf 10920724719606218145800)) (node (lf 128107132035269) (lf 9297942734051098345516) (lf 128107132035269) (lf 128107132035269)) (node (lf 14832738461) (lf 10805673996) (lf 14832738461) (lf 14832738461))) (node (node (lf 43432789811215) (lf 3178773) (lf 7305658328797149446158) (lf 43432789811215)) (node (lf 64324987412501) (lf 9150422809263519252496) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858267791) (lf 7822239241346715402292) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528037642281) (lf 10335035418) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670533) (lf 3260743) (lf 9002812830075578630164) (lf 117108525670533)) (node (lf 103916399648923) (lf 9371657643955939688476) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974726248130400518164) (lf 8855355991966666555450) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203773255855) (lf 909824992068845618) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85837127663781805736230924) (lf 3211639) (lf 7231925408891845099558) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 6862999530218191224862) (lf 1564857) (lf 1564857)) (node (lf 16711885013) (lf 9298276019115222040654) (lf 16711885013) (lf 16711885013)) (node (lf 1684415537855774774) (lf 9529573384) (lf 1684415537855774774) (lf 1684415537855774774)))) (node (node (node (lf 4899086345) (lf 69827243663423) (lf 9224038646573628030988) (lf 4899086345)) (node (lf 1433647) (lf 7822122127965194256400) (lf 9224444001326417690692) (lf 1433647)) (node (lf 113813212455051) (lf 9371765739143089799212) (lf 113813212455051) (lf 113813212455051)) (node (lf 14967070879) (lf 725164211931660302) (lf 14967070879) (lf 14967070879))) (node (node (lf 927837191354310794) (lf 3440925) (lf 7231925395697705566222) (lf 927837191354310794)) (node (lf 16443220149) (lf 9372080975723843518480) (lf 16443220149) (lf 16443220149)) (node (lf 1712209) (lf 9150503893848021368884) (lf 1712209) (lf 1712209)) (node (lf 136904835670185) (lf 1157562553523453978) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429905043) (lf 3539279) (lf 107762474844186) (lf 14429905043)) (node (lf 4094124061) (lf 7822230220953321111580) (lf 4094124061) (lf 4094124061)) (node (lf 8117540287063797563540) (lf 8855419042361449857082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011328954544) (lf 1157559257807093828) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 52231030431771) (lf 3391869) (lf 107764085456946) (lf 52231030431771)) (node (lf 1630403) (lf 7600896314765679738910) (lf 1630403) (lf 1630403)) (node (lf 67626341195803) (lf 9372063002007264231514) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528440393817) (lf 1098959680723648520) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 24740957921293) (lf 2105473) (lf 137448349712396) (lf 24740957921293)) (node (lf 3288719401) (lf 6346436645261274316816) (lf 3288719401) (lf 3288719401)) (node (lf 100344237589254090412032012) (lf 9150503889449974857772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 729121) (lf 1107974028549603342) (lf 729121) (lf 729121))) (node (node (lf 7674638256168252850316) (lf 3359023) (lf 9224281842053018107918) (lf 7674638256168252850316)) (node (lf 16577388723) (lf 7822194189957278826520) (lf 16577388723) (lf 16577388723)) (node (lf 16174948557) (lf 9298140896832749518900) (lf 16174948557) (lf 16174948557)) (node (lf 137454927306954) (lf 11946696754) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 32437673631771) (lf 3318163) (lf 7748515301152875118618) (lf 32437673631771)) (node (lf 16980091037) (lf 7527172387765978988572) (lf 16980091037) (lf 16980091037)) (node (lf 135804250415315) (lf 9150539933640156676168) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 1157555959674814538) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270353) (lf 918841536568459288) (lf 111063962566726) (lf 270353)) (node (lf 125907840311429) (lf 8855364983772758523934) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245066907) (lf 141296773742600) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827377979483) (lf 1044926379994693640) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 95118293082253) (lf 3514795) (lf 81373390077966) (lf 95118293082253)) (node (lf 11879653521) (lf 6715398548333900709904) (lf 11879653521) (lf 11879653521)) (node (lf 44535523139599) (lf 8855274920576303972398) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445732885817342951584) (lf 909815645347594260) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46732801155093) (lf 3522875) (lf 9002758786880050085908) (lf 46732801155093)) (node (lf 12416639129) (lf 9372080980121890029592) (lf 12416639129) (lf 12416639129)) (node (lf 8929206034056162730178) (lf 8043735279319965663286) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69826572574767) (lf 15570108449) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073901723) (lf 3309929) (lf 8560235090792355086362) (lf 120409073901723)) (node (lf 12819292335) (lf 9298140883638609985564) (lf 12819292335) (lf 12819292335)) (node (lf 1777753) (lf 9298140910026889052236) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1126030759531855982) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125356406571176) (lf 1080971125033140276) (lf 135254024044626) (lf 125356406571176)) (node (lf 117661167575234) (lf 8043618178033072422952) (lf 117661167575234) (lf 117661167575234)) (node (lf 8389369947) (lf 127554154201096) (lf 8389369947) (lf 8389369947)) (node (lf 140204578857147) (lf 909824986230177800) (lf 140204578857147) (lf 140204578857147))))) (node (node (node (node (lf 13221601413) (lf 139105067245789) (lf 1126015363751493640) (lf 13221601413)) (node (lf 12416524455) (lf 1135043458626453624) (lf 9002920932959310135346) (lf 12416524455)) (node (lf 1044949476249747652) (lf 7379508371979579588652) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6376087631) (lf 882782501436162060) (lf 6376087631) (lf 6376087631))) (node (node (lf 87420906365067) (lf 3326229) (lf 9076545759876487626766) (lf 87420906365067)) (node (lf 12416622771) (lf 7822320286348798918672) (lf 12416622771) (lf 12416622771)) (node (lf 113813078204559) (lf 7600896326860307644468) (lf 113813078204559) (lf 113813078204559)) (node (lf 1621361844068098088) (lf 1157532866709061658) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7822230220957885309074) (lf 3539273) (lf 7453376399873705295892) (lf 7822230220957885309074)) (node (lf 138001528610995) (lf 6862963500321660567580) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510330785989) (lf 8043708259921224646714) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144046262788145326) (lf 1157559256599134258) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 103914386186381) (lf 3408249) (lf 7453367402570055188518) (lf 103914386186381)) (node (lf 1548473) (lf 8855247890182446678046) (lf 1548473) (lf 1548473)) (node (lf 16711884953) (lf 9150666041026793046100) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672183) (lf 909805195020582920) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 40133852274697) (lf 115457138711704186634616894) (lf 7748326142271943819276) (lf 40133852274697)) (node (lf 131403519221927) (lf 6641539514444890226704) (lf 9002920943954426413126) (lf 131403519221927)) (node (lf 129207314800843) (lf 8855274919476792344620) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114587343) (lf 10805690382) (lf 17114587343) (lf 17114587343))) (node (node (lf 44531361898509) (lf 3359007) (lf 9002812826777043746830) (lf 44531361898509)) (node (lf 65424633258023) (lf 7600761203478323494936) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436465169) (lf 7896134304032744914996) (lf 5436465169) (lf 5436465169)) (node (lf 1117020815994978472) (lf 882796797234806822) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117659959230610) (lf 3277139) (lf 127553684439066) (lf 117659959230610)) (node (lf 4094009373) (lf 6863008536317934354460) (lf 4094009373) (lf 4094009373)) (node (lf 9003002018649834291348) (lf 9150666026733141884986) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 1044943976006484038) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613844549646) (lf 3506557) (lf 130853829984306) (lf 10551960982613844549646)) (node (lf 46734412161093) (lf 8855274911780210950174) (lf 46734412161093) (lf 46734412161093)) (node (lf 67626072629275) (lf 9372081028500401651824) (lf 67626072629275) (lf 67626072629275)) (node (lf 113643749955258445950812216) (lf 891797393312530440) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1206988891270283277) (lf 1056881) (lf 9076680866765797359628) (lf 1206988891270283277)) (node (lf 3288702993) (lf 9150341744470226436112) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 9371873825534146887724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1827025) (lf 747686058761961492) (lf 1827025) (lf 1827025))) (node (node (lf 10403094675) (lf 3309875) (lf 9224443971639603740686) (lf 10403094675)) (node (lf 3825655861) (lf 9297969744653746339864) (lf 3825655861) (lf 3825655861)) (node (lf 16174948497) (lf 9298276004821570879540) (lf 16174948497) (lf 16174948497)) (node (lf 8389484589) (lf 17248583748) (lf 8389484589) (lf 8389484589))) (node (node (lf 1270064574955225115) (lf 3473761) (lf 9224254827052323602458) (lf 1270064574955225115)) (node (lf 4228341791) (lf 8043699236229295472668) (lf 4228341791) (lf 4228341791)) (node (lf 16577667287) (lf 9372026963314640552008) (lf 16577667287) (lf 16577667287)) (node (lf 1675407238955171892) (lf 1044950573076250706) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1319057) (lf 878300893853155356) (lf 134153707094086) (lf 1319057)) (node (lf 8412634141899923931268) (lf 8855419026968287068190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 120410684874907) (lf 141297579147272) (lf 120410684874907) (lf 120410684874907)) (node (lf 67627146502203) (lf 11945787400) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 112710479093893) (lf 3227913) (lf 6125012664882062114830) (lf 112710479093893)) (node (lf 32439284441139) (lf 6715425569931664982032) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 8855337970971087274030) (lf 52232104534031) (lf 52232104534031)) (node (lf 1876163) (lf 1157540562887917588) (lf 1876163) (lf 1876163))) (node (node (lf 1243039680132481045) (lf 3440961) (lf 111060607123476) (lf 1243039680132481045)) (node (lf 16711622837) (lf 6641539521041959993372) (lf 16711622837) (lf 16711622837)) (node (lf 8929206034056095482002) (lf 9298140897932261146678) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13503584177088541573166) (lf 15973228654) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 8043618172539944263826) (lf 3211631) (lf 9003083049351756234778) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 5973401625) (lf 9298276018015710412876) (lf 5973401625) (lf 5973401625)) (node (lf 9298276040563618382004) (lf 1157562559563251828) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368103) (lf 1135014320695902262) (lf 135255500439656) (lf 1368103)) (node (lf 40136939708425) (lf 7822338313941447966760) (lf 40136939708425) (lf 40136939708425)) (node (lf 6241820701) (lf 141303619682312) (lf 6241820701) (lf 6241820701)) (node (lf 138005018534075) (lf 1098976173398310920) (lf 138005018534075) (lf 138005018534075))))) (node (node (node (node (lf 122889) (lf 1153060609606975708) (lf 8559928838321111941132) (lf 122889)) (node (lf 15637815465) (lf 7379382255796850196496) (lf 7453376426261984362564) (lf 15637815465)) (node (lf 1663051) (lf 7896017206044386557996) (lf 1663051) (lf 1663051)) (node (lf 8523604055) (lf 945844441829752844) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938911371) (lf 3490073) (lf 108861181181966) (lf 96217938911371)) (node (lf 134702859460787) (lf 7896134284241535614992) (lf 134702859460787) (lf 134702859460787)) (node (lf 122609439662223) (lf 9150422829054728552500) (lf 122609439662223) (lf 122609439662223)) (node (lf 132506789388489) (lf 909811795781828634) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671562899) (lf 3293515) (lf 9003083046053221351444) (lf 10671562899)) (node (lf 1126004373065261234) (lf 9297933718055750565916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 117112149942421) (lf 9371873833230728282170) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161841) (lf 1157536168062566468) (lf 7584161841) (lf 7584161841))) (node (node (lf 6936696433977169445004) (lf 3506553) (lf 9076680881059448520742) (lf 6936696433977169445004)) (node (lf 1515697) (lf 7527091324072197799966) (lf 1515697) (lf 1515697)) (node (lf 51133398278171) (lf 9372081013107238862932) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310192311) (lf 693635708220506120) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 9597722763) (lf 140204578824415) (lf 107761535320076) (lf 9597722763)) (node (lf 131403384938639) (lf 7526983229984559317008) (lf 9002956974950468698186) (lf 131403384938639)) (node (lf 8634004080183119200394) (lf 7822320301741961707564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 778329) (lf 909815644944941070) (lf 778329) (lf 778329))) (node (node (lf 82209907356971112272592904) (lf 3490079) (lf 8560172033800502018062) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 6862900447727854010392) (lf 101717107957927) (lf 101717107957927)) (node (lf 7583965257) (lf 9298086853637220974644) (lf 7583965257) (lf 7583965257)) (node (lf 1007723) (lf 1071947981584711718) (lf 1007723) (lf 1007723))) (node (node (lf 10330573015638421438472) (lf 3424597) (lf 7231925402294775332890) (lf 10330573015638421438472)) (node (lf 12685107373) (lf 7600896313666168111132) (lf 12685107373) (lf 12685107373)) (node (lf 52232641470535) (lf 9372062984415078187066) (lf 52232641470535) (lf 52232641470535)) (node (lf 16846315731) (lf 1157560357452955718) (lf 16846315731) (lf 16846315731))) (node (node (lf 105014032031887) (lf 3408255) (lf 108864805060676) (lf 105014032031887)) (node (lf 178126521434181) (lf 8043681222930297585694) (lf 178126521434181) (lf 178126521434181)) (node (lf 104576584825608357357895706) (lf 141300398063649) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 1098962979258581000) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 95117487743115) (lf 2105585) (lf 9224263826554996965388) (lf 95117487743115)) (node (lf 7583703057) (lf 7379472327789397770256) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769924) (lf 8855419034664868462636) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1810641) (lf 17248190484) (lf 1810641) (lf 1810641))) (node (node (lf 1466515) (lf 3424565) (lf 84672327663636) (lf 1466515)) (node (lf 3825639465) (lf 7822257240352062128152) (lf 3825639465) (lf 3825639465)) (node (lf 1522266157846528083) (lf 8855274924974350483510) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8389238829) (lf 17248600134) (lf 8389238829) (lf 8389238829))) (node (node (lf 102815008792731) (lf 3162467) (lf 9002902905366661087258) (lf 102815008792731)) (node (lf 8523341879) (lf 7896134290838605381660) (lf 8523341879) (lf 8523341879)) (node (lf 135804116164807) (lf 8855365009061525962828) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1157560358258262098) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12148088965) (lf 954870333855924252) (lf 127556905664586) (lf 12148088965)) (node (lf 47834058006599) (lf 9298239963929923944478) (lf 47834058006599) (lf 47834058006599)) (node (lf 8191345281055680184474) (lf 1318920) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204713140467) (lf 14093533192) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 7526974222789667537028) (lf 3244301) (lf 7453178238191565750286) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 9150395787665754980368) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465414) (lf 8043708253324154880046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443580645) (lf 1098959680723755028) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670547) (lf 3547567) (lf 134150351650836) (lf 117108525670547)) (node (lf 1531963) (lf 7526983236581629083676) (lf 1531963) (lf 1531963)) (node (lf 46734814781461) (lf 9372062982216054931510) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090831) (lf 17248977012) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1286173) (lf 3457393) (lf 108862791794726) (lf 1286173)) (node (lf 516145) (lf 6641602572536254922782) (lf 516145) (lf 516145)) (node (lf 8120901705) (lf 9150539936938691559502) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 747674506507681800) (lf 2023543) (lf 2023543))) (node (node (lf 100067236446375) (lf 1080971125435793466) (lf 7305793456577180106802) (lf 100067236446375)) (node (lf 99135164195684672269221896) (lf 8855419032465845207080) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14832853205) (lf 725157614727577612) (lf 14832853205) (lf 14832853205)) (node (lf 9372081034555501002938) (lf 1071964470836232200) (lf 9372081034555501002938) (lf 9372081034555501002938)))))) (node (node (node (node (node (lf 1597573) (lf 8389615733) (lf 1098987168514752520) (lf 1597573)) (node (lf 57727649128487) (lf 954876383787122766) (lf 9002893911361545863218) (lf 57727649128487)) (node (lf 128106595147973) (lf 7527055302971760164908) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980353237) (lf 747686058225090572) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3457297) (lf 91268994875406) (lf 1171471)) (node (lf 1089973376486105234) (lf 7600896307069098344464) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131405666967755) (lf 9372026949020989390894) (lf 131405666967755) (lf 131405666967755)) (node (lf 1876165) (lf 1157562553120800788) (lf 1876165) (lf 1876165))) (node (node (lf 117108257235077) (lf 3293509) (lf 7453286327881157722132) (lf 117108257235077)) (node (lf 67623924949019) (lf 8855148809891132719132) (lf 67623924949019) (lf 67623924949019)) (node (lf 102762974726248130400632900) (lf 8855337977568157040698) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485263) (lf 16778535034) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85835946946058649289785356) (lf 3277173) (lf 134151559610406) (lf 85835946946058649289785356)) (node (lf 1056817) (lf 9371720695450234617886) (lf 1056817) (lf 1056817)) (node (lf 16711885015) (lf 9150666037728258162766) (lf 16711885015) (lf 16711885015)) (node (lf 1684415537923154006) (lf 666610811518697480) (lf 1684415537923154006) (lf 1684415537923154006)))) (node (node (node (lf 581671) (lf 69827243728991) (lf 7748299120674179547148) (lf 581671)) (node (lf 11879686285) (lf 6862891436130552741904) (lf 9076707919149887209540) (lf 11879686285)) (node (lf 1486246157188972619) (lf 9371756731943835041836) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 14967070935) (lf 1157562552583929868) (lf 14967070935) (lf 14967070935))) (node (node (lf 927828394321764490) (lf 3326235) (lf 134149948997646) (lf 927828394321764490)) (node (lf 16443187381) (lf 9150666003643397701648) (lf 16443187381) (lf 16443187381)) (node (lf 8781650092566125297806) (lf 9150485879449511854132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803273) (lf 1098966830100152346) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429905049) (lf 3359055) (lf 7453232287984164061210) (lf 14429905049)) (node (lf 1548349) (lf 7600842270470639566876) (lf 1548349) (lf 1548349)) (node (lf 121510330671253) (lf 8043744288718243676218) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 1157555959272161348) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302559) (lf 3277179) (lf 9224281855247157641254) (lf 1302559)) (node (lf 2105505) (lf 9371765731446508404766) (lf 2105505) (lf 2105505)) (node (lf 52232909905947) (lf 9298239996915272777818) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144050111280234678) (lf 909808493555515400) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13624369291) (lf 9445881521099733975230) (lf 130851279847436) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 9150296708473952649232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 7600977387255553949740) (lf 42336231399437) (lf 42336231399437)) (node (lf 761937) (lf 1157555955648282638) (lf 761937) (lf 761937))) (node (node (lf 114908697059469) (lf 3506473) (lf 7453376396575170412558) (lf 114908697059469)) (node (lf 12819292339) (lf 9297870665461944008728) (lf 12819292339) (lf 12819292339)) (node (lf 16174948559) (lf 9298122882434240004148) (lf 16174948559) (lf 16174948559)) (node (lf 16846282987) (lf 1125991177113255974) (lf 16846282987) (lf 16846282987))) (node (node (lf 14563877013) (lf 3391835) (lf 8781451904489196240922) (lf 14563877013)) (node (lf 16980091061) (lf 9150422815860589019164) (lf 16980091061) (lf 16980091061)) (node (lf 12618104422856315822162) (lf 8855365006862502707272) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 68727597867093) (lf 1044946175029739594) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 270367) (lf 878287699444989976) (lf 134153572876356) (lf 270367)) (node (lf 117111478853765) (lf 9298077834343338311710) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003542139035) (lf 76974471086088) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 882796790993436680) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 86321394720901) (lf 3416479) (lf 8781695091172493295628) (lf 86321394720901)) (node (lf 11879686313) (lf 8855211853688846254096) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989720716) (lf 9298276000423524368428) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1777825) (lf 1157532866306408468) (lf 1777825) (lf 1777825))) (node (node (lf 1220629) (lf 3522871) (lf 9002704743684521541652) (lf 1220629)) (node (lf 8120639513) (lf 9371864807339775852568) (lf 8120639513) (lf 8120639513)) (node (lf 133605361361107) (lf 8043708257722201391158) (lf 133605361361107) (lf 133605361361107)) (node (lf 1957999) (lf 14094180434) (lf 1957999) (lf 1957999))) (node (node (lf 120409073885339) (lf 3342691) (lf 8781559990880253329434) (lf 120409073885339)) (node (lf 12819325103) (lf 8855401011470265925660) (lf 12819325103) (lf 12819325103)) (node (lf 16577716439) (lf 9371900864724097204300) (lf 16577716439) (lf 16577716439)) (node (lf 136905641205941) (lf 1126027460996972648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15369347205) (lf 878304193998700596) (lf 127557442535506) (lf 15369347205)) (node (lf 118211393167559) (lf 8855211866882985787432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810525) (lf 108862456250376) (lf 1810525) (lf 1810525)) (node (lf 139105067163867) (lf 16778215432) (lf 139105067163867) (lf 139105067163867))))) (node (node (node (node (lf 106662426919044) (lf 8389566557) (lf 1098989367538040840) (lf 106662426919044)) (node (lf 89464347826477860678582280) (lf 1135023667417153620) (lf 8560181060790966075442) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 9371729710346070769708) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980353181) (lf 17248124940) (lf 16980353181) (lf 16980353181))) (node (node (lf 43433863553039) (lf 3227925) (lf 8560036925811680657422) (lf 43433863553039)) (node (lf 11363464596172608782356) (lf 9371783738148436525072) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131405666967695) (lf 9150404814656219037748) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129453998121) (lf 10805788698) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 3293511) (lf 7453367392674450538516) (lf 117110136348821)) (node (lf 138001394393267) (lf 6862945485923151052828) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311307530437) (lf 9150503897146556252218) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144046262788374734) (lf 945853789087875122) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 86322065875085) (lf 3252619) (lf 7453286337776762372134) (lf 86322065875085)) (node (lf 1564849) (lf 7600869293167915466782) (lf 1564849) (lf 1564849)) (node (lf 14564368537) (lf 9372081009808703979598) (lf 14564368537) (lf 14564368537)) (node (lf 140204444672243) (lf 801718802353078280) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2751668233) (lf 69826975227999) (lf 84671790792716) (lf 2751668233)) (node (lf 61026049777679) (lf 8043483056850111528976) (lf 9224480030123436720196) (lf 61026049777679)) (node (lf 129207314784459) (lf 7379535393577343860780) (lf 129207314784459) (lf 129207314784459)) (node (lf 14967038159) (lf 1157509776159227918) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 3473693) (lf 7305712371992677990414) (lf 1187857)) (node (lf 16443154581) (lf 5829873772398985314328) (lf 16443154581) (lf 16443154581)) (node (lf 5436465229) (lf 9298077846437966217268) (lf 5436465229) (lf 5436465229)) (node (lf 1117024664621449416) (lf 11140382753) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14429905055) (lf 3162451) (lf 108861986488346) (lf 14429905055)) (node (lf 8389107771) (lf 8043591149838238384156) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834406036) (lf 9150566947541339553850) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1157560357318737988) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960966121102983182) (lf 3416479) (lf 108863597101106) (lf 10551960966121102983182)) (node (lf 1663171) (lf 7822257243650597011486) (lf 1663171) (lf 1663171)) (node (lf 67626072694859) (lf 9372081016405773746266) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393785) (lf 747682203089190920) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 42333143965709) (lf 1056895) (lf 7305712370893166362636) (lf 42333143965709)) (node (lf 3288719377) (lf 6641584550441164013584) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 9371864818334892130348) (lf 114912724082885) (lf 114912724082885)) (node (lf 106390194915959185433296928) (lf 1157560353694859278) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 936845490254913678) (lf 3162419) (lf 9002956941965119864846) (lf 936845490254913678)) (node (lf 12819292327) (lf 7379481339386699038744) (lf 12819292327) (lf 12819292327)) (node (lf 14027432081) (lf 9150666023434607001652) (lf 14027432081) (lf 14027432081)) (node (lf 8389533803) (lf 17248436274) (lf 8389533803) (lf 8389533803))) (node (node (lf 50029859676187) (lf 3375457) (lf 8560172040397571784730) (lf 50029859676187)) (node (lf 9298010295745849426076) (lf 7600959364060951412764) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384979) (lf 9298113886230101524552) (lf 14564384979) (lf 14564384979)) (node (lf 1675407239156768852) (lf 1157559258209747018) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1319071) (lf 954870333587488792) (lf 115462009143366) (lf 1319071)) (node (lf 125908377182341) (lf 8043735266125826129950) (lf 125908377182341) (lf 125908377182341)) (node (lf 138003676356811) (lf 88520618311688) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979451) (lf 1098969576328445960) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 112710479126669) (lf 3547567) (lf 7748299121773691174926) (lf 112710479126669)) (node (lf 16174686377) (lf 7527055287578597376016) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534087) (lf 9297996778346138517550) (lf 52232104534087) (lf 52232104534087)) (node (lf 2900074) (lf 1157536164841340948) (lf 2900074) (lf 2900074))) (node (node (lf 46732801187861) (lf 3350935) (lf 97866467393556) (lf 46732801187861)) (node (lf 16711622839) (lf 6198817663272125448220) (lf 16711622839) (lf 16711622839)) (node (lf 8043744303020015894674) (lf 9150539923744552026166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856700463) (lf 15570575464) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 120409073868947) (lf 3178861) (lf 8781596019677272358938) (lf 120409073868947)) (node (lf 12819292319) (lf 9371927859933582409756) (lf 12819292319) (lf 12819292319)) (node (lf 5973401685) (lf 9150666036628746534988) (lf 5973401685) (lf 5973401685)) (node (lf 139104664330421) (lf 1108019659557224564) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125355869667460) (lf 1116999922052169780) (lf 137453047332946) (lf 125355869667460)) (node (lf 117661570228418) (lf 8855274917277769089064) (lf 117661570228418) (lf 117661570228418)) (node (lf 6241869853) (lf 141302814277640) (lf 6241869853) (lf 6241869853)) (node (lf 140204578791643) (lf 945853783786012680) (lf 140204578791643) (lf 140204578791643))))) (node (node (node (node (lf 1220741) (lf 139105067245757) (lf 1126030756914511880) (lf 1220741)) (node (lf 15637749927) (lf 1144052856904466556) (lf 8560235103986494619698) (lf 15637749927)) (node (lf 1044953874296258756) (lf 7527082324569524437036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8523604059) (lf 1157532865769537548) (lf 8523604059) (lf 8523604059))) (node (node (lf 96217938927759) (lf 3408153) (lf 9224119712466432475150) (lf 96217938927759)) (node (lf 101716973740181) (lf 7896107262643771342864) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609439694991) (lf 7822257255745224917044) (lf 122609439694991) (lf 122609439694991)) (node (lf 1621357445551554600) (lf 891801247240732698) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7822230218758660702340) (lf 3162443) (lf 8781695095570539806740) (lf 7822230218758660702340)) (node (lf 138001528610971) (lf 7379472334386467536924) (lf 138001528610971) (lf 138001528610971)) (node (lf 134705007206611) (lf 8855364999165921312826) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144045712696787118) (lf 1157560356110778418) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 121506572230797) (lf 3424633) (lf 8560172046994641551398) (lf 121506572230797)) (node (lf 1548465) (lf 9150395795362336374814) (lf 1548465) (lf 1548465)) (node (lf 9150562459341049888920) (lf 9298239993616737894484) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775308983) (lf 1044913185854963720) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 40134926016521) (lf 115457138711704186097745982) (lf 9002704739286475030540) (lf 40134926016521)) (node (lf 131403519221903) (lf 6715326490739862650896) (lf 9076707920249398837318) (lf 131403519221903)) (node (lf 120410416439435) (lf 9150422824656682041388) (lf 120410416439435) (lf 120410416439435)) (node (lf 14966972575) (lf 17248141326) (lf 14966972575) (lf 14966972575))) (node (node (lf 26939175854089) (lf 3408159) (lf 9224173755661961019406) (lf 26939175854089)) (node (lf 11437260579666835947558) (lf 8043483061248158040088) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5436448841) (lf 8043708256622689763380) (lf 5436448841) (lf 5436448841)) (node (lf 1117024664621220008) (lf 891803996489564198) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 117659959279768) (lf 3293523) (lf 130852219371546) (lf 117659959279768)) (node (lf 8389107757) (lf 9371765730346996776988) (lf 8389107757) (lf 8389107757)) (node (lf 1761367) (lf 9298239979323086733370) (lf 1761367) (lf 1761367)) (node (lf 16846348531) (lf 1157552660871446598) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579279) (lf 3539325) (lf 134152364916786) (lf 10671579279)) (node (lf 1459212463857270853) (lf 9150422816960100646942) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 104576584825608357357961290) (lf 9372081032898448162936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445145505848) (lf 945840589646282760) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1207006483456327693) (lf 2105599) (lf 8560181039900245147660) (lf 1207006483456327693)) (node (lf 7583703085) (lf 6420241635954756255760) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 8855392013067104190508) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105567) (lf 1157516373631746068) (lf 2105567) (lf 2105567))) (node (node (lf 12013707411) (lf 3326259) (lf 9076897040647423164430) (lf 12013707411)) (node (lf 3825655849) (lf 7379517368183718068248) (lf 3825655849) (lf 3825655849)) (node (lf 8855378520966094717072) (lf 9372080995515052818484) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389533773) (lf 13288128545) (lf 8389533773) (lf 8389533773))) (node (node (lf 1270064576834273307) (lf 3490145) (lf 7453376403172240179226) (lf 1270064576834273307)) (node (lf 8523341883) (lf 8855355975473992138780) (lf 8523341883) (lf 8523341883)) (node (lf 122609976631495) (lf 9298276015816687157320) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104933028083) (lf 1157552661676752978) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12148121769) (lf 878301993364799516) (lf 135253218738246) (lf 12148121769)) (node (lf 8412670170696942895236) (lf 9150566932148176764958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138003407855771) (lf 91270269943816) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946306041455445884986) (lf 13153894408) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 112711552835717) (lf 3260681) (lf 84671925010446) (lf 112711552835717)) (node (lf 168228903354419) (lf 7379508356586416799760) (lf 168228903354419) (lf 168228903354419)) (node (lf 61028197556239) (lf 9371846805035894243374) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990891) (lf 1044923634168954900) (lf 1990891) (lf 1990891))) (node (node (lf 1243039680132513813) (lf 3473729) (lf 115458653700116) (lf 1243039680132513813)) (node (lf 12416524441) (lf 6715326497336932417564) (lf 12416524441) (lf 12416524441)) (node (lf 1744981) (lf 9150666024534118629430) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666798638) (lf 17248927854) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 8043618172539944263818) (lf 3244399) (lf 9076870025646728658970) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 6862945487022662680606) (lf 17114325151) (lf 17114325151)) (node (lf 5973385289) (lf 9372062994310682837068) (lf 5973385289) (lf 5973385289)) (node (lf 9150688575524852891828) (lf 1126035157578367094) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30239724216359) (lf 1144021519950659638) (lf 134156391448686) (lf 30239724216359)) (node (lf 57729259986953) (lf 8855355982071061905448) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389369933) (lf 141303753916424) (lf 8389369933) (lf 8389369933)) (node (lf 138004481663163) (lf 891820483057057800) (lf 138004481663163) (lf 138004481663163))))) (node (node (node (node (lf 319497) (lf 1153060609606779068) (lf 5682263784414951669772) (lf 319497)) (node (lf 15637881001) (lf 9150269686876188377104) (lf 9002902928456405270596) (lf 15637881001)) (node (lf 50033081294923) (lf 8043591158634331406380) (lf 50033081294923) (lf 50033081294923)) (node (lf 6376054815) (lf 1157540562351046668) (lf 6376054815) (lf 6376054815))) (node (node (lf 113810124955787) (lf 3522841) (lf 111060204470286) (lf 113810124955787)) (node (lf 12148170901) (lf 8043708236831480463376) (lf 12148170901) (lf 12148170901)) (node (lf 131405532684431) (lf 9297996781644673400884) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506789388457) (lf 1157536165243994138) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282175635) (lf 3342667) (lf 9076897043945958047764) (lf 12282175635)) (node (lf 9224227824150620029082) (lf 9371720694350722990108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134704470319253) (lf 8043735281518988918842) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129454063665) (lf 945863679390810145) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117288054694580748428) (lf 3539321) (lf 9224254833649393369126) (lf 8117288054694580748428)) (node (lf 1515681) (lf 7600878300367170224158) (lf 1515681) (lf 1515681)) (node (lf 51133398212635) (lf 8855419057754612645974) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144050661371822294) (lf 747678904554258440) (lf 1144050661371822294) (lf 1144050661371822294)))) (node (node (node (lf 10403029131) (lf 140204578824383) (lf 108861046964236) (lf 10403029131)) (node (lf 131404458745999) (lf 7600770206279531741200) (lf 9003083075740035301450) (lf 131404458745999)) (node (lf 8634058123378647646346) (lf 7896107278036934131756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 778321) (lf 1157536164438687758) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072140) (lf 3522847) (lf 8781532962685419290638) (lf 82209907429036952849072140)) (node (lf 12416639155) (lf 7379409281792660979736) (lf 12416639155) (lf 12416639155)) (node (lf 5436416017) (lf 8043735278220454035508) (lf 5436416017) (lf 5436416017)) (node (lf 876619) (lf 1157555957258895398) (lf 876619) (lf 876619))) (node (node (lf 10330573028833030774804) (lf 3490133) (lf 7305712378589747757082) (lf 10330573028833030774804)) (node (lf 12685107357) (lf 7822257242551085383708) (lf 12685107357) (lf 12685107357)) (node (lf 65426781003847) (lf 9372080998813587701818) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315699) (lf 1126008769299300422) (lf 16846315699) (lf 16846315699))) (node (node (lf 12819095695) (lf 3441023) (lf 111063828348996) (lf 12819095695)) (node (lf 178126521466949) (lf 8855337962174994251806) (lf 178126521466949) (lf 178126521466949)) (node (lf 121510733439179) (lf 141300800765985) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 1107970178647539720) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 112709673787531) (lf 3187075) (lf 8560235083095773691916) (lf 112709673787531)) (node (lf 11879702701) (lf 7600833256674315042832) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 9298140892434703007788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105565) (lf 801729254290505748) (lf 2105565) (lf 2105565))) (node (node (lf 1728659) (lf 3506485) (lf 7231817312605183361044) (lf 1728659)) (node (lf 3825639449) (lf 8043618169236979400728) (lf 3825639449) (lf 3825639449)) (node (lf 185823237144659) (lf 9297996782744185028662) (lf 185823237144659) (lf 185823237144659)) (node (lf 1639378441600843852) (lf 13556596769) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 120407194837147) (lf 3195235) (lf 9076689881661633511450) (lf 120407194837147)) (node (lf 4228243487) (lf 8043708243428550230044) (lf 4228243487) (lf 4228243487)) (node (lf 14430134471) (lf 9298086866831360507980) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 1157562557281550418) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15369412777) (lf 981891931620196380) (lf 130855440597066) (lf 15369412777)) (node (lf 5302198343) (lf 9372026940224896368670) (lf 5302198343) (lf 5302198343)) (node (lf 9224371956933029675162) (lf 2105352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204713140459) (lf 15570108424) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 7527046280383705464964) (lf 3293453) (lf 7748326143371455447054) (lf 7527046280383705464964)) (node (lf 100617462112403) (lf 9297969740255699828752) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 8855364992568851546158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638241477) (lf 1098966829697499156) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283283) (lf 3178821) (lf 135249863294996) (lf 117110136283283)) (node (lf 33539064487963) (lf 7600770212876601507868) (lf 33539064487963) (lf 33539064487963)) (node (lf 64327135158293) (lf 9372080996614564446262) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192090799) (lf 16509747233) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15944730714125) (lf 3482023) (lf 111061815083046) (lf 15944730714125)) (node (lf 1056831) (lf 6862963501421172195358) (lf 1056831) (lf 1056831)) (node (lf 5973286937) (lf 9298113889528636407886) (lf 5973286937) (lf 5973286937)) (node (lf 69827109511255) (lf 9395339272) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11678318759) (lf 1135014320964337722) (lf 7453367409167124955186) (lf 11678318759)) (node (lf 99135754527527676485877768) (lf 9150566937645734903848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14832853197) (lf 1157503178955145228) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034554964132026) (lf 1098986069003108360) (lf 9372081034554964132026) (lf 9372081034554964132026)))))) (node (node (node (node (node (lf 1204363) (lf 68727732084797) (lf 1126008766681628680) (lf 1204363)) (node (lf 57727112241161) (lf 963886881576763476) (lf 9224254840246463135794) (lf 57727112241161)) (node (lf 128107132035271) (lf 7600842279266732589100) (lf 128107132035271) (lf 128107132035271)) (node (lf 14832803997) (lf 1157516373094875148) (lf 14832803997) (lf 14832803997))) (node (node (lf 2080514063) (lf 3490065) (lf 6567788565847425204238) (lf 2080514063)) (node (lf 1089973376620322962) (lf 8043618164838932889616) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 114912858300559) (lf 9372080992216517935150) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908841) (lf 747686059164614682) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3342661) (lf 7748434233061047418900) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 9150296715071022415900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762089264516544363790356) (lf 9298059835337991585850) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485231) (lf 17249026170) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85837127663781805736280084) (lf 3309941) (lf 135251071254566) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 6862972508620426952734) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564384921) (lf 9298239990318203011150) (lf 14564384921) (lf 14564384921)) (node (lf 1684415537923153974) (lf 693632409685573640) (lf 1684415537923153974) (lf 1684415537923153974)))) (node (node (node (lf 1677860873) (lf 69827243728959) (lf 8559955859918876213260) (lf 1677860873)) (node (lf 12684992653) (lf 7379400270195359711248) (lf 9224281871739832057924) (lf 12684992653)) (node (lf 120410416455883) (lf 7600878308063751618604) (lf 120410416455883) (lf 120410416455883)) (node (lf 14967070927) (lf 725160913396727822) (lf 14967070927) (lf 14967070927))) (node (node (lf 927837190414786698) (lf 3375389) (lf 135249460641806) (lf 927837190414786698)) (node (lf 134702591025301) (lf 9372026932528314974224) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092566125265038) (lf 9298059832039456702516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905372803241) (lf 1157559254988521498) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282224787) (lf 3457359) (lf 7748380193164053757978) (lf 12282224787)) (node (lf 4094124085) (lf 8043564128240474112028) (lf 4094124085) (lf 4094124085)) (node (lf 134704470204565) (lf 8855401027962940342330) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 1098986069003108385) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 34636696870927) (lf 3309947) (lf 8781596026274342125606) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 7379535385880762466334) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626341195851) (lf 9372026973210245202010) (lf 67626341195851) (lf 67626341195851)) (node (lf 2039929) (lf 945837291111350280) (lf 2039929) (lf 2039929)))) (node (node (node (lf 909811796654784651) (lf 9445881521099197104318) (lf 134149814779916) (lf 909811796654784651)) (node (lf 1450033) (lf 9297870661063897497616) (lf 1450033) (lf 1450033)) (node (lf 5167996941) (lf 7822338316140471222316) (lf 5167996941) (lf 5167996941)) (node (lf 1056861) (lf 1098966829294845966) (lf 1056861) (lf 1056861))) (node (node (lf 792721505079378060) (lf 3522857) (lf 8781559984283183562766) (lf 792721505079378060)) (node (lf 12282388647) (lf 7379454317788934766616) (lf 12282388647) (lf 12282388647)) (node (lf 14027448465) (lf 8855419039062914973748) (lf 14027448465) (lf 14027448465)) (node (lf 16040943819) (lf 1157562554328760358) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878685320454292) (lf 3490139) (lf 7305793443383040573466) (lf 972878685320454292)) (node (lf 12684992669) (lf 9297996768450533867548) (lf 12684992669) (lf 12684992669)) (node (lf 12618104422856315822150) (lf 9371873840927309676616) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727597867061) (lf 1157552661139882058) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270365) (lf 878304192119652376) (lf 135253084520516) (lf 270365)) (node (lf 125907571875973) (lf 9371864810638310735902) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610245066955) (lf 141296639508488) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854496202495295672) (lf 891803990382395400) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 95117487743109) (lf 3449251) (lf 9003056020057410568204) (lf 95117487743109)) (node (lf 11879686289) (lf 9150359758868735950864) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 2105553) (lf 891801246838079508) (lf 2105553) (lf 2105553))) (node (node (lf 29139004497941) (lf 3359035) (lf 9076491719979493965844) (lf 29139004497941)) (node (lf 12416639157) (lf 7896134288639582126104) (lf 12416639157) (lf 12416639157)) (node (lf 120410819158163) (lf 8855364996966898057270) (lf 120410819158163) (lf 120410819158163)) (node (lf 69826572574827) (lf 14093918290) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102815008776331) (lf 3178857) (lf 9002920919765170602010) (lf 102815008776331)) (node (lf 12819325087) (lf 8855419025868775440412) (lf 12819325087) (lf 12819325087)) (node (lf 16577650887) (lf 8855401037858544992332) (lf 16577650887) (lf 16577650887)) (node (lf 136905641074869) (lf 1157562558757945448) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15369412741) (lf 927848737702264884) (lf 130855977467986) (lf 15369412741)) (node (lf 963883583378350274) (lf 7600842277067709333544) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6241869909) (lf 141300532297736) (lf 6241869909) (lf 6241869909)) (node (lf 139105067032763) (lf 882803388063301640) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 10000375941) (lf 8389566525) (lf 1107996566926999560) (lf 10000375941)) (node (lf 10920940896786848227336) (lf 1135039060579942512) (lf 9002902918560800620594) (lf 10920940896786848227336)) (node (lf 8560262142083443769540) (lf 6715425585324827770924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1826911) (lf 801729253753634828) (lf 1826911) (lf 1826911))) (node (node (lf 5301985295) (lf 3277077) (lf 8781397854696597929998) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 7527172381168909221904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439695047) (lf 9297978767246163886132) (lf 122609439695047) (lf 122609439695047)) (node (lf 66527500509225) (lf 17248239642) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6641530511650192507012) (lf 3424585) (lf 9002893894868871446548) (lf 6641530511650192507012)) (node (lf 138001394393243) (lf 8043537106642709839900) (lf 138001394393243) (lf 138001394393243)) (node (lf 134704738771155) (lf 9298077849736501100602) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788374702) (lf 1044932980890206258) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 103914386186389) (lf 3277175) (lf 9224173768856100552742) (lf 103914386186389)) (node (lf 1564833) (lf 7822230222052832739358) (lf 1564833) (lf 1564833)) (node (lf 16711885001) (lf 9150566961834990714964) (lf 16711885001) (lf 16711885001)) (node (lf 136905775538391) (lf 882783596853706760) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4899282953) (lf 69826975227967) (lf 7231817308207136849932) (lf 4899282953)) (node (lf 91277957943850287122137102) (lf 6198817656675055681552) (lf 7748542346939895201862) (lf 91277957943850287122137102)) (node (lf 120410282221707) (lf 7527109346167288709164) (lf 120410282221707) (lf 120410282221707)) (node (lf 17114587351) (lf 1157516373229092878) (lf 17114587351) (lf 17114587351))) (node (node (lf 9346855575561) (lf 3490077) (lf 7748434229762512535566) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 6641530511643681980440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465225) (lf 9371864822732938641460) (lf 5436465225) (lf 5436465225)) (node (lf 1117024664621449384) (lf 11141390374) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 100066162573458) (lf 3195219) (lf 111061009776666) (lf 100066162573458)) (node (lf 4094074909) (lf 9297969746852769595420) (lf 4094074909) (lf 4094074909)) (node (lf 9002984002601856041108) (lf 9298140900131284402234) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846332147) (lf 1157562556342026308) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613844549658) (lf 3441021) (lf 111062620389426) (lf 10551960982613844549658)) (node (lf 1728707) (lf 7896044219945569435678) (lf 1728707) (lf 1728707)) (node (lf 50033349713947) (lf 9298276037806919712880) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077785) (lf 10334978056) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 42334217707533) (lf 1056893) (lf 9002812825677532119052) (lf 42334217707533)) (node (lf 7583703087) (lf 7379454313390888255504) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 8043708252224643252268) (lf 114912724082829) (lf 114912724082829)) (node (lf 1827037) (lf 1125988427059118094) (lf 1827037) (lf 1827037))) (node (node (lf 936845490254913676) (lf 3195187) (lf 9003056021156922195982) (lf 936845490254913676)) (node (lf 16577388711) (lf 7600842268271616311320) (lf 16577388711) (lf 16577388711)) (node (lf 16174948553) (lf 9298239976024551850036) (lf 16174948553) (lf 16174948553)) (node (lf 7584178253) (lf 13153894433) (lf 7584178253) (lf 7584178253))) (node (node (lf 50031738724379) (lf 3408225) (lf 9002893898167406329882) (lf 50031738724379)) (node (lf 4228341815) (lf 8043681221830785957916) (lf 4228341815) (lf 4228341815)) (node (lf 135804250415303) (lf 9371909869724328706120) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675407239156768820) (lf 1157560357721391178) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1319069) (lf 1116999920173121560) (lf 127556637229126) (lf 1319069)) (node (lf 8412670172896167502018) (lf 9298113863140357341214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 138003676356763) (lf 81372517662728) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727731871803) (lf 1107976775717404680) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 8559955861018387841038) (lf 112711552868493)) (node (lf 16174686353) (lf 7600842263873569800208) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556295) (lf 9371783754641110941742) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925349) (lf 945837291111456788) (lf 1925349) (lf 1925349))) (node (node (lf 1243022086335823893) (lf 3375425) (lf 107762072190996) (lf 1243022086335823893)) (node (lf 12416622761) (lf 6346391615862070296604) (lf 12416622761) (lf 12416622761)) (node (lf 8929188018558074372242) (lf 9298113876334496874550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438094895) (lf 17248878696) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6862900449933387776138) (lf 3244397) (lf 9002956948562189631514) (lf 6862900449933387776138)) (node (lf 17114325175) (lf 9298239962830412316700) (lf 17114325175) (lf 17114325175)) (node (lf 5973401673) (lf 9298239989218691383372) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513108) (lf 1157560360539963508) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125356406538372) (lf 1135014320561684532) (lf 130857453863016) (lf 125356406538372)) (node (lf 1646665) (lf 7896107275837910876200) (lf 1646665) (lf 1646665)) (node (lf 6241820749) (lf 141303216979976) (lf 6241820749) (lf 6241820749)) (node (lf 140204578791611) (lf 1044932977064558600) (lf 140204578791611) (lf 140204578791611))))) (node (node (node (node (lf 13221666949) (lf 139105067049149) (lf 78074720927756) (lf 13221666949)) (node (lf 128104984289447) (lf 5756068777307456864272) (lf 8781596032871411892274) (lf 128104984289447)) (node (lf 1044953874766045382) (lf 7600869300864496861228) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 6376087583) (lf 909815644810723340) (lf 6376087583) (lf 6376087583))) (node (node (lf 113810124972175) (lf 3424537) (lf 97866064740366) (lf 113810124972175)) (node (lf 134702591025331) (lf 7600977371862391160848) (lf 134702591025331) (lf 134702591025331)) (node (lf 131405532717199) (lf 8043618184630142189620) (lf 131405532717199) (lf 131405532717199)) (node (lf 1621361843598065704) (lf 891797397272313882) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7822230220957683957892) (lf 3244363) (lf 9003056024455457079316) (lf 7822230220957683957892)) (node (lf 138001260109979) (lf 7527046286976412385308) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510330785941) (lf 9150512904345811009594) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 891820489163980868) (lf 1974385) (lf 1974385))) (node (node (lf 103914386137229) (lf 3449251) (lf 8781532975879558823974) (lf 103914386137229)) (node (lf 1548449) (lf 9297969747952281223198) (lf 1548449) (lf 1548449)) (node (lf 1794139) (lf 9372026969911710318676) (lf 1794139) (lf 1794139)) (node (lf 140204310421719) (lf 1098956382188716040) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 40134926082057) (lf 115457138711701987074490430) (lf 91268860657676) (lf 40134926082057)) (node (lf 105015105872015) (lf 6862900443329807499280) (lf 9224281872839343685702) (lf 105015105872015)) (node (lf 8634058124478226456770) (lf 9297996777246626889772) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17114587295) (lf 801729253887852558) (lf 17114587295) (lf 17114587295))) (node (node (lf 44531361898505) (lf 3440927) (lf 7305793436785970806798) (lf 44531361898505)) (node (lf 11437512784544570728498) (lf 9150287705672744402968) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 7583965261) (lf 8855364995867386429492) (lf 7583965261) (lf 7583965261)) (node (lf 1925227) (lf 909818394999078950) (lf 1925227) (lf 1925227))) (node (node (lf 117659959279762) (lf 3342675) (lf 134150754304026) (lf 117659959279762)) (node (lf 8389107741) (lf 7379535384781250838556) (lf 8389107741) (lf 8389107741)) (node (lf 48934106587207) (lf 9372026955618059157562) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 1157555959406379078) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095707) (lf 3359103) (lf 135251876560946) (lf 12819095707)) (node (lf 1459212463857270853) (lf 9297996769550045495326) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 104575551798932480008470554) (lf 88520216551438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955257345633878072) (lf 1044919782924828680) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1207006484530069517) (lf 2105597) (lf 9002902897670079692812) (lf 1207006484530069517)) (node (lf 3288670225) (lf 6641602564839673528336) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 9150539918246993887276) (lf 114912724033677) (lf 114912724033677)) (node (lf 1826977) (lf 9932382228) (lf 1826977) (lf 1826977))) (node (node (lf 14161191059) (lf 3375413) (lf 9224470993237368012814) (lf 14161191059)) (node (lf 3825655833) (lf 8855256894083166552088) (lf 3825655833) (lf 3825655833)) (node (lf 1728595) (lf 7600896327959819272246) (lf 1728595) (lf 1728595)) (node (lf 8389533741) (lf 13288874054) (lf 8389533741) (lf 8389533741))) (node (node (lf 1270064576834289691) (lf 3514795) (lf 7748524308352129875994) (lf 1270064576834289691)) (node (lf 4228309039) (lf 9298077833243826683932) (lf 4228309039) (lf 4228309039)) (node (lf 135804653068499) (lf 9372081006510169096264) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641320661) (lf 1098993765584617505) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11611218053) (lf 878304192388087836) (lf 137452242026566) (lf 11611218053)) (node (lf 8412670172895966150788) (lf 9298140884738121613342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 138003407790235) (lf 141298384551944) (lf 138003407790235) (lf 138003407790235)) (node (lf 13946297033705294348346) (lf 13288128520) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 112711552966797) (lf 3293449) (lf 7231817309306648477710) (lf 112711552966797)) (node (lf 168229171789875) (lf 7822230214356251344912) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232104501263) (lf 7600977388355065577518) (lf 52232104501263) (lf 52232104501263)) (node (lf 1925315) (lf 1157552657516003348) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 3506497) (lf 127553281785876) (lf 86321931657363)) (node (lf 16711622825) (lf 6862900449926877265948) (lf 16711622825) (lf 16711622825)) (node (lf 51132995624981) (lf 9372026953419035902006) (lf 51132995624981) (lf 51132995624981)) (node (lf 13503584176538449985582) (lf 16375513121) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043618171440365453450) (lf 3285391) (lf 97867675353126) (lf 8043618171440365453450)) (node (lf 516157) (lf 8043537107742221467678) (lf 516157) (lf 516157)) (node (lf 8120901717) (lf 9372081008709192351820) (lf 8120901717) (lf 8120901717)) (node (lf 9298262528114529304756) (lf 1157562559697469558) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1324087980348211239) (lf 954870335869190202) (lf 135255903092846) (lf 1324087980348211239)) (node (lf 57730333745221) (lf 9298077839840896450600) (lf 57730333745221) (lf 57730333745221)) (node (lf 6241755165) (lf 137449758998536) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034555501134042) (lf 945863679390810120) (lf 9372081034555501134042) (lf 9372081034555501134042))))) (node (node (node (node (lf 581641) (lf 1153060609204125884) (lf 81373255860236) (lf 581641)) (node (lf 1044936280432255142) (lf 5829873768000938803216) (lf 7748542345840383574084) (lf 1044936280432255142)) (node (lf 12175328519692063703115) (lf 8855247897879028072492) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8523604047) (lf 1157552656979132428) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198697611) (lf 3244315) (lf 115458251046926) (lf 113811198697611)) (node (lf 16443154611) (lf 8855364976076177129488) (lf 16443154611) (lf 16443154611)) (node (lf 8781650092566125297862) (lf 7600959377255090946100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835899593) (lf 1157540563290570778) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429659283) (lf 3391821) (lf 91269800181786) (lf 14429659283)) (node (lf 1126004373065261210) (lf 6715398554930970476572) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704738771141) (lf 8855392020763685584954) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225898279995991730552880) (lf 1157540566109143108) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8781559997477323096102) (lf 8117414157133615939732)) (node (lf 2105529) (lf 7822239229252087496734) (lf 2105529) (lf 2105529)) (node (lf 67626206978075) (lf 9372026971011221946454) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144050661371822262) (lf 9932275720) (lf 1144050661371822262) (lf 1144050661371822262)))) (node (node (node (lf 13624254603) (lf 140204310388959) (lf 111060070252556) (lf 13624254603)) (node (lf 855780697969049742) (lf 7822131135164449013776) (lf 9003083092232709718120) (lf 855780697969049742)) (node (lf 8634058124478159274122) (lf 8043681230626878980140) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1056863) (lf 945844441963970574) (lf 1056863) (lf 1056863))) (node (node (lf 82209907429036952849072136) (lf 3326247) (lf 9002893891570336563214) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 7822131139562495524888) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583965201) (lf 8855392017465150701620) (lf 7583965201) (lf 7583965201)) (node (lf 8255299691) (lf 1098969579348983846) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330573028833030774792) (lf 3359063) (lf 7453286331179692605466) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 7896044218846057807900) (lf 16980091067) (lf 16980091067)) (node (lf 65427317907527) (lf 7600977402648716738632) (lf 65427317907527) (lf 65427317907527)) (node (lf 16309182643) (lf 1157562556476244038) (lf 16309182643) (lf 16309182643))) (node (node (lf 14966579343) (lf 3473791) (lf 115461874925636) (lf 14966579343)) (node (lf 117111747322053) (lf 7600977379558972555294) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003542139091) (lf 141303619682337) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456473) (lf 1125984577425457160) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 95118293049483) (lf 3252619) (lf 9002956940865608237068) (lf 95118293049483)) (node (lf 11879702697) (lf 7822194185559232315408) (lf 11879702697) (lf 11879702697)) (node (lf 936861435992506508) (lf 9371927868729675431980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1810593) (lf 1157522970701611028) (lf 1810593) (lf 1810593))) (node (node (lf 12013756563) (lf 3359031) (lf 7453178241490100633620) (lf 12013756563)) (node (lf 8120639541) (lf 8855274908481676066840) (lf 8120639541) (lf 8120639541)) (node (lf 185823505580115) (lf 9371846809433940754486) (lf 185823505580115) (lf 185823505580115)) (node (lf 1639378441600843820) (lf 13557309514) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 102814874558611) (lf 3228003) (lf 9224263834251578359834) (lf 102814874558611)) (node (lf 8523341871) (lf 8043735265026314502172) (lf 8523341871) (lf 8523341871)) (node (lf 16577650899) (lf 8855392030659290234956) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028053) (lf 1157555961688080488) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15369314437) (lf 878304192522305566) (lf 134153975529546) (lf 15369314437)) (node (lf 5839069255) (lf 9298275992726942973982) (lf 5839069255) (lf 5839069255)) (node (lf 9224371956933029609626) (lf 97867339808776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204713140443) (lf 15972810760) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 7527046286980976582794) (lf 3375377) (lf 8781343811501069385742) (lf 7527046286980976582794)) (node (lf 837769598330101906) (lf 7600878292670588829712) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 100949364644900102929465358) (lf 9298086850338686091310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908965) (lf 1157559254585868308) (lf 1908965) (lf 1908965))) (node (node (lf 86321931657349) (lf 3195205) (lf 137448886583316) (lf 86321931657349)) (node (lf 67624059232283) (lf 7822131141761518780444) (lf 67624059232283) (lf 67624059232283)) (node (lf 48933972254741) (lf 7527172404258653405242) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735759) (lf 16509837430) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 33537051025429) (lf 3506545) (lf 115459861659686) (lf 33537051025429)) (node (lf 499761) (lf 7527046288075924013086) (lf 499761) (lf 499761)) (node (lf 8120901657) (lf 8855401038958056620110) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511223) (lf 801717702841434120) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12215189671) (lf 954873085252239432) (lf 7748515314347014651954) (lf 12215189671)) (node (lf 99135754527527676485861384) (lf 9372026945722454507560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980353243) (lf 666609719321985036) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 1107993268392067080) (lf 9298289549712696230074) (lf 9298289549712696230074)))))))
set_option maxRecDepth 524288 in
private def p39238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4efe0d093bb808a00329dcc88310ce225c09f53b590aa216467d885b19ee215c67e86670cba1b5c36a8c2b19c64f149df93b908ca0124037807715062cd40e5825b0bf20cdc9d9888110ca22a40c4818b276a15fc9dd8ad8a78b215442d8cf710ae33f436b8c2b10b233ec9e1c2e305be2fa40ea8c90a783018c00653bf90aa216467d8cf110ae33f43a2885b19ee1b5c6158ded1be619ec3bc93bd83aa1aba9d9c04900de2a0c0e593b2a777215442d8cf710ae33f44fa86670cc619741d2839f028e041407c86d70daa00346158ce300c611929dcc85510b633dc42b8cfd077e4ede36a8ce2a76b052442a885919f6216c67b885719fa212c33386630cba0e941cc80e50a66067c3a18b350f6e05f44ca86d70daa219c6158ce3110611940378a8304b64ece25f80c0a76316cc7a153af912a04f29d6cb3500ee068a9d5c2e5274d4ea64d689aaa74f051c56c53a58cce0e941d1806f019d4e8e284932b13254e8642c885b0d5d4c1e0129306920b252c482539f90da22729cec6670cc61062741ce830f5239da9cdc6750cde216442b82ad0ee14e662fc818aa72f037c18f5395833e037c0065393877223f633688fd133e256a9c8c65d074a0e640d180d303414e3e42a885b19ee215c67e83a307321b5c1148c2aa71b0384006538b9c92215433383a5074637cc06680af15054e2639e831701be0a1a93ac6830e6649d29c3c04102f14e1618b816ea70706d40b853818cce198c0098418a6ff15749b8537d81c24dee020800ca6f32154319866aa6ef1a9c3e353758bda18449b74b1ba6ea0cb41948b1aa6eb2c4c19a8b4686af15c442882d906ae1e049b9c3870f6a4ccc479537187560fb29abc4c926ad4dbe998818aa67f195442a933ea6db130c0069341075210420b1c3910caa07020afc16302be00329b5c84d0bce1f449b2c64d26ca20ca9b4c6e926cf19349779365936e25329a9c1cf0c024d4a9b1c8d905214d860e7833d06c60e9a9afc05f03e14d769a485daa6b71cbc33c535984ba08a29abc3bf08214d5601e800ca6a7189c33541758b1214b20b9c175000e05ca70ac3a90986189c9a793430cd6109c2c483d68e57216c267872a9c23384470a83a6a6a3216c395534f8bf617f41eb534d91e20e1a9a5c7190de94d0e26193430cd54d2627684ef0e76177a9a3c42708c14d161d483d4a6534ca41c35343880612829a0c3ab00194cfe25084a70d8e1c3a99ec6cb0cf14cee01e8078a6731cd43ce53378ae24cc299ac86d12b14cce4338994a663193445489ad129d4cbe9848184851b0d3c146532d839e182c03b81a0a65726b449c495590d62554326532991de26de4dc89b6a64b109c2ed428d864e0b4c1398387264a0a32993c9ad11b14c9646c89ad11e14c8e2c787c4a64324c444fc98d113d4c7e18291aaa63b196420c531b8cfa0f52161c31305861cf41434ac58d561f1a561cac50e8e2b0a98cc18b262f0a444559315932e236a989c7350cf14c461a08265074d4c3e342845aa61b1324985c3bf08314c26457838710d623da983ce531caa0e9a982c609103d4c0e7668ecb074d3ac67578eb1074d4c061b18318a5ff0a8c10981eea5cf0ea497352fd853a043a72dce591cb60e9a97dc73d0cf14be63018532a5ef245c49852f59146269e4a589a6a5e720e43d248e79372239a978c6c50cf10f9e1d583e6906f213430f8836a5df213441b52ed909e17e41c3818b11e24bae4d688a8a5d3214c38f838712f625f447a52e78a3613c2972c98d13454b8e3418678a5c3035400652df80120fb249fc9b9127d4b764dc892492db267c4b652db855a07c296cc95d0cd931e642d885710aa36343758d869813215c6048c78a5af08b471a525b8e6e496a486c94b121922fe2338c0a90c7218c45f52d58cce19542e880dd09424b4e2ae8136a5a311c496152cf87ea37d2966c72f0edd4b2e00a800ca593216c42c868d0d1e33d2963c6c5258b216c42a870ca5871af46054917931a245a4b0c6d7185524ce27c92a690c319b44b088611266137c960cefb09f23b4a95fc44107794af61d6801308a60f5a95dc4f92573137c95bc3bd256b498c49652b3802e003207ec0fd0019222e4cf888a82ab05f40aa52b18a6a1382957c7470e8a4ab613b929909bd4aae4a58934a54b4a9433652a98e964a9e33684df254b2584951c97712654a8620286aca53f0344006529d86321fe294dc4e104f24a6649a894b11a54a5e15992798cda49e413c529580260032949c44724d94a4600a8116a51f198c32e8015003214ca946c17d01e94a2e1598278a51325843365287a4f219b2942c99f10f14a0e35e926ca503491c48b527f90b2215c28e876ea4fb0a2c93dc66d04ee49e64b088d192ee234293bc44124d949d642c8857053e1dc2605d2690849302642d885718163022939c94b123549c64af926f8d7219b2936d269084549ae0099250a4d3217c48b52678886499621183bd122a498e4cf88fca4c3216442a855b0f39497e0718286a4bb0efc22d525b90b2215492cc55f0f39302e42d88570db21b6c6414c0998161b546045257803a377292ac0db0019494e0be8058a4a300ec00649099342242242fc85f249f257c336524d8cee19d4925c55d09e5492636c86db1b49491e4c6895ea48b1384774524389760964346871ea483199c33183e5081d) (ReplayFast.packedGroup 6 0x36cc33386630832355c34480331bd933f632687b726662542671c6d918cd313642d8855189932be1f98f349923216c42c86b510aa36c45748bff1aa61a3c01b8dec989b1b545fcc6db18c52f1e29393b496b30b3c3d14ad990da222254cc0311bd901ae42a88571aee216c6b88c4d10b221546ba885b1ae201ac5fc868b1dde216454c81e310b601ac3574a9990b221546ba885b1ae201ac5fc868b166a004442b8d77195e07bc3a386830cfe3d82501c85910ae198c32e87710ee61cc4295406b966a004442a8a0310b235d442b8d770cc619741d2839f073201ac3a187470e8a32bc6b281d511b204340cf852d055e00f4071800c91b3199c1d283a30106020401d80cc80d72cd4008804910b221546ba88571aee199c33183a507460e7c46c8a99019a00ec0358b59010217e419b81d5195e0b7c57280e515b12b960e3931880d72cd442a88571aee216c6b8806b1899236642a88571aee216c6b88c9110b621546b884bf04b6072c59a804910b235d442b8d771096198c1d2839f195e0cc416f8ce315ca051c072829111b2236c4328867110223c445580bd070e2f1c9cc8b58978f021442c885710aa0e940c6810302c61dcc5e381a71d4d338e42a8b350022280c32e83a50732338c07280e716b233ee0cf8cf7807a4e2a671c85910aa35d42bf82df10ae35dc19881cb0522236443293ae99bf199c1d283a3019d32460ea8c4d8dae3132615c67f10b6216410a86ae97d30b4415980f8966b0e641d1885510b635c442b8d770dae08a46264b3191fa0ef24adc95b0cd92b66073814715c92a0e3369281084127d645489ad112925ee434897a9223379c6f183f11bd91de64be89108ee71de4338877292c303ac0748b3081f3216c42b885519fa33dc4b0885510b633dc42b8cfd01f24eda463c0e50a6503e642a885919f627d456c82e5039203e466f857b10b633dc61588c700de2a0c12d93b92765231e615885510b233ec42b8cfd166a1d1c64889f515b20b9442d8cf701f2337c344857b0976199c32e8465076207541ff8be912260964107886d118d2cd642a885919f627d456c82e510b633dc07c8cdf0d1215ec25d885719fa212c333865d0f6e1b544cc8ce310d2244461583ff166a33c61d88464985721544fa8ad901f2337c01993a5150527d6678885510b633dc42c8cfb01f2337c344857b10ae33f442593a713ea03940838c9106620b7c3db8993174b21949b149f590aa216c67b885719fa2e9436a8ce3185633c44fa86630cba14cc296801901ba0034031938ea74f30ac5d28cf101f2215442c8cfb10ae33f44fa86630cba0e8c1cf83990e8e32440838533055e0064342925507a6018c1144c2b90aa216c67b885712c233f25d2c85b10b203e49e28c2a966b012442a885b19ee216467d80f919be1a242bd84bb10960b943db899510ce2e940e48883166a01ac541825b01812e96024885510b633dc42c8cfb01f2337c344857b10ae33f45d286d5150601bc6714c2b8e86215442d8cf710b233ec07c8cdf0d1215ec42b8cfd0cce197436b86d51856338c9d38465009201bc03b8a83166a4f0c5d253a790aa216c67b885719fa216467d80f919be1a2436a8ce30dae30ac3a18cf10af6198c1d2839f0a4e4e9c024806f00ee2a0c59a93ab17494e9e42a885b19ee216467d80f919be1a2473b885719fa1b5c61586630cba0e941cf839903462cd49d3885510b633dc42c8cfb01f2337c344857b10960b9407387b7192226640ea886917d2230c12c8037041d33c642a885b19ee216467d80f919be1a2442b8cfd13ea33c43a293ad00320f5498d86811ec14eb642a8cf10cba199c42a885719fa216c67b80f919be1b5467184650092216467d86890dae30ac037807715062cd49e193aca78f216c42c93c58cf61ab207cc85510b633dc42b8cfd01f24eda9dac68100320f5a07cc85513ea216c42c86670cc6197407c93b5077e116c2328419007e1abc33d85290a66035c007800ca76b215442d8cf710b233ec07c8be90d160b8c9da885719fa27d442586670cc619741d2839f19e21d142bb85f10f6e264c43289390dae30ac9d28a8300622b640a380e501a2142c1d8845b08ca00fc03a800ca717036400640fd807e003207cc85510b233ec42d8cf710ae33f44fa86670cc6197436b93c518564e94541938b08b6119420c803f009201d403b8687166a4eb467880f9174a1d0c3a3853301fa324207cc85510b233ec4fa8663074a0e7c2bf8ad9028e03e40064ba590ae215467e83370bf2216c67b84bf04b6072c42c8cfb10960e945d253ad90ae215467e83370bf2216c67b84bf04b6072c42c8cfb10960e943a28577174b1edc4c9899510ca219c454888312a2062405e864d029206a4042816317494e2e42a885b19ee215c67e86d718564f1442c8cfb1096198c32e83a5073e0e641d883bf19e21d142bb85f127161a1c3db899310ca24e428580e5028e2b6407493aca717215c42a8cfd077e33c42f8885919f615dc3a283c30782216c67b86d718564e9454184bf039627d442583a507460e7c1cc821f03aa0804648877906623d8438c8f69047608a4724938b00c601dc0068b3501b203b4753816326de06a45d253b590aa216467d885b19ee215c67e86670cc64ed4343868b17d2106436b86d50d0a30ac67181d5077e32443bc87471be5)) (q (ReplayFast.packedGroup 6 0x4ac00653f190ae215442d8db3066a237c5ee820910b236c407b8ae905ca15fc0e4884b01f208041ac93eb154e094c01993ef870e04fc47993ed932e225a9f5c667074a0e8c04c80cc91bf258442a885b1422237c06d93e291bf258442d88551422237c09393e2a7d3034c00648df81f2258442a885b1422237c9f1c01100194f265b885f901ce4f1c4fa813ca71f23cc1c348df90aa216442d8db111be1e040948d9e92c30e9401d938e91bf036410481f310aa216442d8db101ee2ba4172857f10ae36cc425865d074a0e641c880d112c2067c3a18b710f6617e419b8991132621bc43288df13560ae4408834f0f920c7469b420990b6215450888591b6200449f1800d04122f74093812901f2367c3d1878124ae3b0a104c85710aa216c6d98399002228449f1800d01b219741d280d1033e2dc419b80f715d225843a180db10b236c4172857f0392212c1d1839f07224fa4432889511e2264c09f87b70f661a1c3bd821f05a22ffc07c820927914fa642b885510b636cc1cc801114224f8c00680d90cba0e94068819f16e20cdc2fc80f715d225843a180dd039201244258655115226ac0c48811029a4f9e3e485dd1b4d4f8e42d8855074a0e8c1c8803b007a4f8c11f8163190a2f740448aa700ba016c9f2cc4d00d5258642b885510b636cc42c8db10cc619741d2839f0732034406d80dd01b20abc296819f19a2365c4b087471cfd4f8e01d92571c5d4f8633e86aca7bf216c42a8667267e1c4a9edc1c902820304957c897132e220a49ecd97021a3342435c86b12793c5633f86ac81ef012407b93d710b6215442b8db3142221646d886670cba0e9400693db007600f401f8bf901ca058c5b88bdd038e17e49e388ab10ce24ec75493d91d1203e4657812508b6367c1d885270ae2142c6cb4ea990ae215442d8db310b236c43a287471b2e041c66840f790b6215442b8db310b236c4425811b01ee047c08e80db01ba03645ee8b711b3e03e43d185710f020b641ac8ea91eb63c540a6814b255e1ecc92b93dd933a0ae4472c86d11c94f6e9eb804910b6215450883a507460e7c1cc8391001a00ec01e803f17f2058c5b88bdd1b124f6407c81251b3e18749ed814b1a6e0c6492b82c71d614f6e42b885510b636cc19b85f9038e212c1cc83910312229c457886f10d622cc4d981af10220d4c3e4831f1a6d4f6642b885510b636cc19b85f9038e212c32e865506b24f640c488a7115e21bc43588b3136606bc40886170f92177c6d353d986b2215442c885b1b620b6442b8db3066e17e4425865d0caa0e641c8814d0296369c69b85df06321f2492b827110220ad4753c9a91d3326e446f4e8990ae215442d8db3066e17e41d2816317ba21646d8884b0cba19541cc83911d4e39240a6814b034e369c69b85df06321f2492b827110223b044d482c710de03e446f82d90569362642a885b074a058c5ee88571b6621646d886630cba0e7c1cc87430e8a1d1c6cb8cd10a5a0abc6c48137058e09ec69b925702963a226c4c85510b60e940b18bdd0cce1954271855d1b4e12840a68d891c5a3a742388e98a7af198c1d2839f001e051a07bc65d074a0e6407b80d9033d2fe642b885510b636cc030805f17f201aa9eac6670cba4f4c01f845aa6634cc40c453d390b62154333865d074a0e8c1cc845d085e010c022842b1b4e032c0d081631b122a9c5b88bdd0116053471653d193364f3e4ab889a9ae3010c006468d8d1a35c29e6c85b10aa08ec3874f359e6a3d1c2378f5ea797034c9bd53c986b20e1a9e3c3370315378e06b84ee922324446f14a998d162a629e2c64d017a21a44a953c39e3225329dfc65d074a0e649df8110a77319349dbc897132e2542434c8691109252643689489e3326e4459487982d2003242ec0d10221016648a885d10f201626f1cf191e460fd46f153b3802e0f5a657cbc7195d4eb60a089f50315233e467898b9342262a04dc3a5040204bc04d93aca75f0e949b88131013a4eb60ac8162a7570c1493c53a790b2215c42a872d0f3a1e7c3b8853505620a2494cc4dd253209d26f3c85910aa379a9d2c85910ae0ab49ccc6830ee14e3e01e8162a6bf216442a839f07220b443968de78ace1e72671c3df07752f1e1d48bc6995f01ac671928126be244433186670822379a488c91107f232ba9afcce32502198c333841100d6378c78c8f2307ea379a940c6630cce10449e34de790b6215c42a8d570daa354a671c3ab1bce4a049af4c4d90b6215c42a8c4d19c636ca9afc2ad0cf60e8c1cc935f002a4d8e11481f0a6bf003c94f800726be043a940c06b074604043a180e510b6216442b88550cce0e949408db31b622dc42fa8337055a334416f8ae5009201349aac0cf154d4a061d181010e86039442c885710aa199c1d286d51b6a2dcc2fb82ad19aa0b7c1978ae5009201340678aaa9bcf01ac333866308324a046f353198d0607ba940c3a30732034408083ab0e86039442c88570cba195415680150d0607c43b9877107d61474397812501f208a49aa80490bba4a042fa86d510b6216442a8db116e2334416c833715c94a0642c885710aa36d466a8dad16e60b6419785ed15c9379e1d583a307320ab400a868303e20344006810f00be08a26bacf2d08863d3a080c85910ae040c08087729ae300d46f64d6590ae215442c8db510b6) (q (ReplayFast.packedGroup 6 0x2c443288a910ae215442d8db30bf2071c07b88591b62199c1d283a3019e2a9c05a8d9704121d0c3a38cd101f24f1c0258c6303aa02cc6a98c91020e02da059c0f710aa216c33383a3074a033c55388571b6617e40e380b110ca22a4104874310b236c43a38cd101f24f1c0268b35016a365c33180b3261503e642d8855016a365c33383a3074a03dc0678aa71152198c32e839f01ca03e40a3853304162ba2104c85b10aa02c443280b51b2e199c1d183a501ee033c55389ab1152215c6d983370bf2212c331839f10220824072814715d2039c66880f901661064105c3bf00d601346268dc703aa00c45ff40f990aa216c1d2839f0cc603940a38ae901ce334433383a301ee033c5538d53192203e40ea804b18c508263e4885510b6199c1d183a501ee033c55388571b660cdc2fc81c70cba19549e38187009a052459a8465077e354c05b85270a3617747ac85b11b4d02de42a885b0cce0e8c1d280f7019e2a9c331839f028e37440198ae8816b215442d866707460e9407b80cf154e24e445488571b6617e40e388591b6219743a28577016e4f1c285804d076202d205bc85b10aa198c1d2839f01ca03a405b40f990aa216c33383a3074a03dc0678aa710ae36cc19b85f9038e198c1cf818b1b8e039401980b7828e2ba2059cc2b10aa216c33383a3074a03dc0678aa701660efc035804d24ae381a059cc2b10aa216c33383a3074a03dc0678aa70162219445488571b660cdc2fc86630cba1044059804d016b119459a40b3838e198c32e83a5073e062c07281470a5614cc06e855d24ea4d7c09940b190ae215442d8db3038e03dc42c8db11096199c331865d074a0e8c44a8993016233440598ae90afe0b9409f813d01ca03a40678d97154e00c40198bff1aa6075463180b7083202d429940b7877e082a05ac7430d0e1eda059c0f710aa216c33383a507464d5442a885910b636c446f8d9f0ae2253c45a88571b6617e40e380f7109602d41bc82d901f204845ee861d0c9a06cc05b80b31b8d02d64c9885510b602c466888591b62237c6cf85710412253c47888b510ae36cc19b85f9038e03dc425839907220e1c05a8ea90f661e0407c812117ba18741a9864d1a6e09ec18c814910ce06b405b8dc68413216c42a820891bf215442d80b119a223c442b8db3066e071c07b88591b62212c33383a50746048c0928bdd01f20b641ac8387019e2a9c104c25704a62ffc0ea8c62816b198c1d2839f028d02c647888b5112a215c42a885b1b660cdc0e380f710b236c44258667074a0e8c16f815f15d2082431d85711b3e048c0928bdd01f20d641c381b3010a032c55380b10169236e29388da8163216c42a837b016206cc0918bdc816b215442d88591b6208242b88d9f0c7622540af8ae905be23c445a88571b660cdc0e380f71096048c0928bdd01f20d641c381b3016a371a104c85510b621646d8889502be2ba433183a5073e0824072814690cf253c45a885710aa216c6d985f9038e03dc42c8db11096199c1d283a30f0203e40908bdd0c3a19340d680850166032c553420990aa216442d8db105be215c6d987471096264c3db889502be2ba44a78663074a0e7c0a388670411236e9e9800c90cf1a1c42a885910b636c416f88571b661d1c14483370bf2071c0bd80f71422212c333865d0caa0e941d180d1019e2a9c0268b3511be354c25e864d002a4a44006829127a6236c28d8867115626bc0c38811029216ac9f348df8cce198c20c8017077e045a104c85510b2216c6d882df10ae36cc3a383370bf22b920afc2df038e15fc073813c81ef215c42a885b1b6621646d8804901ee2ba40e4857f05ca082466893c90022215442d88df17ba03dc57481c9142219741d2839917f2067c0a4803d02be36240068d37135205841a9886f1b4e22cc30b81ae97f3215442d801114222fe494f4d8990ae215442d8db310b236c41048cd10e8e0cc40088a11109600f40af800d1a6e05846d385eb0f9e2042111c1c90bf2039c9e3420b8db601aa104c85510b60e64111865d074a0044508820b0412362406d800d007a067c5b8803f0e86237c5ee804927b20b1c07c4d898446082c008885510b628446c4925510aa216c32e83a5073200ec01e803f033e3a245b84d898416088c008885510b6215c6d98a1110b236c4331865d074a0e643a28d970a6614b4071800d24d600f401f819f1b122dc2642ce831cfd092642c885505921ce43cf4223853a082e1048c2b0412216c42a82230cce0924331841703fa07fc6428bff041207cc42a885910b636c407b8ae905ca15fc0e48a11275a2a9c0188257027e082c44c88c392fa230a9d6c667074a0e8c06693eb24d64e760959370990b088c9ce824891e707249d6424981ee3242111c85510b6237c5ee820910b236c407b8ae905ca15fc0e488571b66212c11180e503aa318c19a80d1027a04bc44b81f910ce3214479835d04920e1a111c01110aa216c46f8bdd041203dc024865d074a0e7c1cc82af185607543a18c6327aa088c07c812f000e03640cf8b710102114c9ec53f190b2215c28c88c98e621dba111c85710aa216c6d9833511be2f7410488591b6203dc57482e50392012442581f9190a0d74124838711e221944648222a7ab215442d8c630022284433386630832354c48883e907d64fc4626806b27aa) (ReplayFast.packedGroup 6 0xec457483c317720efc6bb8bd90346033c5b98aab02be00c466a8c0117bb07549f24bd9816212dc42b8855142a212c1d2865d0caa0e640248cf7033e2dcc2fb864d0896106c2ed8dad0b4216a474f4bb990ae215450a8a990786212c3a1842f0d0e0e941cf83770cc6051c57588591b6a2a9c341865d0732366c1eb80e916e6067c0d1806101b22cd21e1c3c3078a4ed25b8c72d0f392a6642c842f0d06236642d86ac885f0ddc42b885510b236d450a80b1074a198c32e839f073210bc0cf81a3007a051c57588d91aae1a246f68033155601949c548d990ae21541d283770732197421781a3033e00f450a938127151f5654c8c00885f215442b87d519aa0ddc42c8db5142a02c41d286670cc60e8c1cf88d9028e10645758d571aca1a244888aab085e37b40b180cd006e00ec60080dd03b60032217c85710aa198c32e852b085e366a46cc85510ae1f5466a837715d22dc46ab80b110ae215442c8db50d123d5450a83a50cce198c32e865507460e7c0a38ded15d600dc0198c011556075406780cd03b62364935845301b22e167a385db1d4216bc6d64b7195d20ec442a88570faa33545b981c706ee1d0c42c8db5142a02c442583a50cce198c32e8655073e051c20b8aeb02c60b942bf804900262dc46bb88d9096e17dc0ea8c010d162a647aa87b71556264c4ca805b135a265c006891f12a20364225864d1d42106c2d285db1b592dc6574868306ee216442b88550cba19541df84531b361dbc074872f1ce63a1473685d90b5a36b23eac85710aa2dcc1bb83a50cc60e7c3ea814715d51f56341885910ae0a243b8872f0e660ddc5018773065e21546da82df038e02c4425857f01ce39dc72f8e850d12355c1df8d770bee1c6c35d813d0cda226c44b895f12ae265c4c688f71156268c1c3818706021f5258ec03d271926ae6ab86891ddd10be73b8f2309f63d521bbc85710aa2854333865d195e0ddc33786710d0226ac22d800f07ab00fc94f437786ee2c7442b8855142a199c331842f082e355c4888527002e0f52217c377163a215442b8caf142a2164331865d0caa4a045748527002e366c3b7872f0e5a15a46d0842f1b5a1364774442f8bb2177421793e886ef0ddc65786670cba2dc4293846496e3216442b82ad0ee522ce39688858cf619e21bbccaf00c6003c5b641858396022c31080bd10fe22144dc897d116622b40d8837703092db642b8855142a4a7a346c68d1aad2c760b1800f08631a0c96d41e18cea1dc20b1c1e102c610c41d580d9163a4f925a4c55d02612c7658e8b358032003258ec667161719742324ae98d024fc20f0c16308620eac34181e115cb034c9654aa783920b942bf813d27a21eda546c9b3115f255c4574a118e5a19e20f0d38b03c20064501493d879211920b1c93d02c526ae333865d10da19e249ec399072249d418c486f8d0219e2084c10916da2d240a88b0a821304245dc814d1a6121b6340846487970eac33c41638cba10c41d5885910ae19540b1886d0bba1cc434187710ede139c00681e1079521b632e839910ae215433383a30e5e1fe436480f890cf08a49f243cba7ca199c32e846507964fc20b1c86724ea058a433c85710aa1cbc3fd41638cba0e641d281a110aa199c1d1886d11b634c443780cb02c62a345dc814d10cd21be42a88db1a6219741cc83a5034221b4218886f1d5624f474e85ad12723a7a49ec3ab10b2215c333865d092610e421f866f0cea0fa43b78925877e1192437c08510aa215c69e83370bf234c43a183d90162212c49c893d1eba20442d785a513523d444378493124a346c258847c927b0eac2d985b11e863874249817d087e4e6c739493987560374398924a91b73a3c78383051d9921b642b885516e62db45a487cf1e0d10c61d18399016f08a405b40f790da22f205bc0f7008602da07bc20907460e4407b80b727ca10bc2158431258a090c32e8399074a0684058885710aa236c5b986d71639236e1d281630cce0e8c06580b110ae215446d86d71556321c6c6804b011a37f246dc0b110aa314c6068b8518be1bb40a68ea2816f199c32e80b690cf380c71680af1ba504260a7814b17b1040638c80b081ef0e8c1cc8228816324f407b80b110ce388a058c93901ee215442d80b116e24e441cc865d074a068c42b8a1110b2042408088db0ee5040642a885b01622dc41cc80f70cba0e940d18109020224e49c88a110cce04349df84608213216442b810902161dca433c93910aa216c33383a3074a03dc0678aa7127a19741cc80b116e2068c6f980af1c92219c00b846490cf215442d83a501ee19741cc80b116e20684020939110cd24e642a885b0cce0e8c1d280f7019e2a9c49e865d073202c45b881a12722068c5088caf1be6388c0578e49127201045ff803115d203fc006493d873203dc32e83a510aa216c0588b710346215c6d988591b621d143a3893c9273215442d866707460e9407b80cf154e4f941cc865d01622dc40d18caf10ae36cc42c8db103aa33443a38df31c4602bc724865d01ee0e641d2885510b602c45b881a10082068c9c88a11259523c674e84471c0522a60e388a891bf15dc0e382e501d222a60a089f5030d219e508800c90cb138c295420b8d0a0f52104c6670cba0e8c1cc804501f308a405bc46127c902d6020938a81671d1c16f82908163)))) (q (q (ReplayFast.packedGroup 6 0xe8c1cc88670cce2c2c05bc05f003202dc01d80430cce19741d1839901f102de42b8855142a003406880b702c7057c42b885510b236d41cf83991cfe058c6cd874919aa036c15740b790ae21541d286630cba0e7c1cc80e5016e051c57581631b3603a45b98bb90345058e0af86630cba037429640b782c602dc42b885510b236d405886670cc63bbc34484171aad061623083d0816f02dc058885710aa21644d58db4816f017c42b885510b236d450a80b107460e6400c8eef0d1630040c2820924d602dc006420981b203440af885710aa0e94331865d073e0e640a38887033e0abc54c8aea830b215442b8019142a06140039254830b0e7c42a885710b236d40588eef0d16300402f8685003228541d286630cba0e64935800d008206845b98185028e221c57580e901ce366c1ea8cd4830b0e8c1cc829d26c5059e42d8859013710149f04063801e33da02fc85710aa21646da8a1501620e94333865d0caa0e8c0c28015019a2aac55380d1001a017c6ab868d0d1239040578e1f111233dc01f8b851ea9017e553805f00c60074717406380362a9a02fc09b10ae215450a8185002a03440068aa70162199c1d183a5019a2aac25f81cb01ca017c0af88591b6a212c3318655072230ac20c824507ca36842b88063038205640b3812102d22dcc69e87a31b5a0cac10480af26e9018e3428c2b0136215c42a8a15030a0054068800d154e199c1d183a5019a2aac0af88591b6a02c45f08137059e08240578089190e07e460081ef03da1a2c0838e1f00c60f5a122cc2b00be026c42a88570cce0e8c1d280cd1556057c42c8db5142a36341f681230ace2f8404582099c9239043d48e4c8137215c42a8a15030a0054068800d154e199c1d183a5019a2aac02f8aeb006600c46ab8c01041208546b2889707ca10bc0fc809b0489225e06893af048b04441ea810e8413215442b866707460e940668aab0396061407288591b6a15fc172813d112e265c441889b12ae25fc5538031180200cc6ab8a15002a034400680b1097e096c02f884b0caa0e7c1c8821f0d0e101438f82090dca0ddc1228c87085e08b4252803f1c0d2a9e02f8dcb154e30ac0108dd6954f057c6f9885710aa21646da80b107460e7c6f6868b0f5230046fa821f0ace2d62104c04910ae215450a86670cba08242328b73009a35da46cc2e3041d222602f885710aa28541f5855d00bd1a3642d88591e29061642b8855074a199c1d18185019a2aaa0c2c05f10ae21541d28663073e051c575818500221a346e880311802221c61592571ca9221e0af8e7f10ae215442c8db50cc619741d1839f0732321410f8249055e33543a48d9b0a5a1f5639b92608d1b215c42a80490d1a355c1d2839f0cc6051c57580ad00be057c42c8db5016219745dc8b7301d2366c2998405154e1f52346c85510ae0e941cf8663028e2bac0af88591b6a02c401988891be623646e8418590aa215c1d2839f0cc6051c575815f016219741cc81a3030a2dcc07480e71b3633542998685110e012c0268c671aee07541df8c0127421a32443c3b110ae215442c8db50162371c44480311aae30041eac3bf17b9017e42a88570cce0e8c1d280cd1556198c1c8805f082e30ac443823f27bd017e02f885510ae199c1d183a5019a2aac42c8db50162355c34483d51c8237b40578e1e87ab0f540b1c68502c50f5642a88570cce216c42c86630822355c78a8910830b38046e880af1c51017e42b8855142a0e9432a839100be2f840e08071802233da02fc85710aa2854038800f07aa01c4072885710aa017c5b980490162199c1d183a5019a2aac25f825b10b6197432a84a11b1a022c0c28e3d029205340a58dad1a7a177c71c846f0fea1c347224bd988a600fc03d407190ae215402f8b730092199c1d183a5019a2aac42c8db50162198c1cf814715d6004403883b11112355c20b8bd9006230045538e69004a30ac72a4bd990aa215c33383a3074a0334555805f16e601c433180b110b236d4024839f028e2bac1d888891aae105c33e801110b6374455386ae911315fc25f825b03961a2401980c107fe22244cac8fb122501c642a8857074a0e7c331814715d6057c333865d082214cc6ab8d9b006603a46e8405f90ae215450a8bd900be00340398071132a319a5ecc0d100062f6202fc85510ae02c402f806118ce1b646bb4bd990aa215c1d28a150cba0e6467d4bb982be215c42a8a15074a198c32e839f073203940a3819f15d600f400680e101be05d41578d9b01d63352553c85710aa2dcc07480e71b3633541df81d5010508261d2865d07324e440d0820900192a665b980e719a9265642a88571aee1b64058491f81d217cc47948d982be215c42a86630cba0ec428188d8910f199c32a83a30722221a46cc5331b35221e2538245085f215c42a8d8d0162321c376885710aa363442d8c870e26023472243c392ae221a1bbc25b097e02f20b1c85911b1057e217868706ee1d0c42b885510b236d442583a50cce198c1cf814715d62a64553815f0822058c008885510ae2bac50a83a50cc619741cc8cf7033e2dcc0748d9b0a5603742ae800d12c204c20afc85710aa21646da83a5073e0ddc331814715d615fc1728743085e1a1c42587b71336255c44d81c9027e2a644ca899712a2264c4d6891f142a199c32e83a30732) (ReplayFast.packedGroup 6 0xee24dcc73d01b60a1a4d6c0db050926862d78424933f16bc2704997801e045a4c6c0d11a1d22762be889c885f07142174985838e4dba4c1c1c7265d25f60e3937492f30d549b541858752061207cc1c901f125de1d7934892df071c97643a5802a0e9248fc579123d237e2f988de92af15e44bc40b3866202ca1eac1c907a9252e42c9376928f0bbc98848fb90b22b123dbc8510f6d1ed642887b48f6321443d84189838e06220c3c1c7030d062e0e3818a906721344194835909a20d2418c84d106102ee0e580ba8f6721443d940c18396030205ec1cb017905060e481408277072409d413d839204f209fc1c9027d2046427881091d723ec47548b191f622c2494c957128d23b64ab89289177255c45d48d591da2352452c8ed1149224e47688929147252c45148919296224243ec94b10f921de4a58876924f25f4493492192fa24824a0c997128124ee4cb893a921f265c48748e1932e23824a2c9ad128923a64d688e8928726e44a1496992ee2612450c9771141223e4bb888e92cf26344b7487b931a21ea4b1c9a112d121c64d0887092b3267c4c14953933e259a336c9630cd919364ac864c92a3254c326494f92a219324a6c94f0c9923de4a6864c870f23dc1c348f591ea0e1a6dac3a924d506b60e281ac835f07140d741b1838a06c205fc1cb017d06ce0e281b29aa31b246a848bd90aa22f26d9c85926452f660098bd88417006410540b7875a02da6d8c33b26b110c600a843086ef072c1bb468d8bda1a326d6c3a92765369e1d493b49b430ebc6f14d9f87524d3a6cdc58926ad365e1d4931a9b1b215c9824d89802a4bfa63cc6ef18f1033e0e980ce8193074c06440c783a6031a066c1d30199067e0e7819e87a70ea41e940cb83a6032a0cec1cf0339066e0e7819a8343073c0d0443b875a10ea394c85b0e511c9e42d872687a30ea41e843d787520f5a277c3af09dd13b61d784ec89d70ebc2754d8790a6490a1e7c3a9079d0fae1d583ea87d30eac1f444f1875e13c2279c3af09e510de1d68436887f0eb421f414783a2051a6bbc73124fd10e61d68438887b0eb421e481f90ae207a3e3c8590f8d212642a88488f8b21643e247c390b21f0a6b2c0dd249907060e681c0908f2154423484590aa2112421c8551085210642a8840903b215c40e481b90ae206a20ac1d3082935761a3932c9aa70fbc34848c1932e2302600c8030ffd23e61c3864d266a23e2477c8ef070d2ffe1c388fb11f12f760da80a49347165c4af43ed87560fb24afc0d91aa50fb624e83ec926b19b493c896312be252c4c6893513462f74270497580822ffa254c66d248e25d2251c4a90ca6128a37bc6bf0ded232e4dc88ca92e714d4606495d8cda25744d089732695269e42c88550f3e0ac4600491b8fb2269c48d410190460402600c66d12c649e44a58bcb1801082642b88550411351642c88551a89355e4028f609aa706d49c34d5190ae21542eb87350fed351e2cb82fb2535351639c8d3d85961e7a698c7a90f11346e42b88550ba21fda4c7c977131d26964bb89a49a1f0034082813099ab33ec7804bfd8bae1fda5fdcf3f19aa3dda5f8c85917f62ff43448bf0874b0e94331839f028e04c267dcee90a7a3b6a66fc80500bd335629e8f5c98a7314c0514cd199a24ec474f4cd18b6216b474e4caf9eee1ea47b94c918cba19542ef80e10bb1321e42d8857016236943e68d2a990b1afc402926f0fae4b944af499590b621544ca4c7d931a25d2638c6bf1046317a49ec6670cba24f2633c8230fb1318e36185b30849317e3ec885f90be268a629d3d719bd2fee42d88591aa2368c3478bfa988b31143d14c51804a3ac2626c0d9036a04da622c2b124f1303695284e0980324d42704be99e020e8c1c8839f07323ac45f493028def208c37b4bff836a02aa5fcc9a112e52f867b78f5b15d23cb24b2c9650cd92f763c187d897971f443e7805e9773215c0358d0f0f9634225c2c4431d252dce3e58c3696db342c5acc6d71a1d2c2e1f883b8952f30c43e68c5c94db111c71246ef8dde1bb40584a3b94da2a5c0488a3a94e32bac520809114e12bae045808d17112a9e14e9290953f16cc54cc6c324d928566b58d690dae31224d5c06b10b6215c6ad86e9188a1b5c6ae496192c2216c42b8c7d1796361c0448a9f00ba016c6ad86db18a126566388d470dd635124bcc1c701d20b840a0489d82820ff44ca889c92931d643b486788deb1b0437a842124e625e245ec6291091226e3178568882b134c13780cc8827104c3308414912f13242fe866a8e3f214c38f41a390ae0bcc3b087c28233073c0d141138232000c08948898c9e194c23048878b0618b4261866a90cf19349e181b28d1b071c195814f030d10be0d785b9129222f21eac573027909160e5804d0bee062a0b1c397072a133403680ce82bf1cc41d780d70a3a13c207cc2e50afe19349db813c816f00fc21c405f81f202dc008805f00762db205bc85710aa004402f803b142a02dc5b98163001902de0af839f0732215442b8663016e19742998d9b10b236d4122874919aa0abc1d2801100be00ec50a9394848b215442b83a5073e198c0a38aeb02be02dc32e85331b36004450a83991cfe03a467d8b7284131cd43fc4163816e057c42b8855142a198c32e839f073214cc6cd816301da335492a82ae81f3)) (q (ReplayFast.packedGroup 6 0x495c7604ddd9da60fe46ee4def87ea37ba739d2a309bd39967398f1f09fa39929d3c65d0caa138c2ec4ecd90b2215c396876f09ea3ba49d38ecca98f38d400d8ddca98b23f41da54c38d8249b296ad3cd03820b1c96a54c18f523d3237bc85910ae36a43e68d2c895312a437b4dab90b221546d58bcb1a754e5e1cc8391272e0c6aa5fc6c31505523e0128eda9aa3523c77a420987320e441048d51063152f6a438eda8f0b1ea43c24d1b8e76346aa5dc5d301c252e62ae84f2a96f0eb432e83990ba603840b884f1001a042c08c54b58d7e19b2a59c85b10aa124438654b188820ee26f6cded0dcd52be27c9310a95b198c32e84e30a5152ae27c84daa80f501c26d54a981c613caa53c12d0155320642b8c870dd6320463454a58962528e9d4894c98a706d402080b518a604ba032c04102de019405154a18d5a3bbaa4fc8fd077532063758c80a93b1104a38549b8b5a3032a4cc6e919051e1e3c3898f25114a1e943827499031f346404ec79d8e00746fc54979eaa13e47b04e7389f2140c73954958ace4dc2a49c41927e552462b383eaa917522c9b852d787460e7c1cc839125ae3ac2a47cf0710463c02a46c41907d1522e068842b00193af67b388231ec51b9e373866c97d33c04777882318562fa273bce771d79522696c89630d2d521e00f8ddc98a30e8c1cf83990722314476d4f4792f626fa63ac7cb181531ce7a38f3107e23c6a4cacf3f1e5e0fc47b346ef90b621544ca86ef18e61ba463a548587e24e4aa41c70b1091520617687c4a8ff072c4a8894f10d24fb405f8381028151f60ce81a106860452a3dc6590ca216342c3935ca8f317ec2ef5477814251aaa3ac1c128e703446b8547180320f4aa37c347045151b61318728978b2f140a58b56a8d70dc40e0546985ea051aa33c5890b020f9aa32c71927ae1b82a31c73b0baa0384278546190421bc2a2fc7a90d255176055945b814a516613080cea8af00747fb5455803a3fd27d8c01d1f61490e1159242a8a7245c21054518c66127aa27c3ef07d551362c38146a247448c00f8faca897007c7e15449865a511e4089445a7524d32a21c7190d221df437853f788864fdaa20c21503fd50fe29a84f509dd50f62ea80e127a550ee31a81c0a66b088499a543984ca08a2a1bd3f126dd2c761d78b1ca6fb0ebc9be5435868209741d3543390021fe42ff94009c3b387470d83a6a8631ea434b542f89f21d4aa16c2b304e91d3e3d4874ea82b0064342941504da0f4ca15c4cb26a150a62b48130a60b1cf414c9304a84f09a439454258b0e15a2a11c01f1f8950861f98fb6a83f13141f4541d842a07f2994d32910692b161fc8ac4a837245c2115419853e0a0aa0bc5af249e19b448b92ab1eb5505600c86850e5609b413481eca827498c7014fc780363f1aa07c49d281d50460089250a81f0fa43958710a81b140c701540b8a6a1372a04c4dd280f0fbc29a83ea810715749bf83eb09860fac9e984090b7d01fe041800100fd501639d84f109de15242df448989124e6aa01c8010fee0cfc40f5401868a207a703ce0708494ffe17687c2a7fb122420383e8a7f7038c14253f98886493c33680dd122e24149fbc4230b2e13c427a83bca7eb037427753f38aba0faa9f8c46726fd4fae33e840507a54fa62218ea09c4b1ea471253e781ba13c22dfc5bf0b9219aa92ac03b24a94f8600983d2a7bf1ffc40f838910914f6636f93d792da256a9eac4ef00060f5a9e9c73b09e53a86336890526de119c75053d1a4c60ee29e4c4dd126224b448b926308423a241da53c7926213729e1c6c51109086610c82c103fd4efe2378a82a76f132c39453b5a5ee137a9d9c6c510dd4ec638c8694842f08cc10b81fca75f05c40e781950cd54eb627e84dc910b1cbc4424eab8b5e3aaa9d0c2e511f14e6e20083e88ffb10141f447fb8ffa19d43fd5395802e0f429c8c4c107a54e3623783e2a71722ec1c35389a66626f29c3c92712a14dde20283eaa6eb110427a83d6a6df110c541536b91fa2b129afc5850f854d5e00d8fc4a6ab0ea433e8678a69f200c36e53499c7220d2996c0190d0a08849969335840607b2997c2b1040607fa996c4410db20f4c1f78694a6470fe47d9531b8f521d42988cded0cd94c2e02081b501454c161868284862b110c2d7926c861f0c3c18a52ff854a084c98c52ed88ce2a0a971c28b04e94b6e3428de2862b0c541d352958c1a0d2c08c528193264ea4408527f846649be10881fca4d71a14930c01108b20f5a926c447015e015a925c4c504da4d42923c44309f60ef2921c2b104013d6e4cf84250a6a381a78ac5af07d20fac23385351d57109497b899e9d5300f494a4ea3847607f2750c3e907de0ee274fc49d07d13a4e27e828b25313a261f78e8588ce0fa2741c4fb1ba539de16382009cdb1cf406d82c7050d39a616393889cbf080c11581fc9cab00f400983a9001921be1d4872f10dd39363d492d913161e22724c6c51c8b0eac6e84e41867608a271ec4f909b938e64aa89c09c5f0fbc1f44e2d8d0a0f5a714c29f1be938963c2869110421c5c3864e1f8d0a00641eb4e0788ce4dc2701c443077937f61d580709beb1cf418b80df050937b695584dc9bc700640f84dd7a5ee108a6e9d2b709b9374639792e29b9700f4069818d02ed371e1d58cf69a1f111c2104ac58886) (q (ReplayFast.packedGroup 6 0x1c260ad8def1e6d1bde79883f51bd11bd62378eda83eb2e140adc3ef02b607d437a8f510d7a4bb237acf5108822dc49f08a6c83eb07d436292c5093a531a0facef507920fbc37a81f50e123c0237ac6bd0d723d2a0fac3a3073e0e641c887191d0a493c96c8c7d12c6262c1f5934b0d2614d411582030f1207f40fa8eb08dbb0eac97843c98dea0f2436e815b07de3b1c2cb885710aa1fec37b87098e6a379a37bc39907221bdc92b83191d8649d43d48ec08def0e7c1c8831705a20eac333865507460e4406c83e90dee12941208c528def216c42a83a307221274362823f0e1d1bd61e483ef07d2119c1d586dd0b2e056c33386550dee1bd425287090cf22d944648b6f1ea2392439a880a96df1a24058885710aa2dbc3fd8e490e6a0bec5ed8f0096df0fbc5f046f59dc21bdc1e483ef07d2127411584670d123bd46ee947108821bd237bc3c907de0fa41f586670caa0e8c1008c73094a1bdc0008011019e2dba639c3c907de0fa4233815b10b6215438786b70d8a3d445f0cdf907f22a0ca4e8f2e8def0f2410083ef07d6056c78383ab0aba0b1c05a86f696df04b40514b6584921cf43998cae8cef19741cc803b008206821e4c6dd0b2e1a1c42c885710aa0e641c88b6f170a1fec39a87f70f3e19dc5b2876f0ee209ec18c86670cba2f84230845b079233da5f0c3ef28e224425b2cb8510aa2dbc39a88590f3a1e7c34383ef0cce198c32e8be11a8a1bdc095891116ca3954296846117e3005c1e94be190b221545b78b850e6a49625c2c15b1e7e0fd46fc4b6f8d1202c40ad83ef0d0e2dbc4ca8f7711922d943d4877d09ea4a247b992a315d213747ae4b6f8dba165c34480b110ae21543fd82fb170a1cbc39e88c916de2f6e3d4877f24f23c4a5c2c8570dba165c42a87f71db61a2405886c516de1df43d486670caa127c343885b0cc624447708ef51df611bc57485691afd2dbe9678f3a904b26444db88328def215c42a865d0caa0e642ed93010ff51b76344815b07de1a1c46488252512256c33692a312da49cc36e844128e22dc437b842508ce0fa448846f78d0e0fbc220947110b6215c6d28c731e360ecc6ca83eb0a6a138c37b8f42904b23241f78825088251c45b74b719ea2110c7974b6f9dc2110c76948c98d7a3b82412d26d02b63d4434483ef0cce1974412845b16ca13d44648f4d15d24a247398f42919313d442c88550e861ea43a38f4f0e6a1e7c3ce853511923d0c95284da9193216c42b8855073e0e64271851b0ff6331c13d82ae904b056c7a8868907de1a1c42d885910ae35a49449471254631cc78d83eb0a6a1bdc7a1873b0faa138c3b7880ba9823d3a37bc85910ae136ca5584f5259a3d320adc3ef10b6216442b86670cba19543e486f701621aec5b787cb100a056c405882508b635a42ec8b7124da23247a64b7190b6199c32e845b12b6498c32a8d690bb202c442c885509ea13949d3879d1ace1df41de8f2c904b2d945c2882525124a8c27a83b115d22dc429a84db24da3d0a5b8c0b110b6216442a8d9d0efa2dc426f8be0970b1f2432e86550bb22ba44124b658cce19749a283cf00261182412d26d1e99202e42d88590cce197432a8da31ada32442ef84611caa116a0adcb6f100a1bdc05887cd0f920fbc42d88590882056c699947107320e4418d92751b55056e5b786f701621f2c3e4865d0caa0e641c8815b0292177c18f8c8682b70fbc37b844116de51c435d80b102b6187c40580b118ea3c6a405c68707de1bdc2208b6f28e202c40ad88251aea2d94402885910ae198c32e8443089231cc7a68e1907561f54396803d0ede2b94295415b87de11045b7947116ca2e142bd84b51012212c4a6815b25d6202a5c2cdbb088636f25b2cb851d39202e32e87c90caa0fbc37b80b116de1f2c404880b17b61764402868710b2215c5b2844318e63d34398876f274e0faa5b2c65d0caa1764058885b10b2215c42a8f1b1e56111c398876f03124e9c3ce8b650efa35d25edc44110b62d9ca3881890892111c78d415b96de20242bd884b096a23dc78c89550d1e1b6c22088050dee02c43e587c907de216c32e865517b62fc42ec8c8728e2056c6ba8bd3104e06ba5f8cb6f0dee02c43e5885b17e2056c0b28bd306c206ba5f8c44116de201437b80b10f961f343e483ef10b6216442b8c8728e235d43be8d2709d24e9c3b78d1f07663caa5edc99b138202c43e4865d0caa1dec3d9837905be4bbc3728bdb0bb20ebc39b933c97b7216c5f88c5b03aa331a5b7c6bb0dee02c43e4885b10b2215c425865d0caa36bc2bd8da90bb236945e5861519a2256c69a814912da1b7436f84b50bd24cc45b7815b29962f6a998c1c70666014499854cb838a0d84996c1af01ee19326d5cf4d08863caa6d4c6f707de1aec96c895b12c625b436e86df27e61a1c99689108def36a434488050daa36ac3e687cb1df61f241cc83910dee49d418d46f78f922164333865d0caa343437b845b15d217626d5c7c90cce197432a8399072201ac22d8efb24ea2ba418d85d91b554bb697683e89b533b8434487c907de216442b86670cba1954a6586d91ae6116c78f94cd0bb236a4a67c5ad1dd1533627a86670cba215c42c8d7308b61b0c574895b12b21d3477d54cb8d86532c9ebd3d70dc5532e220844328e23b4aa64c95912b53c7e1d4820a9d83) (ReplayFast.packedGroup 6 0x19bc33887f90fee216c19a870d0412197432a83a3073e0e641c892570bb60c6496a8eb0905f216c42b8a148d1f232478388550cde216c19a870d08ce52fa1e4c3a3073e0e641c884470886384219ac3350cc60f2435186670d0a1062210c2c7025d0f261048ee10cfe1a0c19a82090cce1974342930f03ba0f247af8f611e46110c210806b17ea1a3c41743c9866a077433382090cba4c3c0ec868516b22fdc792844317ea2fec34483c897f7216442b8d730dae312a5fbcb59066a077433382090cba4c3c38c846917eb216c42c88571ade35b43a38ca896b3199c104865d261e1a147b4885b1e5637cc38c844307f235024d3c5af09bd20be4178ebc8dcf165c3734995a666253a4b9ce2f0775259e4688274866b0cd41048ee0909732fc0f18c54866b199c104865d261e19fc34186851dea19c4337885b10b2215c42a83351ec23c8c221806b08421a3c7b188231ece1fdc4178d6f1ada25cc3be94ad1acd20be42a88570ce219bc3fb85970d721ba4373d269083d108633382090cba4c3c035867f0d72216c32a849f1e6a10846ad92730dcd1a3e338885510b21e7429a866704121974987806b0d0a19fc791868310b6198c3ea85291eaa525c6f68d5e866b0cd4234c4430d0a3b4a19ac7190162199c104865d261e19fc34186850d7219c442d885910aa212c33189671ada2fd4171868f1a82103c4ca8dbf134e357c2bb85f1066a3dbc3d9879d133649046ad861f08d2255219ac2e3104620bca32833504a2511a4d3cf2b09ea53124cac85b10b235b4331865d0f5225cc3a2852912b61f5493183b51e5925ce42d88591ada1d146af496790b6216442b8d6f17ee1a2c6b9493d807a063404043c9879230e2104c66f10b6215410494b30e1a10be24b8b651db508261048ef4878f19cc94f4209885e3ba43418209078e1c64217885710b6198c32e86850a524b046ca420984120f1c3e486e5127a1c6405887cb0d7225ca1e3c2091dde19ec1e386e3900a3bea1e3c20900be208c32e8eef0cf6198c217867d0a520f1c35c885b10ae1b8c7b78f2d09f236544ad86d913291b8e10486b90ce2216442a83a3073e0e641c8879d0a6a269c6a293028dbf017c42d8857293231fa1e3c2090dbe1b8c104842f0dbe02c438c805f100a259c430806b0ce2215442c83c70f3a14d435c86730cce197433e867b1e561194741803f1cfe003c4d392e11e25259e7aa867b1eb11b7e217820916b2259c35c867f1eaa1c6436f88050d063d625b9c00f031a034c08b496792ce49c25acc3c716b2082435c89730f964f5a4b9c67110aa21644b9879c96b30824338885510b20f1c3ce85350d7219bc2208b590b2e30325acc7c910ae0e8c1cc8391087a011401f831f04522a5c5e58b72878f08241e3886110461a0c7b788050cfe1ae47b1871927b1218605886d500bd0f1e1e388230cfe1b8e34180b100be1c646ab43c78d72256ca32896d1ec61b8c33d88051edd082642a88570ce219bc10487f71e0d08261e38bfb0412165c21786710cde215c42a865d0caa17743fc8ee90d723c04430867b1dde1c6405892d92512258c95184e10a6a2d6467d48618d72218435c885b10b2215c77d8eef0e321ea40588daf25b24a24954896325463334a2f869109c209ec3c192c890c319f44304bfb885e19c4337885710aa197432a839907220f1c94e85dc96b30fac3be8d52878f08242cb86b9085e19cc0228b591eba3ddc4ad92d92512254c5fc92a309c2137c29a8bfb01b200341f59371078e0fbc2338f2f288613e47b3867b1ee508262cb86b9085e19c442c88550f3a14d41048c0d1eb92f8602180aa841319c4337820910b2215469e4b598ce219bc42b885517f92c4e02285d30879265693183bc927b3bd46a886ef016219ec38c8eee8ddf3c1c6a88cdf1df510be06e842f007e19cc9f1442f8d0a19bc21786670cba119421d80430ddd244601f8453087510be06e866f1a36135c339885b10ae199c32e865507320e44629855d17c20c6c488800d008a010c01f842b086a236c99f81c126b206849f2842f0d0a19fc46d839907220c6c42d8857127a34d4695924118ea1f2c4ca442f985e30dc5898c3116fa17d430a87cb029a0d84217493d91b60e641c8831b10ae2d62488cc530aba0e641c8866f1a362f8418d80dd10b6215c331865d00021a1465784e3087a24f46cd807500e6003c0bb853311b619ec4888d051a0e1b5c6164caf8d0a19bc68d867109e2174c213867f195d2d6636c8b58995f49044888c7591b60e641c8831b10b6215c6828d070daa33fa629c68318a531ce20c83ea98a70374339867109e610d4006928f09dd314601993da97c31a14628868317c1314606e866f1a3619cc338839907224fec141831f025a01142e994b702e20034039843c97c3037433986710cc6197414e81e70a66003421a84f08ddf19bc1d18391258a4dfc12186850cde4b1433386630cfe103c48886ef1de92f6e2208b858d7a2a0a4d5c6670cba0e8c1cc822908c2383422389ab1de92dc623a8ef496df203c47c4b65804638d2536ca831193111c706480b8d7a4efa384cd451d991bde34a86f592c64b621e4c85b10ae350436b8d4283eb14f4988415b90b62154333865502b607d41e486c50e1a12849e68c508793056c1e486670caa127c38486f70dea216c42c87191b09))))) (q (q (q (ReplayFast.packedGroup 6 0xe4418d816510b6199c32a83a30d5e30ac12081f71902036421383a5094e4b5c9a081d718110e9606c815b075a06d41d280b485733c1c77a882b10520e641c8806b1aa21ce418d885b10ae0e8c69a86eb0dd231b468c8241048607cc04280a1176e0b3c42b88591a721dec66e82d9057206cc45d88e28dbf1b7c0358ee90e6e354236fcee900d61cc402f86e31e0d1b761048bd68d1f05345a3466398da31bc3e58c688cbb1d4c26f8101a556261a035c06b0201092635d927a82031a3c0ad83ad02ca19e2035cf070202092440287cb016201ac38c816510b6216442b86630cba3bec777876f0d5a0efc93a93a517d2496c29542499e0e04045e586e502b6216c42b83a3073e0e641c8805f1aa21b743758c791a6a0c6c1248eb125ae124ca4746dd8dca017c6a8816510b6216442b83a307221b741208c830e321b7ca5046dd8dca017c36e8d508dbf215442c879d0dca0e8c1cf83990722090475881f7004a0f9476d46dd9e0e04045e586bb02ca216c42c885710aa0e641c8879f04920ac418d8c6d1a6a07e438c86af24f23c420fbcc790dbd040608086e503ee49d437741f782023c1c35d885910aa0e8c1cf839907221e7412485351d62009476d87d5181a3ba2080c6e51e0e216442a839907220c6c080880500be35443ce879f190a236c29a8f070d76056c4b2866d10c6243495581f7190e174c92241f7856214d402f816510b621641d1839f07320e4438c86eb0dd23bbc35786ad04060fbc0fb83e31d623b6c0fc83e50dbd040678386dd1e0204045f4470991aa09da36ecefb02ca496c384468f82b61b1c77a467782b61b1ca5943c98d2a4cd43704167892610fa0adc16702b63c1a0b3c6dd297a059c33b83c90e76005447881db0e9e1a3a478c66702ce198c33b94bd07921b740b2885b10b21abca4946dda97a059c33b83c90e76005c574868f8aba2dfa33bc6670cba1184009845a8793059c0088167297a059442d88590cce198c1e486770032075c3578419185e0fa233bc1670792006400a868e87933b8400c83c882cf2f145fe94bd07563b840b2865d0caa0e8c1cf83990722003436e803b008208a433b844711e20f241eb89610bb638742d7816692c352f4331839f0aba4dfc28d809d028e04c233bc165297a0eac5fe800d0dba01044b0867907460e6401d82290cee2f144d5937f1aca02743fa8b171d1d26aea5e8bfd0756003436e804107460e6401d8229178a3b8432e86550bb62f6a4b0c85710aa197432a83990722311a36ed4bd1dc21af44b092c70dba119c6e38a6c92c32ff4a5e83ab001a2f1442b88550cce197432a83a307320e44252824326fe26ac92b85db12c21fec18c8e7700d61bac3748c770daa1b7a4d5d4bd1b8e26aa4b0d4bd0cce1954252937f07460e44121885710aa19741cc92570bb61fec18c8e77008e0e4432a83a30486199c2528bf712c238d25edc1671d1e16bc7744bc597fa2f145fa8bdb1c692f16333865d08b611845e292c697b73b845ed8ef498bb033403c4c5389fa4a9a5fec85710aa197432a83990722037406c80db17f9312e311836126c930be2338b851dc12f6e23a8bda978b52f41d586670caa36d475486dd09492f0e311836111f12f06145928696ff000ca5e86630cba0fac27783c50a652dc696c896327612db615885351d252d4e5a98bc1029634225aac0e10baa05c24d5c6670caa129471a8ee116e226aa58bc85b10ae2c5c5b6885b10ae2f1436b8bc302962d5258bcc2f162e052c5bf4c4995de2e0c0a78b7c8dbb52f40b2885710aa197432a839907221b74623c73d0e762ff618c85db0ff52fee27185da97ef3b8423a8e3497eb199c32e84611b6a116a5f9c6d50dae3052464c8c9197d2d661bb8869115921861018696905f258c4c58697265e1e22035c86100d5059e42d885702ce312462e86d518b5059e110885b10ae4924417415b82b652f40b38b591da52f769b8890108ce514a5acc15b1dc2059442d88590d5a0fbc361936a94070b942bf87b50e3e25ec4cc474f82ca35dc501415b8e9e2d64777816502b63b84361885910ae3bec57487310ede3b4c27a844329892ee600c81ec8e9f52f45ac87d51dde05940ad8ee10d86216442b83a30732201478087a91aaa4b64944896312d21a5c3a78203051207ac0f7938104512d6677094cf1dd22d640088ee10d8652f47709289249e4a9c951891709c214d49b883eb08ce107c22084f502ca199c33183d708312d667708b591772199c32e84611dc21b0c54c83c9088e4a9c0b284f51b4e36b471184fd1c012ee636183a3073e0e641c892931c392d66a678ee0942b4aac212846725624dc245fc535117e4dc2373c04117b911a62b382d0841334bc0a58b6a82cb08240b28ee0866b035c9734165866a0824339885b10b2199c331865d08d21b9c031868508b61a0c33f80111df614cc7778b1d02ca39940ec8d611abe1a2c5f9468f9da60e7c1cc83a30722396c42d88570cc61974774852b09f6311c6b186d71abd059633382090cba0cd4373868508b600f42348673001a2c740b28ee91e0e4e5c64885ad0d1d232636b8c188dcf11a44648e8f153e3c1a347c85700d635ac3e68bb882cb19c4337885710aa1fdc3fc88c9007a059404043359c1a111c337885510b60cd438684670ce21a3c42b87f70d7a1b9a464c85510ae) (ReplayFast.packedGroup 6 0x1dc67d4f2d85e61d9c3e34f2b84ce033a792c51f0a46075a791c3eb09864dc278dc43d098210fa6d6c6850a3636b2789c00300024e0a788c63710893c1e27c931a9a8b17f478f84c91a893c0614f87330eed3bee33a84f29deb114c21c4eef8d92500a615c36303e230ac98c4b6588064d1232ac4c10e76195439d93d316ca13c2774c50d1b2d3b8627d84de9db71ae44ad4ed38a2215342764ecd8d8e10fa763c4050cfa1ac2761c0df27093b0610a86b09d3b19a432f845b1d393af6001807a9d5309040514e9d83a6073c008807a88d30e740e6838f03a204bc23481309d1f20e43864e85853e4c6273fc2fb04ed39de35c94649b5713e46d594aa9ce707340e880d9059e04ba732c1d3039a396e24980a4969307340e880dd169138163dc87709bf7061c0d78f19114d00b6008802c95ab4fb49c74acd8dbe062a432c86502612b1e19b8810957b09ec0974a1b8e660a0a016ca1b000600040e981cd03a204bc55e8e051b86006c0168dfb149e07e40514abd9436009c6e14a1b83a607340e88a1b157a38147328e5b15aa2b340fc8ac70052370a732c003039a07447394e5b8002074c0e68e6490cb199432f88649c0b396c7024e73856204ba3f7c7ef108d39961158089014637ea72dc01d1b8538d61fc83f11bc938be17782e703fd36961fc87a90776369434b4bfb8bf618945fd4e2d8b621382711c2370631387602081b512be03640b78601023138661cd839305ce08a40f44e1584b612fc38f4e1185ca15fc09f92af017d3836044835d03653806174825f03f2087a6fcc2e50f6537ce0108fc69bdf038c39f8df3050e0d9c0e085591bdd37ce39f80e306da04b40e08def8c5613ca6f6c5b109bd37a62c4858107d5379e2aa93709bbb193c32d84a49b7f18042ee4dbd844a089c0b24dbb89ba36ae95a83ba9b53122c24d820b03ae369e20183ea9b4b24144b5439f8086124c21d420b87560f941cf94710c06082a6d1d3710e221c4c36288629b3b1caca0f93509b0b0fa49b88583083135fe3638497087535de16682009aeb132ca364d7383fe0dac173805e9adf1a140f74d6d86ea18dc0e04d6b8bfe20726b4c36f108d359e0ed81fc9ac3132498e84649abf085417681fe9ab7163c2c5820a98f30dcc63c4d578ff62004397881e9aa70dbc4224d518e1a098e38a826326a1351631281d70b061604105439f873e18b4105858103ad350e00c86851c5a10f4a3885890c4e17ec26181d69a830fa49b88c458c4a311269ec0d125951b8638c86e09a7711141dc4d1b8c6251aa684c8050ea5341ea51881099ff16b426f4cfb8c16046266fc89301e93356303811899a307c417781ec998f0fe41dc4caf914a2472654c23b0401324690683f32401321e30181d6990b07b41a081ee88c7159c099445f88c6196c22f4c838c66211a640c8e1271d31fe1f983b898f318cca414c7785ea04ba63ac3f1077531be1a4816498db17449e94c478fe2218a622c583074530be228840303ad30ae1748c0c894718d425184a5098604b41f54c0d84ca0cec0b247d98b661f62604c50307752ff610a86b297ef224c49b4421839a07442104bf5802a073c0e880d525f92fa695a84de97b70c6c0b74bcb8e7e13ba5e2c01f004a3f225bfc4cf0e4d2d962c08b178c5a075a58ac70f0e2a492c0fe4ae98ba210f2536c73d0509289e14f828093571cf4141496180861b2421e49478f2a4ffa47dc5850f8923c632186490c961f341aa944691c703742af873709dd236e17b88fa912f0d3c169934c910f0b7c3a387b290c718bc1b7879b1089216e1a4881c90b3164c17c814690af215c026805114b5215e58a804f144d215613780ce9057160c2c8813290531bf439447d5a6a21ca43adc81d0d8a1d3e442881e8ddf4c9c9d4828f060a2042371c00f021d1b7e4fa813c8cef164c3e3466b8cfe07aa333c75b068a19e4362881c8cab17f430184f08b7f020403d82670199017e02f94348107017c041442f80be4eba1d3c05f28090e9602f85be861f017c18743a380be225a1cfc05f110d0e6602f8e148723017c9a9432380be251a190c05f26c10ae602f934283af017c335416580be0e9a0adc32107120c8a058c53d07c501ae022831880bf02c40ad805f0d92215c42a83a3073e0e641c8806b1e024c0c0b285970ff60bec18c8045087e521c76d867709263bd412186b924f24a5c15882011d61059602f815b0d92346c774806b02ca335476d84e125464a2435c8ef5258e125c5b2416580be075c3978efb02b61b2468d8ee907220e641cf83a3075a059433b8ef50d7219b495584e109be14d427a84fd2582396c00b948b1b59075e058815b00be1b2442b885507320e443fb87f90bae0c62058c15b00be1b241d6816525f501ae0ad805f0d920eb40b2931280bf056c035867500be52cc21792c480bf3bd40eb80b10e3201ac02f87330e5a2fa478341f78f0234ea02fcefb03ae017c4028f0683af3c1c35d92a50dbe01ac6a887390e5a3c1c0eb88051e261f2c3e686bb10b2215427085351889075e0eb853505723c1c5e586df0d7630320ebc06b1aa21ce415c872d1df63c1c5e58ef50dbe1aec42d885910ae21541d1839f07320e443d182b103ae3bbc38c8daf12ca19b446a92ab260609d43a484de83af354442c815b00d61ce415c88db008a3c1c5e58ef50732)) (q (ReplayFast.packedGroup 6 0x74c51689dd038619a41d08687278619ec3db8729133a2d9c12d8bff06520c9c58c93bd16590ade32b838f0fba22cc798422f839a073c581835303a628b44ca866910060cb415b8b6905ca15fc2cf87fb0b561a1c1178253049a096c58c8b2716ce1c04a13422f90061fec2bf82e5109e073c0e98a2d039a2c0c32b81c3071e2ffc477899d1256260446587b50ef621243728d2525d22d9c37f870116ba2c9c310808b0902009411745ab90060b942bf859f0ff6213c0e781d3145a195c0e1866907420e3c9a88b6704b612fc5ff8387133a0f0c9e785ab0f6a4ba43bd86e5109116ae40187fb039e0e84334935116ce1a245a789b5133a074c51684bf0afe0b9442781cd160606cc0e186d50d9a2d4c2d588110c9a1d143a381a912ca0ddc09e8893251916ae2bf86650cae073c334865f071e20342f88df916be1dec1df884908b61194207803f09223b322cfc84f039e074c51681cd160606cc32b81c30cd20e841c7859f108a042431185ab0d0e4d445b3825b0e324ca22d5c1cd039e2c0c311884f03a628b40e185ab16ce096c25f8bff11f2267440687b68b5707340e78b030c46213c0e98a2d038619a41d087290dca20d44de89c113864ccc5ff87b7049a203459389550e0612cc5ae459f909e073c0e98a2d036607340e186690ef6167c34387b5132226744db8bff04a6093412d8b19164e2d9ca1387010dca20c4084459f8ef606cc42781cf03a628b40e1866907424d447b28b6704b61a2c36b8bff161e2c644ce888703aa2cb215bc32d109e200c0e681cf16060d4c0e98a2d132a06cc332839d038619a41d082b70ff604242cf93510f8a1f1c7b28b670ef61d0c38c825b106226ec4e193a917fe204416e85f1165a1d9c5af459f8366073c0e98a2d1bee00cc0188b4f0d562c3a17fc0311bed0ade40186650cae0e741c782b7109221143e186c50e5e1ffa15bc1cd03a20bfa0d9c657039a0e3c0e887c90366211415b82ff8f261e4409a42b78366197c1cb87c9103a07340e782b705fe05440a787cf16110bfe3e48657071e21143bd884703a6073c4cc82ff0b3e198c0a68a25097e12cc5a186ff1675167e1be857f05ca197c1cb87c9103a1a3c42785ab0b3e074c0e181cf0cd20e8436e89550d0e266c9a887b3100e23e4404814d144a096c5a1480983a6073451b825b17650bfe32f83970f922074347837d0cae0e3c42388450ef6202417f4999839a073c5da814d16891a3e0e681cf0d1d20260e981cf0cc605341ae8a25164212fc3808b428cc7074c0e68a37097e12cc5d986ff17550df60e681cf03a22ac40a68aba85ff0de41be85ab0b3e070c2bf89551336198a15bc7c90cae0e3c0d988450ef6197c1cb881d03a607340e186690742074415b9351163e0bfc5d88a871a5e2b746968d2b109e0cdc172857f04b6202456c939f17fe069c181c37702fa04f217fc1d3039a070c17f8303132a052c5ea8bd7148226645e94b1f83a6070c0e781d116822dac5b48a2d156a2d9c17f83031333213c172857f04b62ffc404c99d0cc720143d942b78f92195c1c781b3108a1dec423865f072e20740e681cf0d0e198c18282ff0606202415b8b6902962f5215bc9950ef6074c0e181cf10a20b942bf87b5132226644ce8e9912f62ffc7a886dd1ec2052c310861d145a2d745b182b7049a1c2c3cd8b1e9ec31b940e981cd148238541268bd30e022e227a8c6e503a60734692814b148238542598bd30dfe2f22692c6e503a6073c5168e1509662d9c37f8b5c9013197c1cb87c9103a07340e78a9710122daa54bc14b0bf22f5a4cac1cd039e0744560814b15691b7642882e50afe26543da46638dca074c0e681c3039e07445d88a871a5e2d0456e8d2d109e17e4172857f0f6a26644cd897b1c2a34ac37f8d130c4212cc4aa41b38cbe0e5c3e4881d03a607340e181cf0cd20e840e88109109a1b747a88bb1150e34bc5a08add0c4617e40d98d2504a6096c12b824d152e34ac5f58663284e4d4435386a90e0634b46818d130afe00cc25e808b12a251fc434817d017534960e78b410cbe0e5c3e4881d1a5e17e419b81cd1762188c1b081d115ba074c543884d038619a41d08d2517fe270c4ce92ef0ef63d8469593510d0e3d8c69686a51a0612f42be88f89ec7197c1cb87c9103a34bc0e88add0afe20143db4f6183862ffc4c081d115ba074c5438665073a12fc70a88f90d0e15fc3e28d2c9a4b07345d8862306c2074456e81d3150e2134332839d03860b8416b82e505ba2fac66c8d2d192e3d7c69584bf1ec21f14796877b0f2a34749778d250ada38e27b0c6870d561c7c681897f0afa25527afc66907423d7635393508367197c1cb87c9103a07340e781090dba3d445a08d2f066e2ec4311836103a62a1c426866907421b943948d2b0dd6096c25f866303a22b740e98a87039a2ec40e183a1071e09041218085036633640fc8beb00620b847acc0bf10d223d20d9c2d7271606ca7aac567059e04d236ec1cd039e1f443e686dc9ea307340e787cb0d1f1a3c5db4f4f81b60a0a488c4530026244421e839f07320f4a7a6c53d2759246e36083050b66318c411891a9e9737a40eb4f4387d24dc41f785351b750c2e06f830b050931ce7918c729e7f227c0a94f3b85e2041c79bc58d028d3cd630081a09e6321149e188489e5f15bc30c864c80ef) (q (ReplayFast.packedGroup 6 0x1f740d5430382fe0df42bf82e503a6073c0a68a25097e096c42981a30c2e070c1cb865f0dba23e44aa868b13362c343d98743103e1a3c58d833103aa2ca2117c1cf029a275c0e681d1041326044038134834f074c0e7814d144a12fc42989d70c2e0df40e186e50e0e1c2c59d808b0356069c4cc8807167e15cc43341a78afe069a0d5c1cf13ae0e5c32f85eb0bce2d1c59e81a99292207a0d3c1d3039e289425f825b10a619940e1866912aa23dc4bf92dd0e3e1204343868907b2105c59b41a383a6073c0bf814d144a275c1be81cd06f60d840d3835d06b204245908b33105226045a18999097e009c708417f839a073c0d18bb102fe34ac0d4836106ba04244148c688353073c0d18b41039a2ec44fc8669074205fc695872926a2060410483370bf21b940e88add045e34b42bf82e50652074c54381b3038606a40848623106a27044e1895517fe12cc1268d130e0631a20d4c66907421ca40e98a87039a2ec40e188290dfe31a4689824d0c4212cc47c4183a5021eda0c0c3970cbe1d6a0bfc1d103462b741178d2d0afe0b9419481cf1682074c54381cd1762070c1cb865f04b612fc0d58209103a207c0d48181065e0ccc0bf8183192e30c49ed803103aa2faa0d4c9f903a22b740e98a87039a2ec40e78361034e0d741ac81091c2231a466c82b7006238045f54181835212fc12d88f9070e060409ed3cf027906a612d81a88357096c2bf82e5066e1d3c0d4c1ab03520e1c1e193cf06051d3e19b85f9097e096c2bf82e511f219340d38ad906ee05f407c422f8652068c4fc81d115ba073c5a081d3150e07345d881b30cca0e740e183970cbe20b411782e105ae0b745f58cd9192e3d7c4c08d2b021212fc311874f103e1f0c46d82090ef6340c2fc857d18951d3e0e88add039e2d040e68bb103861d0c3b387611a3a08242f985791a0d0ca60d189f9039a2ec40d981cf072e19a432f83a110a621344278dc11a56042410487dd0e9e4d42117c1a313ba20b411781d115ba073c5a081d3150e07345d881b30cca0e740e18387269a4e3c9e793a9118226c45f5803112ae347419487c70d0e083a4d8c1a313ba20b411781b3136127764fc81cd1762073c1b083590212260466c482d839e068c5a081cd17620e5c32f832f066e325c41682089363074456e81cf1682074c54381cd176219940e18387269a4f3c9d489951a06236c1948d1d0af203a409e4995a79e0f0c2be88ca86531d0c3af82090bf22042117c1d3150e095c12d8beb1ebe34aa0d1c1b303a607340e181cf132a08bc0a5832b13c229040d1863b0c92190c2bc85730afa15fc5e68bd117762f541948807021226c44ee8bff04ae096c5bb892b17a5277633281cd05c20b745bb8b910ece236a4d8c665073a07344e189b510661dec3e187430ebe2772403c6650cae0e741c786638f221f141bccf310f850ca60e689e1039e0d3c1aa8ba1130204220d1c1cd045e052c0e98a4113c20cac4ca81b30386073c0d18b770062095c170832902120de45e98853097e198c1a78ba113022f5434588070182220c46088d8900f0b8412b803102fa050444c88c311b1198e170825700620e1c2d583c3100d0de60e981cd1482070c33483a10e521bfc4148bc901522e242598aeb06a236dc7ac4329932a0b840e981cd0296290412b80310656070c33483a1109a0d542d58bff070e05f44e183c3018218f425f883517a61b9439441a3839a08bc0a581d3148227844ca81b30386073c1cb865f0cc60ca41bc82d705ca0b745d08bd517223d7c5e984bf130204240d1877b0f2a2f4430d88331382255454b882d8ec2207a0d1c1cd039e052c4f089810212074c52084bf065619941ce81c303461f149ff8a9717ae1fec34387431eea20444d889b312f625544168e149303199432b839d071e1e4c3e28f3127fd0ca6117814b039a27840d981cf06520d441a7835517122e8408481f9130228b43838ab10cae0e741c7884505a21cf43ff4ab190723c12516c3a1071e09024c0c3970cbe207440f87dd1ba120a633483a10e021ca2194c22f0296198c0e981cd148206cc0e181cf072e19a432f83a10652093412d8b8917a620a4394892b0dca1c0c3808bbb179204246ab84bd0c3e207441a8a971c710ca6117814b0cc6074c0e68a41065626540d9866503862ffc9c78387136a4fb41e188cb17760ca45c8898117aa236c3a18761152e27764088bd6930308bc0a581cd06522e444ca81d31482070c331832b271e4fb41c383c311962eec4958bd317fe26d41cb865f1302207c3b6899d17990ca60e1822f0296198c195938f27da2654073832902812676074802702812606117832b029606cc0e681cf152e2f5c40887470dae2e440ea8c48925719a41d086a926a1232e01984bd101b0504403c17d0181198e0e6885310a22f4c7af8bd4865308bc0e6814b132a074c0138a40845f26540e981cd0386073c1cb865f03a22c0c5168353045e2dac40f874306521d843af8b2d02262d7c19382dd01d615e46dc85ab161e3d7c5b3825b271e4c5414845ab8062095c56a81408653197c1cb81cf045e2dac40e881f06521f740e789dd1ba10ca60e783a10cd208bc5b5899516d20b942bf832926a22d9c32f8397103a207c39788010d8a167e77987191dd90ca60e78b6910a2197c1cb881d103e1d0c0e68b0306a6) (ReplayFast.packedGroup 6 0x6ae0e681cf0cd20e849a8868703a6287c0e88aad035624ac5838aed0062095c46c4209839a07440e78aad0afa15fc57c81ab160d069e0d181cd02fe05440a781cf13a219a41d0872926a20604584832d109e1b940e98a1f03a22ab40d981c30c7a12cc25e8afd15f2083438181ab02122bc45838355049a0b9499441a382fe06cc0e981cd0386073c1cb86690cbe0e841be81a313be2bdc51b82b7034e266417282090c7a12fc2598bb317561ca410687030faa1b940848b870d1e0d7c1268337265108260bf837d034e26642bf82e5056e07340e781a315ee17b40e98a370366070c33483a10412042430a89550c9a270456c939f05fe1ca4372883506f6232c1818ba7006224ac5ba42ff82fe0df40d389990afe070c0e681cf03462bdc2f682b70412042430a8332841305fc1be81a7133215fc17282b7039a073c0d18af70bda074c51b81c30cd20e84104864d05fe1ca419442ff856e05fc1be81a7133215fc0e681cf03462bdc2f681c3041219349cf8ad912aa266c17281d3146e277c33483a106622eac1ae935110521a1c0c08b870f6e1a3c126808d0e8a232c05e8bad05fe2e9a1aec1cd03460adc0bf837d034e26642bf81cf15ee17b40e182090667193417281d3065228da198c2b702fe0df40d389990afe07340e781a315ee17b40e182090c9a0b940e98a37041a0ca6404802706074e7c56c880c841305fc0d38999039a073c0d18af70bda277c1be81b30cae0e5c32f838f0c2216a42d28613175e2eac1068bb304120c0c3828329035220744228f650d1e1b5c3cb868b189219e40ec8b74835320e40d44329839a0f942488ba70d123d120d4c6650cae0e5c32f85690e7603743ff81a909e10c0e2bf81cd039e2bdc4ef8657072e197c1c78849108e1dec3cb82230d921ffc33c881f0ed61d0c3b48b8b1bf22eb407393a28447195c334849f0ab63d02104c1a3039a05fc3098bab041a20243088baf06fa069c4cc857f05ca074c51b81cf15ee277c32b83970cd2197c1c7868704122124423877b0f2e1ed44cd8995174e0f94a2886c91166207c3ff42098d0e068c40481cd176605fc1be81a7133215fc17281cf15ee17b40e98a3713be06cc37281811c2a1a3c4bf83370786060c3a287470daa1b5c5d68b8b17520824624420d8cd20e8437f8728834f0adc0e681a313be05fc0e78223041a069c3088615175e201c08442b7839a068c4ef81b3039e0e5c334865f0742214c426884f1b822ecc0848bb726a20adc40f420d839a068c0e78af713be05fc1be8665073a15e42b9857d175a2ebc5d38807021206ac40482ff041a1f143e38f2d0f2a1d7c5c58b990d1e0cc407382dd06b625ba106c1ab101207345d9822303a628dc1d0838f0d0e1aac5ba803105c2030444183c3118225fc106871f03e61b943758241170d0bfe0e681d3146e073c57b86690cbe01240268925175106ae33483a10355088e0e681d3146e19a41d084bf097a2ecc5d381ab8d4a4d420d3c17f039a073c0d18af70bda074c51b837d038619a41d08955129a19344d988c525d62b649cf81a717664d447af86a516ea2e9c12b82e11195069e0bf81cd039e068c57b85ed03a628dc1be81b30cca0e741cb86690cbe1c5c12d81a70e86207c3e3868f0d0e1b5436b8ba9189206ac5d6820917160b7411188cb009224945d34209839a074c51b82090092030401881d516e90826334865f08ca19fc0ea83bf0d6106ae0e681d3146e1d2c5c581d516ea00c4170820e834f07340e98a37039e2bdc1cb865f158e2edc40f875f0ec22eb45c582dd1339068e0bf837d03a607340e181cf072e197c0e8814d0c2e28940d38109109a06ac5a184bf0346207440f8d570e861b2410489990ebe1d8459e8b290226179c2bc80eb129a39ac99585af0a1108260e7817f029a06ac5a18617039a069c084884d0cbe0e5c0d1881f0e8620746ab86c906fa0b942bf866f05fe08242cf42ff8f4e074c0e78a25168612fc0e186690cbe1a1c35687b7133625542f485e71672497459e41a38412074c0e7817f029a28940d58b43097e096c0e681a7021221340d1861706fa06cc0e1868f0ff617ac7b587191eca0bfc4cc82e50afe23e44aa880f13361eda17fc1d3039e28946fb803300622cdc3558b0c8413074c0e7817f029a28940d58b43097e096c0e681a7021221340d1861706fa06cc332839d03860e5c32f86e5106a26fc4e0897b0e3e1a1c117881d0d1e17ac4aa857f133208243e3422f872e197c3628d5684131d0c4dd93a91382070c0e785eb10222554198857916521d9c59e41ab839a073c0d38109109a068c0e9817f029a28944eb861706fa06cc33483a10e524d443728687030220d434787fb137a27044e185eb266606ac4cc8f5f05fe2c320d5c1d3039e28940e182e50afe1edc4aa880f09662ffc59d824d0e062c820d3c1a303a6073c0bf814d144a275c30b81b30cca0e740e681c30cd20e840d38b430e524d4441486ff0df206045908b3b015206ac347824d011212cc727884f10724f0c72587c31c8e26643d587ad16dd069e0e7817f029a275c0e681d1034e08bc1048998845f074c0e7814d144a2c8425f88530c2e0df40e1857f045e23dc78c8e0c845f073c1cb865f0bd62d1c194881c834f068c0bf814d0cae073c1c781a71092211c3bd822f13320c0c2f58b470653)))) (q (q (ReplayFast.packedGroup 6 0x35124d8c6831855082e342820a912f0c9c44b499d880230ba4cccd43087503e642880f88ed713043b5468b849e1a2a31ec33b0c7926561748e1893031b1498946a585ee1a922d5c57f0b5525be2fc8ac692af1a0c780494b8d02005c2939344928f1cfca54493d804637ca495c6c51d1d23d62068ee891e3010c72d48db81a23b4a46cc00f1279232e06e94b8918f00fc77a48c58d922ba2210c0db0841230e33f8bfc91831cd4979485b8e66289a42ac37329051d7606d875c8ccf0da43334077868e01da417c0431cc920b61ba8f109053163c46d467785f219da407c3a91ab520362c289469013134c42a480781c62f2a3fac60910b51f562c894688f9f1cfc92f47b38d0a51c23d6c73f27f51eae1fc83ba8f370d243c5c60510391db634182ab03d51dae32d866109860f4c1e885e38d0214b22f0c5e30c9e17823b0c2cf04011d7639c82cb05051d6e39987748e9f15ec34487b48ddb097411f46a58b16252a347c24f0e3d1a2e376871e8ccf1fc431488468c7b1fd418d45ab85ca1ed22d4d491094d10a63e884288b4b4ee409f459f8afe0b949f744a98e7619e2107c25700620b8447a88c3041d10a61aa883286bf052c596435d92b625643a94333839a07440018130866300fc21e43298f5220ba181c6bf09510bfe39b855f09e50ade0e981cd17922a740448c7a845f1cdc2ad84f28447125c766420d8afe4e82104c8230f1504260e681cf02e6042474641c3806630b20d9c0871c5506ae2f587cf0b7506a617085aa834f19ec3dc86ac83472fe437941818b5a49b20bfc2e50afe4dca084c665073a074c0e681c3039e0e5c32f81d1036605fc0d18151029e2ab450f8181160a214c12d84bf034e06a437281ab021208bc1aa881d106a2c244dd89bf136e17ac19693a912f623dc408871f0afe1d0c34387c7160d06ae0d486e5034e073c0bf81a302a2074c0e6814f143e060458284bf10a627440e183970cbe08240d58e1512fe25542f585e716122bfc40e881f0fba25220d5c17f034605440a782090352069c0e781d3039a287c0c08b05097e214c0d98665073a070c1cb865f0d0e06ac3bd8839103a2c242f5832d0dae25344a78c4927524ccc40887430f8e2c1c345888715da075457941ab8d0e08240e781d3039a287c25f825b10a607445568665073a1f1458382e50d122be40d581cf03a6073450f81d1004e2ab20d5c1cf03a6073450f81d1155a070c334865f027e22649f68869129e03042f485e700922bec4928afe8353069c0e7817f034605440e981cd029e287c0c08b05097e096c42989d103a22ab40d98665073a0e5c334865f0352207c58485eb065a06ac08487fb06aa3dac36a86e90e322bec57e8f65041a15e42b9857d0afe2bfc5808af9160e0efc3e1869f0f1e116c2148678841b07340e881cf155a19940e188f711f226dc16b82e510662bd4583877b27fd06ae0e7817f034605440e6814f03562bcc32f8397103e2c242f581a703a6287c0c08b05097e096c42981d1155a195c0e18669071e212442382090e6a1ffc4a886c910d21b5436b8afb1892118402481d5018200c457641ab834607340bf8151029e073c32f8397103e2c2419685eb034e074c50f8181160a12fc12d885313a20744556865703860e3c16e81ab10921dec104894f11f24ccc1a7888715ea26045834209839e07344e881d1155a15cc2bf8b01100e2c1a0d5c17f034605440e681d1039e053c55682dd0cbe0e5c40f8b09065a17ac0d381d3143e060458284bf04b6214c0d981c302121fec1aa8f6b1ee20e1c47c86cd0daa1ba43a589290ae64c4454185b48353069c0e7817f034605440e981cd029e287c0c08b05097e096c42989d103a22ab40d981c30e8606a458485eb065a20444d989550af215cc2bf8aff16022c1c3b3880715e6042416e88f083531d0c0d381cf02fe068c0a881d3039a053c50f8181160a12fc42981d1155a070c0d487610eda2c1c57f82e50afe179c4a793330f6e1a1c2cf41a98cbe0e5c40e81a7039e05fc0d1815103a607340a78a1f03022c1412d885303a22ab40d981c30cd20e841c78af3064e0b740d481091aae0d54364838717fe0f0c4e188350dd62bc4121808506ee0124230822915f6013c62441a9839e0734579865f072e207439781d3143e12fc4e881d1155a195c0e1838f10921f743bd867912921d7457f8113160e179c07586dd0e3239e20d3c17f034605440e781cd029e27440e88aad0cae0e5c32f838f0c2218542d485a50c262c040848afd034e2124423879b0f2e088c57a86c90cf21ffc40f87690ed62bfc5798113050203ac1398e5c834f073c0bf81a3029e05440e689d1072e197c0d3832d064e2c24579881f0ed6199a0d3c1a302fe05440a781cd039e1854084861315fa1c2c57883510e0a1b940e88aad13a218445808807160e0b940e98a1f03022c1425f825b0366070c974868915f20f940d488631e7a08040128ec4830305fc0d1814f02a207340e7866907421ca40c086150c26042437f8afc830305fc0d18151029e08240d381cd039e274433483a10e524d440c08b09065a17ac427868703a6287c0e88aad036619941ce81c312aa19344a789b3118a4e7c48788110e8606ac57c803307fe0ec41068b070f8637dc41c87fa841b1d0c0e681d1039e2ab4332865f05ca1d140a088c715fd) (q (ReplayFast.packedGroup 6 0x36e41f883b108aa0f6433780070a5e37dc1dd890516ee19b4366c597087a3c6c23286590c12103c6a686d30d9a30ec6a4826926a137de27d84f9205136e622a80070d06419c6fb84f901a2409c57880230d7236e2769c6852381379e06c90d89b73419424b901a9b1b0fc46dc4d6d88922c2a63ac4f918e935a627c90fa890b036486d44558d0a121422a8d5b81ba46fa242c0dd090a115400f80db1fd92fe606d91b0890b03740118bf90cfe11548f2909f07e2036489884851803034487a4485a3ca19bc281828b07760924481926323da25a476d931b23ce47ac242849704c52fe6341845523d12d8e00f8fc0953b087c0f445d78bae10fa484c0dd23c9197635d93aa88ab1a14341867f01b6036406880b10cde001c22a82d70cda256c96c92ab12da2fe432e91012406481489d92010e3213f46298ded0b2e481c21f89091ad1197616b895b12b219b495586710cde43bc8e284fd0516314c7a6927d26224a1c3a987510b2e0bec29a82b1100620143d387ff0f4248b222ac68501b602c48d580d109ae1a14341852f0cfe036405890ef238a13f4145912b1cba115495682770b2e234c8e48b6325563d348e344558ce219bc00382fb2382472422a859709be1974496880312b21fe498d8839238d115617d86710cde10fc21e8455153a1ffc24b8cbd1ada36341a58151029e2bfa5b4c96905f6165c60087529213119ca3047d3803e3f5229dc0d121dd14de8e38b6922f10b5e35c91c28357211458a40b19bce13ec20d8d5708ce356c76983f107762ddc47f890712062414011801f1212224c46a89690cda0f8c05885350a6e14ec06c80db0fa6383414580f501e609dc13a942f05ae04fc0a781ab128a22523e9c497212e0a2c07a827704ea1f4c0a782b1210223048414ed39ab6379c6ab84fb0cfe001c0118e6b95e239ac747c6b923dd39ae33f84972141356e6f38d5708ce13ec3418d5b07e20eec5bb88ff24c6008c01289090162036473285b11cd63b6c8fa4e6b892e424486a8b6921ad356e6f38d5709f61a0c33f866f000e008c86784971ab648fa6f3ce6b1bee1a0c6f34e6b81a2008c73583f11d1e13e400f83bb24c63e1424b8edb21f13a3e233868320e2125c88d86ef13f208ac10181fd004a43aa735c0230d0619fc33780071cd641bc27c8497222a1ae433692a7120a165c21e844118fe3ea273cc0d121ed39ae06891169ccb1a0c89b4e5d8b621aec9534e5b81a203648724e4f8cde3542725c0d101b24382715c0d101b2438a70cc0d9228938461f88fee9c1b1ae48d94df987e60fc47ee4df789f22a1a6f3c01f01a23eaa6e0c2cf03fd09261828248920316bc35e84431202491a604c3f3181136e627d83ba9b6f140c5984da98d724742131c66f1072098c4954d698ce219bc21e87f708824d3a6adc6b91459355e27d8a87800e19bc5434d458b5e314a6a1c4fd262134b62c0852a9a4b01e403e860b033d340e313947899b324149558c97a8120eea63dc18d022131de01f8ae903ae120c21d4c69891e2ba2179c2f30f8d312e47e87aa97d30d0c1a08be918953176339800c98970e541a1834118b90d7640286bb06b930be2d78b06985b1af484e4a27838a289a615c8050fad2dc63388b7088ab00fc338866f087a1ffc22a940097fb233c6984beb86e61e7a5f4c081099a01e25c5c36302c92ba62278ae89563123c6f34a4194822ac2594c36317952bce3388be886bf2ca41af8af3029e2e421afc15106bd2ca65948c97029a2e2a5f4c5491bd213ba5eec6b908864efa58bc43f1e362c5a5e9c2c118ee07fa5e8d30106322f2e1b282009793193c32885329787196c3308532977703745d3c4ef174e13ca5d7c6b90cd92ea60e881cf021d2e9e2fd85329733152420483ea97130dcc4234b878bfe206a5bbcbe907752dd61f983f11f290cc6220833096e320e43cf4b6f8b5e108a599c5af1666137a5b5c6bd11fa491a578c66d120a2bc25b4c671059e20e446081ff0f3e154c35082f70f8d2d9e1638f4e95e319bc5788c5296c720e454e4b5d8d3e1e82593c025164d2d4e0718282969f1ae48514b458a920faa59fcd690f412cf635c8530961b2c341f54b3b881215441f54b398a5216340874af18b2e2bc259bc5fb0c0610f2599d41312592cb62489370964f00747c84b2189224dfa198c5970661121601f8485089e10ea58fc54d09dd2c6e00f8f888a6319b44828b0d0a6123166a0843e8cab17444628655087d2c662fd81d6961f00747cb4b0d8a6a4c4218ac6bd062914c6a2783ba8a5f14c432c852e96132f747014b07a76a108a582c6bd1607110c5984b018b2e4a0a57dc6bb0d7a432a480d41b12012be62d686c3254d2bde29a82b10f4e1e8257ac49129292bc695f843c953b00fc338866f153a10f2575c3050b624a6a574c45503ad2b762ee810895ab0c142d892ac958f124455dc3e926e210ec622843e956341b428190cc953b11547774a978b0e0f9a543c43b087e11042cb92b8948313e427d9070945b4a9c5988597088210f2106c1c90419289e4268bc292bb1a146d446ef8d722572196c32d0ddd167e0e4859e841f072c107417f839205fa0d4c1cb035128960e28c4a93f31ae45b849e1875a51d24efc6bd26dd10be01e842e913b072444e49798c2a25e236ec1c90db9244601f891093bb12bc79749d18752) (ReplayFast.packedGroup 6 0xf1e1e380dd130e02c419586d115e3006c7eb49f5919a256498d46d189f61b446ab832b0162001c7e48af08da31a0c19580b123a50f1e1e386bd08861b4406e8987865602c48e646d189f616bc93243c781620cac8e543b58d7a499a195c0db06560ed40018007078e43b21dac0db076a0cac3688f4d15ee19bc00380d91d222b1c7b88e188da30cac1da86d115ed1c9ea4a908301421d821dac72709f6036c1958f431ee20ed463b84912162006c7f843b581b60ed419591ae8e4f036c06e832b23611b4635e8b0c865703640038003078e1c9c86d89f509f62c2436889f51ee6261c27d8b0505161d443d38f7511aa4b8c1588f430e4e0364779832b1e0d1b464fa8f73130e13ec582828b0ea250bc7ba88d525c61e0458686d11d053c1e33f917086570a2c1958f0722d212448ba4ef38ce2159c3d04eef86e61c2c6414b098d7a2c22582c9f516d627d43938f710cde001c06c86831d4a45cc563916693eb1c9c1d8867f1e5e3bbc281832b07ee3e5c5828f2c87ef036406e916c86570a2c28186b91db649f4445926312b203d407983f7077a1eac3a88753065617e41728449027e27d40c44b3d8d7a110c78a43b58d7a13ec1da472789fe1c9a56ad09f1097006c7ed472787622b54393884b0d063e5c5b48f5109f22cf25b4c0d121f1212e600872795aa0ec40728ef309ae355c7ba8f7316d2120c248889311aa261c341867f0e4e41c427d828b285e09dc07a814f1dc224b493183bd0db61b5442550719ee247d2779cad51de60ec47cb867f0d062dc48378f5912121ae4838828b08ce4a1c92186eea0df03748bf4ef395aa31dc01080dd213d2dc606e91e695ab2b540018007078e43ca56ac67f23b63bcc7b989871eea235427d8f7120de0a2c9718f0715aa1d4415887a723c647745b891e0a0df3bcc8668683234248f4837900d00364322866c4fb1e8600847a2cb0d1e8a12746165083859e159c8419490a173001c75c8ac7234d420e0ff87d502693dd627d8f74a10308b437750718cfe19bc003937107d210ec2c184c90831402680491e6a0df19fc337927f0476503a836c50321e9419635e8f44a053126c24581d6a04f158480dc49b26e113fe35e93e887ef0fdc27f83ba893312649b850098d8219b27f7c5b1254d3f2684d84971b5124561a487f8876b110c2d78b6f122a246493192a3280e0ed27e3c6bd21e531de337800711892c262218b0898d331a42e685c318ed3ea687880d322592c269e4853516113c565b78f15122a0fbc9e84c69887e31a421e4f978cfe19bc7bb4f95a14a00848c24f8985620a2494348c5905e23127bbc00709222b1c3348d849eeb24dc4838c969ee713ec66c4f718d722c3627d8f3107de2c327b7c00707da08ec654849d294d3dae98482449ed3080c4fc4f67888239da7b2d38708f53d8e18291d69ebf1e841b78c82881310247a7c54f07d52da63378007166e37a429548c5873e124c462472b8d7a1caa4d3c4fd09bd1cae22189a6816302c406d872a8493037490c40b181b609245b480b0849309246dc4f4d81b244fa79ec2ed0f8d3a3e06d80d922751cae124872a95ef0374747472b81ba46c2392c0d9228502c612480b1235d092634287250492356a392c68515ed098e49582630e4a1caa57bcf3d15ee2da635e8f1095ef1af412486711e9e19b494492ab12d23d7c27e828b18a62da47a693110ea24a1c2d68af724593d7e3418f5e96d30a2c27e86710cde4a246298b6924f911fe47b92dd08fd300606e8c009ec30364897448581a212126f3c0d11bcd3d3e06c8f4e9ebf03648a74f5981ba47a27a8c0d121f53d3e06890dc9e8b1ae48ee4f41804642e279ec249016246f263ad26318e93bbe06c80dd1ddd3cc627d949e9e5f037406c916a9e5b037406c916081df071c0e480ee9e2316bc3368c0b25560f844cf4c7f81a231fa782d3330b55375e06890f298ff036486f42498cfe092422186bd18fe2daca42890898ff31fc12484430d7a037493685af1801269e2d78dd709f2269a124cf0518fe02c4338866f0cfe476c1f880d121e6140c14583bb0492241c481926323c623544b48edb04ee1d4c98d91dd05f6200c8f088390ff13c16058868323bd3bce06e91d89ccb0fcc8044c7f81b23bcc35e84431cca19b44828c7f1e023c44a068f049e23035c7da4f058cfe19b44828b0b21c1399606c8e649e0313e45824ef3816244ba22ac0d9003e3eba058c0dd01622fe405884550d0a46fa22ac4551e0202c477983f101a2036487a850305160eec4838893251a44c2779c0b11de53c060588ef58d0647a2779c67f23c93bbe341916e9ddb03648934ee981b245ba747c0d901b6450222ac455208202c606d80b0912320e4400453791224a32058c68509ae14dc05891aa9ad303446b44e6b8d0a453a6fbc60b033936e606d80d9225135a606d90ec96ef222c4664a8788922cc229bc67f0a6d217e11d8b148d9b16c418286bb10be30aa29bc6cd1da60344341868521de00948e2828b09fa2a1c06c912b251a3974447889123924a244c382d7263614da543c45520751b360688b7707621a0c2978a8718760fc41d8845507b219bc00384491616240c48292a30cda1b3426f4c3b89f635a2543c683000e30ec5438023187647c473590f69a93125c7474c3b89f613e488b4929925226ca5bbc0d10d06))) (q (ReplayFast.packedGroup 6 0x3cb600f8fdc9e23261c10a8219072e07bc6e882ae9d57375c0128b629baf233c00387d70d9241c408f859f15e23f226ddc11f222d233e89287d7119e1b246eb86b71e2135a63608eaa919f1f5c0058dd1119d31d61f8853d1b75233e8928d69119e14f47a88c751cf1233e467832b0006379c796898698eb13e426e8c75125935a63eb832b00164c4c72548cf804a44922ebc6c90bad1e26893917c8edf1ddc3b782890f4e09d446787888faf1f5c6b4811f227e007c06c8fbea27f03648af4f61838e45126b4d13f1ec21adc6b484fb19c545160e480f0a287000c06c8e8d2266261c88f513f8fae44a608f86d09ec344a46b484fb0fae2be47b051299ad21aec2cf5127a3b63b7c4c350cb83de07c41098dbca12f1aec5434d699ad21f5c7f7c01f1e8935a608f8fa90faf1f5c6b48ee1803e3f9272ed0d30d82432a6b4c7d7023e475a49ac6c714211f5e3eb8e5d01b6001c6b486b70d861afc49a4d698fae16c47708d68926b35a48d791b320e2125c01190968faf1aec7f7912706560c142d889350fae392a893cfef0b6224cc7a84fef89f63fba72ece5d224b047c88dc0d121e11f5e39687d7254d30ae35d8c2a8faf13d494483c791a2269413b83c70fad445e27d8b332395397627d8e5ca22b0c140aa50ed8d8e1ca2671c95b2622498c6714eab8a7a11bc75550eb8b6248da409c8130ff5439e13580cc9eb716bc49b891d1eb543960109096a1c3438484b4f8d803a3e32770d2a51dc1438e2688418a1c3006c7e950d98042427a86bc4f52519435600d909ea19f03648b450cd81b244e21bac375109122fe36188be98cf1afc6334f0d80163c32104c6bf041143269908154a0e313ec838843a873f13ec249839f20e310fc220859720e142e62479370a107006c853507d8d92374283dc0d9226541c695b8ee09fe3006c7e04f9781b244927c4c5db02113dde10a81ec9d23462435f918297ef1cb47484b7797ee1372079cb7701e53dd68ec86c323d93dc68f186bf23b93da69558dec942b49cc50a4c9789f2325a7afc93f0a8d22fe2d688bf29352b7600d8fd0863b0e3c32f8397063a2b72393c0d101b21c9a783c28b1979167e27d859e9d231ee474887710c0a14aa774c49326e13a268f1872f23bd392e06890fc958b3d7c3ce4a2d98d21aa41f4459f800e28b21e4c6b90791121606c80d121cd0826944898f0411047e5628e89023e392c242859f1e0e12447744f4d8c063c5630385be9dd33dc48c14e4b823e3a2456284850b3e379e06890e896d3006c8424b3d8d9210fa2cfc59f1e0e12442498f7121462aee00d8fde8b3f0cac26b859f0006261ca0e8215071e0e8441781ff048612449ce459f9cf205241d886870b3e2aec2338b690dde08ac10081fd040627e41f7812b07d52aee00383e91b0a196c329866909922aec21c86c90bb912162428f070922124c7b88ee9003603647dc4ad78cb6194c26485dd08712b16744811f1e2a379c59e800306561af400383b116d63d1456b82151c9623f45624f4581b203447cd4f4381b2447a6f3c11f1d123c5459e8b6b1bcd2cf608f8e89167a3c568be80db0762001c001832b15ae084410a8d9d1e2a47747ec8c6900364272797c0d922c53c561d8800700060cac56b82151fb2476c8d78af78d720cac00183f91ed22bda1e4c71907913c36362935a9ddb1cb47484e89823e3a247768f0d1e2a001c5b48ac71e5b034472c4f159e0e124401090a29e1b001c249882f158e2da4783c4fb1e853bb67768f71004203448354eed8d72001c24983e926e20fbc29a928912b64a8c93184e10b2e52c421c4ee981b241fa773c6c926253a463dc87749d13047c744848516d613ec7b88f4301b2459424e802120f53a2608f8b3d1bae008427d8f4316663d1270cc0db235d368e39e92f09a1316cc211411f9b46037408f832b000634244844da381ba35ce00e8fda9a1345fc77289868f371dd43cd877098031dd43b888130a552dfe36492fa9613085456b4987a83a08540f78d7303d90fde1458d0884fb38bc02f411f823e3002102c3691091047e06e811f1612081435c83f7000e2dfa102cb090d0e0ec42cf8da3023e03741fb832b040a000c0f781ed03fe07f457b8e2f04fa0dac4c34da3961203740038da30dca2b1c36390b9105e008471f4da39612047c06e8eed1c3200846d14e1992b6254c931832b0006001c24983e907de0ee41dd844109ea140c1cf84390cea1b241fb8ee90e3227e434882030f4e32146b5876e961303746ab8b089b47036483e4c69893a08ec6d18ca89613047c5844ad783de07b464281ff03fa38bc12e822906d63a746de49879e1a017a08fc98701ba047c0038ad716ff3b945634ad78d72479a08fc9870d0e0ec408f859f8d8e3dda08fc0dd023e2fe217ec6c918d1047e06e832b0006047c8f38af7040b080c4fc83f91fb5047e06e895b12a6261c3438ee722fe479c0108719213e124ca4a83e926e247ac1f78b7f023e04ac94b82b313f21a4417e830115ae081c102859e930f03744c38d578d7a47624c3c0dd130d1c9e84187610e4e525431a946a930f256c931898723b12b1e3638ac696134fa47964b058d8a477257bc1ef1f1207fa1e3c803078d12a636484a8930f110c1dc8e8913bd0f1e1448776865702c41e380d1065643c21e3c0b106560f1c368c0d92259) (q (ReplayFast.packedGroup 6 0x3b7c72142b78756368a0f1c397074208a40088e871d0a001c15b8bdb159e1cf45fa86650cd2197c33786850cfe078c537853318e64d441418a6d0e1e311c2788ed11dca3a343958ef8856f2f6c5678e870e7a0e5c1d0822900620eac75b8f490d8a0adc01d80211c753a1e5ed8e86959f195c1cb865f071e2b3a5edc39707422f6c06f9271045200447158e329dbf008475d4bdb9d5e00845ed4ebd8cae0e5c32f838f063617640844bdb97b600c475e8e331d8b074c0e6849d01493af60e981cd07420e3c1208e430082028a758c657072e197c1c78f8897b7001c2344b55839a073c1cb838f01c22d545ed4e87871e195c1cb865f063204245a485da94df0eac33286570cd219e415b86850cfe00ec252948c80630e5c1d08a6f00622f9e01d8228959f0c7c2ef8108806300c47194a6f80620e841c786e50482074c0e680a31c650ade1cb83a10cf208a43428e9c8063195c33486e5010a12941d0838f04822d241168469006229bc56782b717ce0c5c0108eb71d7216b47624be780423adc75c85af1d0d2b3e32b865f0bb60c5c2ec4a6f8cae197c0848a6d0bb100c60ea8030845b195c1cb865f071e036c06c8f888063195c33486e5010a12941d0838f04820e741cb8edf1bb63ac423a822d03a607445678a6f00622f9a538c1d3039e001c75e42b783a6073453882b6a51f001433c528189c604227c4c3191f1149ee3328657039a07441d5800b075e04bc09882cf0ad101d603a93c0a4eb00541568ba8a4e3006c0108dd49e67125c1204e35823e00326f5ce351bd60fcc799449f8cae074c0e686690146029411d849ea4df165c17d8108885f199432b81cd072e19a41c78109085e0c623f9c319021105b63f986650cae07340e78397071e07441e58421063205b45aa8e73285149b6290926116ca075a290c5210a4a075a934d3dd0f69499e39c8282a4bf099410f525d8e66506292dc405043d4966301852ca4af084c0ff4c6f803235bc0f8821118dd492e40787c4a49348f4100837102c91d6e14f86830eb549162229264a487163409a5241803235bc60681f0a47f1f1447d858b09dd48f60ff825f040148e62c3858d09dd48be2c282f2a45b09ac067522983aa07643bb521f8b0218140eb5219807a00fc2ef515f86da04ca8abc7a110891f863f08844851f0b4c139828ea2ab0c3453650eba2ae4554875922ea2af457c91c85b322ad457e2d785ad22bd481e1d693ba8bd310742f4894d128a16ea901c3db09013d1e374871f1e8e20d28b5c2610e253d5e20e85ba9e4f13642dc4f1d8d0a07b2737c4cd1cde0e540654e7b81ba13b2737c06d22d539867308f1d1cde140c7ab4e619cf6398427e8f269cf713e427d8e7a823b047400649b18e660a7c4d8520184ca51ba79fcf3f126147ce2228054958707240e28ac3157147c60968172a2cf14548b34b8b85ce2e2a079c4fd051603cc97142bf846249ba14ac2bf052a0a0a8d3c2391aed468608781150c0e06828a9c733050945262fd862903ad3d2e7a591490b5e16c49135149a45216cc90f4f4ba2a6452c2d69148894f3d2c2534d6f803235ba8bac4c50e0651b28b9c5fd084e177a8b8c29f0d0607aa8b7c0e30abe0b2c09b406780ce00325a9c73f16a545b639c8286a2d7182c0d05169858e07ea4d8c9b10509459e39884f0a2cb15440a3812ea2c31cc428c84eea2bb111481b51458bf6160431281d6a2870fa42b450cfa19e4d1289fc445084544a62219178a24f3c6c9bc843ea24b0c6c1b38170a22f048c0884b6f933e4bdc5b750cf87ae311427850cb8c4e075a643d34507a61604643506d96c645ea7f7c45307a53f2627c906c9f2f0ab498c4f2f8022432a56bc4c315ad28964268a2480cb000c03244a9875a12a2773c3ad1dcd2dfe1d68b7e9cd71a0c73546558d9219524e8c9d11c3d233e33f88ce8b3f19ec2cf468b89621a2a2ebc0450bad3c4635e93f69d5707440e781111ca52a5e2c88a969cb706340b74e2b8756494270cc03f158d38166348ea304db09b46ce4dd784ca0d241144c7f803a400a63ac0151f452f7626794269667133c2c18410930f19fc4c34b09875a1b2444248cf800a261a462c49109be13742cb853525be3b323ebc3ad1ae11e2602188c48b3f1cb470244858f122dac3c484fb090a2f744678b330b3e3cbc63a90ce890b12141d8832b0b3e2ccc4678b6b0006001c0128b091f2d12165ee88cf1666167c3eb800b18fe121429e8ce31c564f0c72d86bd295d338e360846f0cda4c44486938d07662a0a5eec32b00161f5c4c093130b3e2ccc4678bdd09f61adc6714bdd98fe2f747154dbb81b636ea392c0db0e4936ee364800b00063c42599c78909f61f5c364832b0016233c599931303e6167c19590cd18ea450a6a4c01b1f652f1606c915c96672ccc2cf8f4296670094467c59f22511e262cf811f1fde3ea22cfc59f0f12233c27d8b331c31167e005832b0fae2dfc2cf4b0581b6482257bc0db23591e2646780e509f635245e28b3303e61f5c19580031b761e245828af71fb136ee13887d7023e0cac005800326263c448f091cb18ea476a5e2cd49119e13ec6dd8b33178936ee6a48dbb119d3526138859f919e039427d87d70656002c00180070d92375c8388eab26263c447e48c750046167c6a490a09f9347cc1f88f3100461ae4853849723ed) (ReplayFast.packedGroup 6 0x3740c286690cbe36d418e816d0002010c234431d839a09c401381d101ba04c41c783af072e0f1427180b50fe5061601380dd04e207340e8816d0262372400083970cd2197c1c7804100761f5c18c9281030906ce01380dd04e20e740e6838f03a20ccc097855f05a105b601380dd075e2cd2043c49f1b91009e013808704e205b46ea8e730c7a0c72043c16d004e09c404380d901620c747738eb0810f1bb40b681b3004e07340e88087025e0b3c1be882f002e28a2417c39d072e0e841c7930686fb009c376808702da07340e8812f059e0094755837d1ca51bb601381b302da20bc73986ec905f009c0d9816d04e20c7431e86ed804a3afa31ec1cd03a20b3c31e812e82db06cc01383d90cca195c0e6865f03a215a41998135056205b406c80d1016214b441784671dca121449b8f6d1e5214f49a283ef07c6242c46892a304f249bc37649379dca197c332852d0cae24dc13c92e305f6398c084932507ad24de1388397071e234c9558a230dd920be138802707b22954417816d01b20c7405880d11b76009c1ec81e302d920be01383d903a6073433286570ad205b400380a50cbe06cc068852d01620ccc3348937105e12140118e3e926f105c9a246ed89c2137c29e8f6d09fa3a020d9c02707b21bb406c816d0dda03641388a210d061bb473980271baa07340e880d9025e04c429a82b11ce619a432f8a5d0002002401e8045130200c4230893707ae13d40d9828903e124de0128eb31d76338c75b46ed926e09c4376493784e20c7401383d9126e05b4138831d126e07340e8812f059e009c0128eae926f25cc49b4a558cca195c1ce81cd071e07442b482d1026925ce58481e2926f1994068802701621cbc1ec8657073a07340e8863d0ad21f1409a8c0105620a2413a88d3120a20bc2428f53161635b42208a711c3520be00f8de08c7b02c431e4091840e27e2013cee50122036401382710dda1214768416d8cca195c0e681d12851024676b80271dca07340e8812f02620ac429a816d14aa3b440138ee5105e07340e8812f026214d415880910756396427d84dd125a24dc93188d504f20bec0848a6f086a25ca537c0010cae197c2ed8cf709f6380c74184491c2d024615883ab04e2003452e831d14de41f40484a6f84e20e5c1c7831894bb07340e78a5c94ab09c40e681cf0dda395452a8a5d82de351c0b84a558dda1a04334865f00020114234c46107ad05b60e881cd026214d409782b104e211a40b6882f004e3b943328657073a073c1cb86690cbe13d429581b309ba1a04144893711aa09e417d81090dda39540b78e1d14420114397886f0fca1b143b884a50ffa1f12376c6ed063920be0689275004f3b940e781d1004e0344514801702220df65d484f5051206ce0e681d1025e04c415885352531009e7728271004e399c0d98dcd0036389c4178eb0836739f41388397073a0abc0e681d101b211a4097813102da0ac429a8e8104e207340e781b309c2165c0b88a551bb506ce0e681cf125e24dc4c588d51a6209e473a82fb042a19fc0b7800103dd009e77281cd072e074401380d903660a2c79c8dfd075638840978131056214d46f88a5d09ba24dc46a827905f638741be4a5d83a6073c0e884fb01d603b47948a17003202bc05a8e46836703647728271039a073c0e881b31e7204bc09882b10a6a09d446992ab09c2165c0b88a551be20df600d8e4683670364043c1cd03a204bc5b68130804f09c41cb839d055e197c332852d1dca074c0e680271d2a3a9414584fd14ee2e3c758882f0365009e32f86650a5a3b9413881cd072e0e3c0e8802705163ce404380e701da2afc0a5831915b5021e145865f0cca14b41388397071e0df40438a238b2e1fca043c1cf039a2bfc0e98a2b0cae197c5af85db105e021c723437d872e0e74157865f0cca14b432b81d3039a073c1d081d109f603ac7948a17155a387c78f8d6f24b60df455a85db084e20bc559808b1c8d0df60e881cf039a2ab41cb815117a20df2013c271072e0e74157865f0cca14b40e981cf03a2297427d84fd1e5237c45378aaf004e288a537c65703a607340e7865f03a203a40be8ab91c4205345ec85db15a129760e681cf16562e3c0a6814b2559295641780411d6128a6332865f0a52073c0e880150221288618e81cd039e0e5c1c78ebd063601140b746ed90de1b24758431d8cae0c7231ecee703c5024600180010cae07340e7865f021205bc2ed405183a6073431e86ed14420144518809114a928860e981cd039e28840488a1e8ddb07340e7804f01160134577463d8c7a0134376463d83a6073c52e8051145105b60e681d11ea900c66ed839707422f9c0b680311bb62d2424f416d9bb618f4758804102d918f62108030845b2bf46f58f1682db00c493d8a6f039a073c1c7822d1d6200340b7817103ca18f40b64ddb9c66006c6ed4dc98046007c6e44dd5804a3ae25edc6650cae07340e881310eba15a2018c03117b63ad4623c01f1ba92f6e0188025164b00746f24afd9bd63c841fa8de094df2b3c5aa8ebc94db03640b846ed839a073c592808915f9078e06e822c8063074c0e6839707420e3c114803100763b1475440319d0e0e5c1d0822917b62b3c01881e31d3a1a1453641e397b62b3c743803103c6076453641e3871e1bb47438bdb159e00c40f18a6d856e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d40b743838c2612b42f441c3819a070c04b809916f1070e5c08095180d04e62b58661039214d409c80e701d230746088c19183e18440a7858b10a6193461088b1273e0b940c4804914c204fa09cc56b0cc214fc1c1813918b62ba442980cd019e01244c2861d0c322e0c04b8c4e827315ac33081c90c2204e44be864d009222c4067868d0386296209cc6610272214c6198c611882053c2c580370066044c62a8be514ca394426c922d007a39c40708176870715ac0e48a630c222b6c3268853070630cc0a788a895b722c49cf868d02820b746084a638ad619440e48c31183a30fc62d82dd10a622a40a08149029622649cf8c4910d227740e08c4f010a025c531889d84b602fa29fc56b039221441728adb02824f3c9f6899b129e184461f8c5b0d121d3c29f889c95b721443d385350ad619845308049130a25f430e861917062ba46278097019929860678a6115b62ba42f6861115de03e40738c130066295a577cc430066299a574cc3f0066298a56dcadb188212fc52d4adb806612ec5324a61987a00cc5304ad1872a0e6c1574acf81ae005c28d897290f30ebc39b82cf0abe238c099813709e6041443c4ac78c4e4dc255ed3711e46189c0eb4ab980124bc255ac6270bf6143432b81d705724e42559c131026e16340b64aaf836a04c2547d16f0abe07440b5894694ef05c419e831a94e34dfc465855d01062cec3138a551e4617040eb460d8c5618c44a341a38e32068c96c419f8c1a0d2c0cf48918e6a1b144484a6f898229b620583d294bb18b41e984c112b929562778d0309e528ee398851912e528a61c982ef2341288e2c0856894431aec35e91e293a30094010909a93631b243c4497392e613ba495c4c3099e24aa4cec5c303ad2666143828316520ce40b24987840e36920f1c671119615740f14027804e26c24b9c027219d09f6013827c92bb009c6434521804e148249bc02718dd2446013921e9217009c93648cf804e449a432c027162d215e0139148905f009c8a247f3804e2e2a376c0272481129e01384a68d6b009c9244669804e233a332c0271e5d197e01389868caf009c81442fd804e0bf232ac0270ca9127e0138ae888d3009c70c442f804e2b1a210c0271e490f160138d40874f009c48843a5804e25721d1c0271b790e860138c44873b009c4e8420b804e082a1ccc02718190e5e013899c871f009c4cc405f804e017a041c02701050cce01383a68647009c1d2430f804e0c3a18ec02707450ae60138398845b009c9bc4223804e0c8a0f4c0270571075e01381d682cb009c0b241e589f22c1a0f1c02726e2189c79184ef15e62c620e9c2cf03fe1e8435082f70ec6162c3e341d1859645b20e7c043044501be0378f2a839b009c2fd852b0ab63c8c8659370836706d46268185826205b6175814682131a145dc40878e7e1474150877680d7010c6bf405181be4dea025c7350f4100c635e8d0e805b11043d9402780d600c40f180510212009c33281d3039a073c1cb86690cbe0e3c043802d08420c64785842f1bbe3c2470781710082117422280011c6e18f405784191e1e0fe4547402d839a073c03581e300a200b40b8804a805b01ac01881e300a204241ce81cd07420744000802d025e09ec0f881e90cfe087a025c08700d600c40f180510212199432b839d072e197c1d0838f06322b3c5fa873d030a1d74025821f03d245c40f580010a6619bc278881f17b61fdc4248ec502d9012e1cb805102120e3c18c806b159e021c018865703a60734334865f074219fc0f88001000a00446d1845d0482028c2528e0b009638ca0c2c39700a204241c7831900d6078c0e681d11579021e035803100321a140f881e300a2042401381cd03a204bc13d8eca80d701ac210808702d901ae0288109039a073c1cb838f063201ac536408780a204240e981cd039e0e5c1d0838f0086028c0528497048210845368e2280a3074c0e683a1071e00b42108087030a376a025c1d3039a073c0288a3b036630140258b22836702240468bbe810f00b42108657039a073c32f80870bb61764761804102db3abc0108e32810f021c5a48b25004a021e016842116923ad42108c46805b3b2c013c02d004e2d2476b402d804e0ebc06e802d001a19a4332816d1692021c20781b3045a197c00f8dc9007600c422e831d1b8506ce01380dd005a1f5c6e441858086029479980a2805b19a4332816d004e2d24043840f030a0ebc138865703a607340008333036613a46e4849f014a2d542e89173086619e411681e5005a0c760e981cf10ae2d2c547804b1871021e0138b4902da061418e81b3066613a41e28001010d0f161d786650cd2104433f82150cf21ac436383c4863b061401380dd075e09c432b81cd039e0e5c32f838f03a20c7409884e30222003490c831b08d2372231ec67f1eed11a632b83970cbe38743eb85de878b19a41d0872886fb1be4423431d804e061406e83af039a073c0e8873b063a04445d484e3051204d433f82b10cf21adc943431d804e09c40b68b4901ba19941ce81cd0cd20e841c781d108220c74471812f05a23724a0e81f904761ca435886b50cf61f0a18ec027030a05b406e81cd03a221920c2c397021209c41c78319039a009c06e81cf02e201046e4406b872e0e3c035416d804e06145a486650cd2105c6e4867d004e) (ReplayFast.packedGroup 6 0x1cc23f855703ae183c24f84c11a2a18643098d2717f634aa2a2c607072206740448883121e4fb443f893f067a01b468284bd069634d41a18c99072618e42f585f51a56342c030807308fe155c5e88d150b52151426b84e31a4e0f6c2a145a98066051c56f45578b1a2b7c019813e8a8b181c5e8852b1a2a0ec422b83fb105e0f6c693447f93f60b4c16e8cdb023a2b7a1bcc4bd06f10e46044833d00da341425e83471866094c1a58d350686326419280e5031e06640c98d1f02062b7c2be837985ba31420c9c88126564ea443484bd0396213c2ba85f10e9614244a880bd9022135c30787c90b4617746954089867a0d1c619834b1a6a02241c8825081130cf41a18c99069634d41bc8d330e8e0b7c0368d050af612f41a38c3304a603040198adf017a02141c983250712051c33086510b0e16346938d1f0ee617c40448bb30382046c0c9815d1a5613b426c905e8113021468284bd011602245138d1518d634dc42a870b0b510e46305833d068632641a58d3506f234cc3a382df00da34142bd84bd068e30cc12980c100662b7c05e81cb109e0e24072818f0206347c2f883610722183c4aa894d13364cac3db83f90a150e460a281d686c302141b04379867a01b468284bd068e30cc12980c100662b7c05e808503960d2c69a884f068632641c4859310b203940c781970332040c68f85750be21d2c36d8d0b05b62534995850b076211941b0c6530982070468a808b17650b6e30781d7038213045d986211a2901b61a3833d18660d2c69a806d04a31b6c68541e1810a022c5d9815d0381073e1c983890cc507361bc88fa827b040c56f40fb8ca2194c327822d072234dc3e58d2a80db0cf41a58d35109e0d1c61983250c16132423f813d0c1e19442ab8d2b0bd6073407d8d1f039e1d5c0368d2709b207843e58d37045a18dc68a8bb3038a20fc4a641e18bd6132430588110a8a26bc20d893b0a0a0ec422d406d839e073407d833d069634d409e85571a5617ac328860f08fe182c427834718660d0c64c8393064a18b4318862f1a2a2ecc69b81c506c201b43e585b510222fb40f089b4839f073419e834b1a6a04f42ab8d2b0bd61944307847f109e0d1c619834319320e4c192864b039e349c318862f176634dc1b087cb102226a44da89b710661dec3e286ab17da078616d825117fd073609e860b067a34cc0e685770ae215fc68f8d2715be0efc2ac81031a59073619e8343193234cc16f834b1a6a04f42ab8d2b0bd6194423f84c90c160c940e68d1f077e1d8c34381830f96119422d8d3700c2065c46785330cde07823b1c33d039a347c09e86512619073619e834319320b7c1a58d35027a155c69585eb0ca211fc264834718660e4c192875713261edc343876315be07344d7931514b202ca0e6c33d069634d42f58325039a20423b1c0eb0522237420c886b0762142a3abc5eb0ca2183c305884f27524cac40887cb1a6e08b431b862f1a2a2ecc693806d09b211941d88504827b1324305833d069634d41a18c9903ae15ac2c8858f0b122b7c6998d1f05ba03ac059813d11b9155e19e83a11a4e073c305834b1a6a213c1a38c33068632641c983250c1e1944314862b0c4e34dc5d98d15038a2f6c68f85f100da155c69985b517da0b6c128883f144d16d626486ab10521f14396886d0eed155e0e7833d069634d4427834319321df4443899b107e255207dc60b099216240eb860f077e11fc19e834b1a6a27ec1c9832507122f6c22d84651a5603ec20d81970eae1d8c29584d70a8a1f240e687cb0f7234dc33c86c7108515162f58811125216d207dc5330a5203ec3e1447f8992182c19e834b1a6a0d0c64c83930e861d1c3a58d331a3e162c3e183bf17b2075c299852901f703ec207c7370aae13ca0e7c33d072615ac2b685731a3e2b7c0818146839b0cf43e58d370f920d1c619860b0bd6213c2cb83930712194c30786510c5e18dc31981cf1a4e2ecc68a88430a8a01b42b6856f0ae611fc68f8d0515be07342074545867a1f2c69b86331a2a18dc5d9862f1a4e183c32983431932182c232847f0a8a20fe2598163151115163bd81c50f9634dc2f5884f12aa23dc4cd8f19127e221c699879319b60d640d785b10a8911fe2b6856f1a3e0efc68241cf8c6e2ecc0e286331a2a18bc69386510c1e1b9441f87c51a6615c4036888908363b340e780451cde2a2404584b308fd01b60e2804900da2a24129808b09664f120e6c34b06860e4c081852b0a6603740f1873112721dc40e687c497b7182c26481d7077e116c23285c7032e14aa5ecc60b0992075c1df85330a52065c2e3845c97a313041c84bcb84020dc4717812f026e161c14e8146977f0ce41b28164977307c40f7827f17960e625d4c01903fa07fc6b78f1d17170dac13e4b838a1a075a5c0d2bd105e231a5bcc6c716db114c1c74b5f898e48b259bcf1b0aba10bc249848f09da2cdc2534b558b1e130c0eb4b4b8ac24dc25a4c1b5025d2cae1ac81ae964b16140994b2389c61dda58ccfe707e23fa258bc3051fc92c1e5838b0b9fce38447f44b0799222bfe1fa83f923f52bf62b1937095df00747f14ae9a2be070256dc55f10592a365468186887b170c21e4a659f9246fc27e90ee94c730ec8e24a61a44616bc8a74a5981ca051a120c25d048125f63728834915340bc27c90328a7f)) (q (ReplayFast.packedGroup 6 0xd141a4834b16220cfc608814b06a606bc45b89410ae20e242f985ed183230742d486510b12304c1ed85470ef61df461287df108916a61a4834506962c442f68c1d0bca075c1a4833f068a30441a9834b1622052c3128629183630943be85a9106e270445d81ae8b530d241a283950dca1ba43948c1e8b4b23dc78c83908aaf183c31986270c5a309460e8c1b0fa215163be8832895b06bc78c8851038e37ec072852b095a23dc2bf8509828e2b22256c4af095a304c1df8c148a0b1d7c3e144bf86920cfc1a28c1106a606bc45a92eb01ee3c6433084ab0cb60d2c58881c7064a17dc6fd818901ca013452b84d309a2131c60f8c13182e214c4ee88f7183615ec2be8c2115921d7c0c984818abe14b223fc14b029e2dec60e83ff8c5607021e1c325116a4bac0c4804906920d1427a836101ca0e4c1ca81470cc2033a1c8cc1106a6052c0d74387896a25349758189009201340658a5686c30d8456480e918310d8607680e715950d6e4d682d085f30714259808b04a50b6e0a381d705d618b409b42538c42219a128c1d70cae2bf20f0c2890f4e13d43a48773076603b488741cf9e2602d20e6c4c903ad06b63018d9b077e13240eb85551a5901be266806e8327164c17c87c282c71e0c419413d8c32480a07dc1c90afe255205ec82f0bf6138c26585dd0bb205a421d40b38c3a37ea044c7910b0a18bc0e6406d86d21f82030c4bf1139013e8e7871923a100ae1a58347067a34d4619802b15121b6c0b18d0a80570cf40368d05069634d4427834718660d0c64c81cb04a60184024804f1a16182c015863b0aea15bc2be8d1f1a4e2b7c08181250aae06740918cdb117605245958bb280570cf41a38c3300c2013c685860b009201b468284bd04a6072c1a58d35109e0d0c64c8393064a0e240448d1f016604f40158651017a17ac4aa8951136621a43bc80bf0326345431a80fb0c662ecc4088d37144a1d0c3a3877b0f8634ca0c9c653097a022c5d986311a4e0f6c67883fa817b194468584bd1a5618945e8862b1a4e34545d983db011602fc43f888325ba243c0d6402b87260cf40368d050112347c09e8389068632641a58d3500c201241a38c33009e342c059860b04a602f40c98d151a6600ac69581e1039d04f6019813d0b1a2b7a0e7cd2b1a3e12f405f887f11064b74999890f110e1dec0e78d2709c6288c1ec81ac839f0f6c23e94c30901064e1c4833d068e0d2c1a18c9900da341403080491866013c685860b0112347c69a80b3017a3454129802b1a56078425e83930b1604f405f887f11064b7448781931a4e0f6c0d6c47d09020fec360926483270e2419e8325068e0d2c1a18c9900da341403080491866013c685860b0112347c69a80b3017a3454129802b1a56078425e83930b1604f405f8883121e4fb41e181cb109e27ec0e78d3703261a1c47d879519b60b4c1ad83868327138c1ff83b10a560394081813b15bd04f6019813d0b5100ae25e81cb109e27ec1c983250bd6255432689c113664e7c0c981ad1a6600ac69381cf1a6e1f2c40887430f8620343bd8cdb06b620ca015c84f039612f42f588f7127e2544493877912aa26cc1c9832507120f6c12888110e861f1c343802b07f909463e487cb1a6e2114423877b0dca15042d6847a835b213c4aa89b313360c941c482df0e8e221c47c88110ef6209c3e488451a6d064e2a28d1e817b12f40e58d35109e13040eb858d15be0b7401983791a5617ac2d240b38c16183c0598d150982075c2c08d270c220de469540b38c1e1864310861308fe349c5d98d2b033a2fec08589e081130c9419e834b1a6a072c0368d05097a0d1c6198061009e342c305834319321d2c0d68adf011203940c780bd032617c40248253109e0e240598d330b26094440889b312aa0b6c042839084a3182c25e81cb0f9209444a6932b0a160ec42328361072300ac05f42518c16183c2da81d70982345205ec5f1109e237498a886b12aa26bc05e8508835b1d2c16e803301d605045d2889481130cf41a38c3300c2013c685860b009206741a58d350be201b468284bd0396213c0d689550c1e11fc0448d151a4e13042c381d6835b0cf41a58d35068632643a585f1068e30cc030804f1a1601240368d05097a094c0e5884f064a06b41288d26835b182c0ce8149039602244a6864d2656251407b81ad1a5613642db850508360ec422f41ad8c1606740a4815d176606b41bcc4c1268d022630e86110721018619e806d1a0a12f41a38c3304a6072c1a58d35109e0d0c64c8325011222041e188692752155c0308d1f0be21d2c4a888110da61b6c30787c91a16182c2da8d150982075c1bc8adf0b0e349c308861b18bd0de607583788b6b183c30c86210c3e184c23f8d27176634dc6958adb0bb9155e192856f0afa349c56f8251824a048c66d8bb305a60d641c340618112220c9f6833d00da34141a18c990a8a0cf4030834b1a6a0d1c1a18c9900da3414044888310d209442f58d2b02ba2ecc2fa8d0b0c72052443f8f1917a206b668a808b0359094630384bd1866072c69a884f12a2183c23f8d150aae075c26082508aaf4fb42a2c58d15be00cc16e813e88ff188430983919766057469540618c0e0e44044888327da21a419e806d1a0a12f41a38c3303960d2c69a884f068632640ce854512a2183c36d8d0b00c2) (q (ReplayFast.packedGroup 6 0x190c02b8c1501160184429884d183e309431b822d0c52305c60e8173083a3a6c8768436811719441a48345072615d42bd856f1832308460d85650a09018625a86430c1e071c1c3864d010a03dc2d38b7b0c5618dc31a8c1d184a305c3e885e880af0d141a4833f18220d2c58886430ca2183c32780b91826071c19283950882018452b805716f60d4c04589c3017e032c32684af0976305c60f822d0c4e309460e87290fa225f2065c34506920cfc608834b1622190c328864f18262134612822d0c5218bc60b817318360f6c1f38e96817f19443078349067e0d1460883930aea15ec2b78c191842306c28286250c5e1dec60e8c250fa220ca045c325072a22c407b81890b4e012404280ca80af190c30781c70c5618dc31a8631183a309460b8c1b0fa221341aa84af13ba15bc4aa88eb11622704183818902c609d402b9285119901861a28349067e30441a58b110c8602e460981c707260c9425e814100c22b242be808b16f618ac31b86350c6230746128c1718361f44426835513ba23ac184408b8ca2183c3278353017e022c60b822d184a213499640bf836222e478c886911ee0e1405f4061864a0d2c1a4834516220cfc60880b918260e4c0a084bd0c1e071c1ca81af16f60e440d688b9027e21a46108061017e307c12b8f5d17c506be307862b0c6e18c40908c1d184a306c60787d1109a0d542b78e3902c506b625e86510c1e193c0e3808b0722305c78c822d0c5a309460d884d0ade23da0a0cc111622190c328860f00662b240a380e50282061a05cc34b06920d14588833f18220e4c19284b9035a295c05c81d70c8606bc0c3818901ca01240268c15028e24941b041af98222c440eb86430c1e050645389b71e32250c0a0840d035e2dea206c60f0c5618dc31a8c1d184a305c1aa85a88283229c4a18f19136e22c46088b110c86183c0e385bb1836169c5bd862b0c6e18d460e8c25182e21341aa87d1106612cc2dc85390c9902e61a28349035a295c25c834b16220cfc6088325072a0e242b5858f0b22109c6108ac905ca11fc04280b911e60504024804d113230544348061183e4d44206846488ff03e41eac6df030d03e60a4847e81730d141a485911592163c61082e50b06306c1a58b11084e194419f8c11064a192c02680b9182a0f540c3868d0292307407c86190c36305c61287df22e5198e5bd8c030142305a325c5911592163c61082e5084e15ac56641ad86960d241a28b1113c60c941ca85a5159206b42c78583084e308460d82e5019e01240c583d591564fb41ea41ad872a06b406746438296053c5bd862b183912b64a185b8835f0d4c0d741ad8972075c1a2834913c616941a5833f07260c941ca80cd095a06b404281d7162236d420886430c6218942aa85bb06be14ac45a92eb0aad06b625c81d7095a00ec04280490c1e0d141a48ac906962c4419f8c11064a000c04081ad18320d842bc818b114e22ac78c893b0b76306c32183b10a16141c3a184d9103630743ef862b184a2dec1aa814b0361190e80d84108b77183c60886310c4a2dec1af85a786a606c20d6c1ad2036366a256c03b0c1e0d241a2834b0726044c00780811b36409c24d8505182e4dc461084ad0c622dea2d2c393072a16440678147019a168e068800f24a112e61a58349068a2c4419f8c1107260c941ca83890c9e196430488170c0a20642ff8c1d029e155c97583c30972168c067814701a2265a2d1cc11162230740a78c150226033c066803b0102000c009817721ba104422190df092610e225ccb11182a0f0c6088c1d029e30640e3807f14ae013425c85a502262b2480e902b1bfe15e43e8894d184a168c2d38847204a408c3638b128b4b30445888c1d029e30640a380d1022e000400b8177082240d4454855d09d9155e0c383c381ca051c1b0413f80ba0d241a284bf095a305c19f8c1106a60d2c588814b064a22d445d92eb138206240c38557027e304c21381d70c12181460a8c19009a0f0c52b44278b1216441b0413f864a01741a4833f068a30441a58b11029622d49758189009203dc25f84ad182e21440e383950af6193425e84b50976295c60a8c1f01961824394849708c101761a48345097e12b460b833f18220d4c1a58b11029621440e389e3064a0e542f286430be617dc2f68c19182a3074313842703ae16342c48ac918260b940d788b71e324fb4477813f006600dc52b8be3019e0334034805d0132003460184e7049e176460f87e50fc650ac34e8678897f0d2419f834518220d4c1a58b1102960e243298661097e17dc2f68c15183a0c7426684cb0982304c52b8c1f182e1a2404581b1117225ec70a86e50dd230943ef8846897f12ac1a4833f068a30441a58b11029621440e3854707223c6447b857b1826132425f8c148a8f21440e38c190aee1692256c349067e0d14608835306962c440a583950a8e12b44538f190362021404580cd14ad16a63e8883508ea16ea2a3c3450692151c60d834b162217cc2d48581183112b61a28349067e30441a9834b1622052c4288325030e12b460c857707220f0c17c8a56895b0d141a4854718360cfc608835306962c440a58393064a18142c089110ab212b22a3c349067e0d14608835306962c440a58851038e0c941ca8571035e22d478c92eb0a8e062447b8049096616d60678a568a8f) (ReplayFast.packedGroup 6 0x1ba4375814b0cc603e207bc05702820d241a280b918260d2c588833f18220c941ca86090c0a17fc60a8c19183a15d407b41af8712211c42488170f7e075a05fc0cb0d0e0d241a280b9182600dc60f84bb00ae05041a58b11038e0cfc6088325071215ec0d68c25017e211c4248c1d102e1f6c3ee877b029e075c9aa81af08ca01240c488ab25d64ccc4a685ab0c222b242c38c1a835f304460e814f0712211c3e488490af6071c1928395182a0e0c60b8061070e2584204945080c330743088060835b0d241a280b9182615ec02b814106962c4419f8c11064a0e540d681d70c1217fc60a80f7183906b61a4834503160cfc60883550172304c2bd8037183e12ec02b814106962c440e38325072a0e2432c81a91836161c5648361035a187c3118c1716f604b4607877f02fe16ac12d824f1326295c60192eb013203e40c341ad841a261412d80490b6906a630d877d12aa27044cd88330f621f243a1881a83170d241a280b9182600dc60f84bb00ae181448881d71836163430d877d0dba2b22065c345069202e402b8141006e062c2ff81d703522b242b580cb0dca304c60f84bb06962c440e3833f18220c941ca8389017e30941aa81ad0f82161440d8c1b0f92186c9a441ad984a0d5437286871826307c25d81c718421ab4172866f25d21c3c12d8a57013203320d4c56b0dca0d241a28c13183e12ec1a58b11038e0cfc60883890b26161c6108c1b017e30941aa861b0efa4d9a0c5c0cb0d0e0d241a28c1d0316069e3728349068a02e46098037183e12ec02b814106962c4419f8c1107260c941ca81d70c12181460a8c190aea03dc612870b18061a3c4bf88af07861a320c5c349067e0d14608834b162230740a780cb08ce1b9434380b9182600dc60f84bb00ae05040e383950cb215ac09f8c1902c6164c2c386ad183619ec26c8611103623dc3e484ac82c715ac6088b11183a304c60f84bb038e0d8434688ad25d625ec4a68e150d1e185c0e18a56827f0d241a280b9182600dc60f84bb00ae0d2c588833f064a0e541c48911027d032e372868706920d1405c8c13006e307c25d805702820d2c588833f18220c941ca8389182e032c60e808d0c0a24440eb813f9836163409c8ac8819717fc0eb85ff017e1c3433786c50d5a1f0440d40bf8bfe1f7c42281a71035023660c85750976071c0a7861312aa19344bf88b11b0e38540c48be314ae0124916403780ae05041a483450172304c1a58b11038e0cfc60889e3072a0e2401b8c210af602fc61281a90dca1be438086ff1806305c25780cb26a2023460d813d183a184c2a3864d16f622c4346812306c104f62ff87df108a22cc40d408d895e186447b92dd027a0214046818a81970d241a280b9182602fc6128057035200dc6108141072a181448881d71836163456482e526a218141a58349068a2c440e3833f1822278c19286f90e021bfc4a48c03182e206c1a889dd0fb62ffc33c824b0d3a2f8a05fc349068a00dc6108057067e30441ca83550196075c9a887290d0e1b9405f89110b1a306c564861b0efa4bbc9c485aa817f0e541a48345017e305439486e526a21a1c02b80cb03ae0cfc60883550172304c01b8c210af605041a58b11038e278c09f8c1b0b2a186c3be936725de12bc25e89bd182e295c99987b505b20b8c6078be316be033401d8069023904fe1a4834518320cfc608835506962c44192858715920d840b1877f181e04b45bd814b0c4604fc46f81b1006602140c5c41514ad058e1aa85ab1322264c4db92eb106e1a340c58c17183a01241bc40bf80ae032c0eb80bf06920d1401b8c210172304c1a58b11072a11040b186230c362dec60d89110b0e30641b08113076604b4607877f22220f3c33e935082c70d241a280b9182612d402b833f18220d5401b8c210af605041a58b11038e23dc4db81a90dca4bbc3be877f1836303c4888547025a2dea07bc4b5038e053c3e883830c2a0e1c60b864d010a22c407b85a703122dec026809714ad032e1a4833f068a30441aa80b9182600dc610857b00ae05041a58b11038e0e5430485ff182a1ca460e84b50dca1f4430a9348817f0d241a280b9182600dc610857b00ae0d2c58881c7067e30443bd80bf03ae182430285ff019502fe410803700ae0d1405f81a902c619ec776872d12221e720d4c3950e51058e34386590ef60d2419f834518220d544108c210dca206c3e493391062161c4de8f05159101862a98c1a806f0e549a883950116015c0a08349068a02e460989e30d4e2f8c0308c2502c619e439486e50df61b1460b81a9006e20643e081d68353187c1a4833f068a30441aa805706962c443bd87bf0f7220dc0eb8b871376182460e8945182a053c3e88f5682c70d241a289e300ae018461286a717c6050405c8c1306962c440e3833f18221d5401b877b0f7e1e3c0eb8c1b0c1218142ff856f0197305460c8c1d096a25e201bc349067e0d14608835506962c441c983250f86064c2b5858b15920d8460c803705c206a448f8a5700922022030c39501160e24065806082830d141a489e3072a0e24429884d10a2307c6128c2100c2022c05f80cb8f7e21143ed87dd0cf102fe1ca935081171a649a8406187260e240eb88171032211c42287c70df21e3434c867880af0d241a280b918260d2c588833f18220c941ca864f0ca2)))) (q (q (ReplayFast.packedGroup 6 0x214c02b8c1d097e2dec0458061184a053c2f6865b038e278c26884c71826305c2bd8689083a255447b838312fe250c3e4868b0b6e211c60184d70e0e252429640b990a6071c026818925d62534091857f1591022e2f681c701ca1a34975894d0ae215fc04540b386920d140308c25067e30441a58b1100ae30740a785ed10a600dc33084ab0cb6071c4f18393064a0e243af850501121e4c3e3878d1836303c1a780b901ca1a3405992eb16f625342b7857318262b24205811b09e614a205cc6610cb614b429984f30cfa102c00183d280c30d2419f834518220d2c5888057183a053c2f680370cc2196c1c983550fa218540308c210ebe14143bd883313764bac4a2868d0b720394046c4d70a59018630a8349067e0d1460887d106aa0d2c58885ed10a600dc25581c7097e2dec03089c112aa03ec2b8808b9592048c60d406190661df43bf80bf1835015e42984f5006e198432d834b06920d14588833f1822200c2cb80611842015c3e488150fbe30941aa808b182a17dc0468c1b09c614a429680e50172187c60b84c70986295c03f8c1317e20134344867d20ce41743a9810109b502e61a4833f068a30441aa803706962c4419284bf16f602e4419877f017f04b460740b98bee12ac0e389bb13824bac4aa82450af6295c2688c12811712ac26684c90982295c6098c1704b61a2430f8f4680af00dc32d881b06920d1401b808b0982305c2648c1300c2308442986610ca6196c19f834b07260c941ca83890eb21da406585d90bbe1474273851909c6117c60d80bf243218640b781471592015c05c8c2481970d241a2808b13c610b44a4408b86920d140308c21006e194c32d834b1622278c1c48c150bee022c3ac8769017e138c2ec80cb184a03dc31d857f097e2b2409cc12316f503de20d84e306960d241a28b11182a17dc42980370cc2194c25581c701ee15a41ec8483182e187c3748f6481ef0d2419f834518220d541a58b11182a17dc42980370956071c3bd80f70866305c30f936881ef0d241a289e31291032e4238935108902fe1a483451842214c01b865309560cfc60889e3064a0e2460d808d184a211c8ab884514221c143838c17180618641a8824f097e08345bd8121159102362b88853006e12ac32d834b06920d1458881c7067e30441aa877d0c3606a49b386890dd2304c2618c16811700dc32d881a80c3214c01b865b0ebe206c1c980370cc214143bd875f0f8e12ac32d834b06920d1458881c7067e30444f187c90fbe1f943f19313184a4d5434f83550a52304c26b84e3183615bc30d8833137a27044a089550a8217dc1ed8c1500bb130460b4037868a0d241a58b11067e30444f18393072a00dc2f286390c8a17cc2f68c19183a0184612835500ba30842c5875f03ae14143e386270ef61a1c60b808b183e1ba497789bf12f61c7c12c8b8717c61f9435093128117022c3948981170d01761a4833f068a30440308c2506aa0d2c58880370bda30742f98c19105e306c2fb8c150c8e18e42f289e3064a0e541c4805d0efa2dec31581d70b12163456480b9183e50ac04686870f9220942d540b985ca304c60d877d18220d54344874f02fe264412d824f136e295c60192ef012a1b94121408d970e252421090ed08b501861a4834506962c4401b85ed183a17dc60a85f31832278c1ca83890c52215c3ef85890b1616344238c1318422b2402b8c1f28561be409e405787120d241a2834b162217b460e86290fbe211c422877b0dca17cc60c864513c61a24501824f18061c1c4a48b86806f0d2c1a4834516220cfc6088393064a0e2405c8c1300ae050401b8c1f017e032c612806103ae205c30288190bfe211c3e38c1d0dca308434481a7011a305a030c349068a032c61280b9182600dc60f84bb00ae0d2c588833f064a0e541c4865900c216142c98c1b159204e43ef88450f76206a030c349068a03dc60c856b0196309405f80b9182600dc60f84bb00ae05041a58b11038e0e24610868900c2255432688f7133625fc45889430276306c09f8847108a1b943bd871f07021ed209fc34b06920d14588833f18221f243ef8c1d029e3c9a09dc34b06920d14588833f18220c941c4858715920d84089868d027e1f7c60e406186920d140658c2500ae0e2409d86e5108e21243ef806082770d241a280b9182600dc60f8c210d1203dc0658c25017e015c0a0834b16220cfc6088325072a0e2409d8c1b0b0e2b241b08113027e1f7c60e861302c504fe422886322321dec3cb85ab0502264c88492eb060a061a09dc349068a304c610868906962c440e38325071214d430886190c3a165460e8c1716f61f7c423870b1806093c1ab8121181d03de1a483450196309405c8c13006e307c25d8057071224442c5813f0b1a306c61087df15921a2442388450dca1dec50186dd049e1864601870b182d032e1a48345006e307c02b80b9182603dc0eb80cb0b163084344818a8197015c07b81d706920d1405c8c13006e307c25d814106962c4419283950196308434481ac819715ac0e385850b26306c56483610c36253c4c293ed009204ec01985b4817f032c1a483450172304c01b8c1f0976015c0a0834b1622071c19f8c11064a0e2405f8c21035e30941aa80f703ae15ac3e085850b26162c40d8c1b06c21f2430d89550c9a27044588835030e) (ReplayFast.packedGroup 6 0x6a600b83d3268a130429041a787d20fac260820a8317170c3f481d7099e1c320c4c2cf0ec251ac09b417f81462d7c05541639aee0b341b8812e829f053c1f89420829f4c8c8ac414b8ace0b3c09986770f410506338855f03a6238a09fc0c500f504f6a6487508277498c9398f10827351f4088411b8bc614aa080c5d109e103ee30d854481d303a42f983d481f31b2421e40f7909e0d4ca2440358e9200d2065d35904ba0e2412140c194921ba452140bf8c4e129205ec373108902ee2898e1e81730e3442240b387a20f3c001867109e102b621b84390cde00041eb40958cfa4a8476382f726be4dda049cab9085d02361d7800b0752001459c811680c3214c4278a0e809b01340738f78804f009c92e405d80ba27a43a38a0a80bb1d2c3a289ec80af1cc428e8da0806f09bc8b5403585be1eda019c349068a0d2c1c98b11006e198401a83c306920d1401b803314ae134460980351832133460a83b309a6307c42984c707120c941c9833f18220d2c58880570be6194c255865b038e0174326894f116224ec0c3868d0a0e05240a580f9183a135c5bd80930bb617743f2843a80bb0d241a280370066295c2638c1709a2304c2698c1f06962c4401a8c190be6194c25581c7067e30444f18393064a0e2430f86190c2618846128c1b183a2dec3ef808910c6211c4228c21181e1b943bd82d90d120d3c3a792e91326093c9758c03030e025407c4033806a00dc1a2834906962c4419f8c1113c60e4c192838900c200cc31f805d1826132426184cf182a305c60f804d048a187c30c861304b622b46128c1b183a21a43ef808906ee218c6108085181e0b6407c834f130501761c4832507260d2c1a28349067e304401b803500c200cc5888057183217cc255805d01f2061c45588ad266624ec490808d183e02b460b84c1182a01341d9850708961b3c2d08c0a815b00dc32983450692278c1c983890c3e18643098621184a306c60e8b7b0fbe022409688451842303c3bd82d90e9d0236192834b06920d145888035183217cc19f803700c20e24608805d01f2061c455893b072600cc02b84c50996305c60a861f0c260ecc6128c1d0a161f7c3a18b8680bb0e24192839306960d141a4833f182200dc01a8061006618fc32984ab0cb62c440e389e3010a017460b861f0c32184c6128c1b183a1f7c0448863108e308460786e505b20d3c0458c1f09961c0460a806b180601342ef824d0292260a045c25b0d124ba202ec4c1098a305460f804d16b20912019cb1100ae30642f986530956196c0e389e30066044c0458c1f10a6261447b864d009a4b744588c15030e1a342648149029603e460e8c1316f6021408d812326ba306c20d805d07b611f2045c0ad162230642f984ab099e132c6098c1500fe0ecc0268985272a384a019cb1100ae30642f98661028e2b2404588531b9e307c01984cf1825022e33084ab038e2614326804d116230540c384c901f2304c042808d28fd01861c98b110cc20f0a02bcc190be619844f1863b0aea15dc2bc856d182630845648c1b098613442678089182e295c60f8c2506aa1ba402b8557029604e202bc8a7115a26dc4bd92ef1c2a1dec34387c4806b00dc1a58349068a2c440e3833f18220e4c1928057183e133c26984cb1826295c60a80350c9215ec2b7857d1842306c564875f101a1a9479b8c0f17c603941a7825705aa3daa01ac34b06920d14588803700ae307c2658c150bee131460b84d314ae133c60986530956071c192838900c2039412288ad116221a401a864d13ba187c30986211836309460e8b7b0fbe0df405e403586960d241a28b11006e015c60f84cb182a134c52b804d099e304c2558851070a3084060875f0d4a00d45f1406186960d241a28b11006e015c60f84cb182a17dc2698a57009a131460b807f099e304c33084ab038e0cfc6088393064a0e2404680611246022c48983b107f6112c2368dc50c99022e1c48325068a0d2419f8c1106962c4401b84ab00ae307c2698a570996305402685f7072619842678c13011a01842628c170cb6071c5e1852b0ebe3084428864d13ba184c60d84e3183901864588ad9031202ec04280f880af00dc33084ab06960d241a28b11038e0cfc608839310a6015c60e85ed00c2133426484c114ae304c60b86130116306c4ee856f07b622c44a7868d121e039404683fb07fa0ec43448bc30ebe3082046c0330a11022e1a4834500ae307401b80610982305c30984c91826133452b833f18220d2c588814f0bda214c33086530956196c0e3838901161a3407280b3184215ec344895511ee25fc4a18e150dca1ba461288470f92205404685b881670d2419f834518220d2c5888057183a022c34680e5006e198432d83930ebe1204282408b86920d1402b8c1d006e01842608c170c261324609834b162217b442986610956071c19f8c1113c60e4c1c488a725d626dc4a6857b18421414044877b08523092030c349067e0d14608834b1622015c60e814f0bda00dc2558325182a018430886130c2e306c60b8b7b098e130c52b8c13009a096c0c488ad10d2048c0608033159101861a48345182a0cfc608834b1622015c60e814f0bda214c01b84ab038e0c940598c21097e2dec0308a57009a02e40c49337183501861c4834506920cfc608834b162200dc25586530cc2)) (q (ReplayFast.packedGroup 6 0x10dc417937082db52542b3873706fa238c06e81e311962ad40b644bb8ab212e606e84f2896b038400b9206895b120c9cd44a7a4ba52043ad449d850609743e744819cbe1bba23fc6b92885097619c8b29247a0972236c18d0dc5112e071855d1566201a21ec555085b144c0eb4429a9924c6a199c0d5002e1a1414e825705050a060118f8a84bb38bc0b242178e621f9c59141c9804a3f5a0cfc73b01ba04020cdc0dd12e505ee06e825c82b303d40bd8e7f02ed054e26184d1014903fe33887a10eca0a0a04bc65b1e99015633e83eb07d229bc33e8280807303fc21e8ed500aa3b8c0e481c7039603740ac937f1e4600e447184ef09da3bf43988ac71dee054c5aa81d71676164477581310f522adc50e815d012e2ba20a9c0551dc6037421e8ed501fe3c8c01c83331e0613b42cb937f08ce071c0e285bd0b823b7474586c3084a32bc0a9403982b20fbc21e8ed500aa3b8c06e80391d9e376407f84f51bd231cc0418f0307762414a5a8ef100360fb4718416d9bd231cc791937f01ba29c44658b2d1dd22ac42de84a682b310f476a80ff07d500e607f843d1daa01547718dd901ba085c7569371007204dc10080a108fd00e621e8ed51bb203fc10b8ead07d600e443b896b10ea23441f793771dd6015477180dd22c23bdc0f182b1058e0b3c7648efd25c61ea472b8697002e2b3c101841482331cec56740ff887a3b5402a855d1dc503ce9a286711b4103c60e7895f067a0462077cd8901a20b1c14e8bb880ab015421e8ed4819300fc5bc4077826621643d040558192036c76480d11cae015476781c9038e072c6ec80f110ea223c0778f6105120a2c27a8ef70d0235bc78f8e1f1bc61f5403b842881e30154767803901920364745801b1c620fac1f48535092612e476e40398392072c1f7840500723bac101820717523ab2064c0551d9e07240e5816d01924ddc099813105620db46ec80f107d60fbc201801d1d5a4dc416382c1059e18d476487c503ae03cc43a803904062ea2079c0551d9e072446882750512056472b80f301fe1a0477b4159802e149408a40ff91a209d4144888f00aa3b3c0e480f31ec23bdc27a89370ee503c620083ea819305b402a8ecf01e203fc74580c9002e158c1d48e55001a481c70481591dba066c29040c9802e0ea40e481cb038a28646e39207279638240648edd0337100424040ff80aa3b3c0788017085903c602a8ecf01e204b407f8e8b003212d207fc44b01e3159c77e85630aa214d40b680551d9e0ea409782b101e203fc7188019016903c60e281c9038e2ab472b84d71d16067c0788ec909723b740cd8f030b6236fc560419b85fa066c1a1915481e3015476780f11d262bac27a8ef71e061a04397876e82db0154767849d02da048c236416d893a01547678dd9003a3ab41f587d5080605b40ff449d893a3a2c02a8ecf002e12b425acdd9096a10b629a84b91dba1f5c21644b9838e07142d78f3f133d12d602a8ecf0752003409b801b1c6202749b844ad9bb201547678017093a3a2c092847f038e07143eb83ed1dba3bc42d786c102a6228448c8e06893b0154767849d002e376402a8ecf075202d423f449d80aa3b3c225846d893a04946ec916505ea07fc236449d826e0bac6d3814681e307240e38b7701e112061f48467088e2e12225c1b5085b38c407fc01b1bb101566ec80551cae13ec216888d111e222c48b8903125a1eac77580ff003e3b5207fcdd9089603fc236c01d1d5903fe59d8dd90432051c00d80ff1c61112ea05937081ff119c0e481c7038a127424986571de23b7422589a11d1606d45568607157d01566ec84850392071c0e581c500aa085c756843d1daa0eac1f5937107de119c2368ef7090200e44398917003638c477483ed1dba3bc422589a11d1602d40da8aaf00c603fc50f8b5f15d9120610181b088ff006c718446d8392072c0e284f9077623fc43880390036080c71881fd013e028404c898d147d085e00e8dd880ab376400e8535087a3b5475683ab1bb212140e381cb003638c410b8ef10896493c336887b255613842cb80551dba267c745806323e6382202ac1c703961f5c24980430872003c22080551c11085e10b8e0488971adc36087891db9085e10c85630aa24ff410b91a703ae05940cc844b1d461274516444b8392071c0e581c5019a285c0918a1e887b007c6ec442d89f63d82214c06f142d109e1d683ab2005107635e8fd8882b19c40ff81ef03fa2e2c0f6440d846e35da1fec29d16cd05be1b1836d02dd0dbe11c8b1506de08021fdc3ab25950f5607180268787086c0f643b38e760ebc9784399a396473489691d30e5646ea15dc2bb24ad0e469b8939b17010e1e315946a8707069429a813682cf010c0b3437d80060de62ad837789e60da627793711e46189c2fd8de903ad0d8633a93710f4a18cc1b487050fdd0d5e39b855b174d0d4e1938273112e23a4183435186ca0e6217ec03f05f90c2619c87f285cb23dc49f854285c7189c26081d685c313442d242d58b1e1f0a140c62d12b909be33f86690cf1097601f865484af0d8c0f881ef05d20e62126c6c910dd092e3b5939a848b0a2c4fa942c845b0e241ca823e841b047c715420ba6ee1ff4202862d0351074e0bc8171067a33ea0e1c7a9291106c600a8f96835f09ac063415982b2445a0d6c2f5043d) (q (ReplayFast.packedGroup 6 0xb2c1d34187920e3c42060c663050500d619c827b260100ce30c84b104aa096412d871706f60e1412381c7129e4ccc2c382f50066164c0eb862b0c5228c452480c106a2136c9a48a370f9a0c9a019c25b04b209542588385038e18644a793330b0e0bd412381871462299c1b8862b02ca075c2c6859114be296c344857b006a1d140198a68830f096c12c825509620e140e38619129e4ccc2c382f50c9a22c44a6837f0702091c1a88223151629141b8862b07b605940eb8a7b069216345548aa101da1d2c19681868447096c12c825509620e1430c894f2666161c17a871706f6141c0eb858d0b221a9c1b883db0446169412746a784b60e041238a39147e15ec3a787450f020c9a283c6190c5618a406085071491169612d858d0b222a4c38d8034849f29d451985910b49088e12382f502ca0d241ed8385129e4ccc127825b07021a242bd874f0efa1e043538223024228ca353c0350e8e2a8c555858d10ad161e5178a4b06e218ac1ed81d7149a16342c9859114a2294c5278689006915c62c385a68a0f15c43be850689b712c437484da8af70e041c2857b0d1233f2177c2ef177d0c9e51a8a4706d60c9a111ca6b146a29cc1b8822287b70bc402f42e58c320f6c2b782e4818f0104055406780ce031a33ec03d1cb503f61d680fc8c5b1ea43c34433a47a02c433889991c5e0a0a1d3c83911822604316879e872302c4001800708a64af42f48391016e37a42008493091e3c540eb439181620e9c21983908a9712540eb44eb8a1e152c27544398cfa02c4001800707d22d2c1cb81d71b3e10e2058c68501611a862018b448d3b1a743508c570e963192350c7490e8e316234ecc2318421d1460c46998d7a070a33ec4031e9d068e35c81a289033d6c182870881630374058432b81b24542058c6990cfa120405886a7065603648958d5b0d3a006c7fd469d89221a34369468b80363fd233ec68b0d3219f4369869906560364346912a8d170cac8df44818656120406e80b10d4e006c7fb44818d160cac24086832389120634c86a101a2120434e46a1865645e405880210d4d02c634c80d901621b6c19580dd01a21a7434586a10d821b748a58e6b090313f424046a181623dbc35046dda82e46fa058c0b1065645e234fc5c503ad02c634f86db0d7a1b7c345832b1d1e1a0c4b2928911aa25a4058832b01b203448a7869d0516187497184fd0ea2454415887a71de502c619580b10db91b7e36d86bd065602c42d794170d06034490e8c530d391b6e36d86988dbb03648a346db98ee1b4e19591bc8d4f0cac84c44818d723b6c98889530a6a0fac9b883ef08ce12049d846a58b5e269a350c32b23851a2e33f868a8d3f0cac6ad469d865643ba34cc32b016246ea347c01b217d1a3635e94168d170cac8e0467d87d219bc0039371087e0e8421d4113822a044c0698d5c8cd316f40eb46678ee21ddc2c594808cc70974143465580424262325d165026d192639186ae8c8f001c0994645813a50ea321d02d20720c14825463f859e04da31dc28504ae499a31cc0170a36365a316c765245d03de0e280f68bff17fc40f462381ba2cda2bcc67b17ed0ad61a782b489c31d0c27040e98af203a230ec4fd0489060636181808c372bfc58c41b381b206ca30ac685126d16d6007890a866f0cdc2da436181b60d82307c0dd14e117e606988788bef0eb449a45f58d0a1bb226ec0d309b911b6069846c85371c9c14d4539801e14e2080c73b0201082e33e820a8be7036c54745ed81b22aba14ac0d5052917a60098fee8107037404144cb867e132a1bec73706f90b8e2fe82e283c703740f143758c6e0dd21fec4d121cd03be077867107f917961d492b28bc7000c02a45ab8006001c05580a50bc616aca2c45e3800e054ca2e45dd8006464c32f9220815f3fcc85980af209d0ad613982b48b7718b4317870c89c3138427e850323fd16e627d81f48b6f1634099432786920592183c14702650a3e193834f051e09cc46b88e7060d0d4e1a783528b6b25bc2fc8a8c8b5713341e945a992a61a4a1b2cab309dd08b61b2822d06310d9e7af88f682d718ac1b3816b03810816317820488bb1964330845c8b4f17f431281d684c3002405580a504c22efa2d2c62b03ad0f9e2ad83e68b43172c0eb45958d721b820e8c0e3059607442af86670e7e1e921b0c3ab05961ce40e883610cf113762e0851709d90a6ea4894950ace0b3c3b08dc1026e1aac1b887a30e16137214bc297053605922c7c6c90ba210da2bfc55b091e2d541f5457d808610ba2b9c3ef13f115b648292ab192d159639b84f28aaf16c48648dec83cb110c0f24547855a4a422a2c3ab1c69150e62e81f081df00540774541858e48f45e581648a73063499d44dda92a159c0258c830f45101626e909e8353123c24180170a4206a41cb83d680ab101402a402d87de00b2197c68114750b7616e832f01ce4c5c0c345258396071c7308a2a8a17142c29285f10be62d5a292c50b16a217e46b1450b8bde17d42fb8b608a130ea41d58b068a0f21349b3450583da07ac00a8ad089cf299453191e889c3441c88584f92201136e426861b0f064d9a265c7e71ad5131e06f8026898b006432f449d81ba1cfc163849c8977075c328865306461cec25d444d889a075a25fc0211f15041600182cf0f4204cc0828858897b) (ReplayFast.packedGroup 6 0x7e412f837302ca0c9404d87df117a08ec64782d9011a1fc464e834f0aee1c0466780330ce618a463c805d028a039c09b818f172e450c1e282e1195a29f42f782f881cf0e1c0b48ae4811b04bc569838702ba2cbc0a480e880bb323c0f987d507d2329c0c78689024609643c08cc480670dcc45e823b0fda18a43ef809b03f219e41e583a9075e063c1c3815d0b8a00cc3a1808d0a5e018402e80e713dd018603087c281cf01745068749142501860c98b2480670dcc45e823b03f2026c31487ed079619e41d7818f070e17140ae814907521fc43ef87c90066275c4f289fd066e039407680e713ee271c2c6852a80670dcc45e823b03f2026c31487ed079619e41d7818f070e17140ae814907524a3c3ef87c904be0594019856b113604cc03081510a5627bc0a689d280c315ac1d783ad0eee060c3e187d500c215d42bb8a0080c327fc2b78a068067097c1b981650fbe07e404d86290fda0f2c33c83af031e22f411d8701075a4a3c3e48c7901ee05443bb81830066226c183403384be0dcc0b2809b0c520eb41d781830fbe22f411d838702ba05243e481f9105600cc099858500c227544ed89c501d60a3a030c3a9075a199422f850b05ba27344e789c903c2272a019c09b03f220ac330825f06e61f7c45e823b070e05742e28149034a1c0403083af07520eb44d587c918f2048c0c986ad019a1494332845f0a16071c2738a05141227c4503803306a5071e4ec89d504e614220c7c12f284a04da0c1c1170332063c2ed4151875e0ea41d685fb1446176c0998137029205742c6852b01ca0a3c4f9833713a903de03083af07520eb44f3861913d627bc07b85fb1446176c0998137029205742c689d30a560536072833681ef27bc1d783a9075a0c943bb89e909b617c436b89e3068e274c08b81c71482341c23b84732465026e00580b10866026c3f687e90cf1026e06c858708661f2406e80db0162002c003825f06e605941928c7903f207cc59e809b0ca215ac424870704761c0478686790fd61f6c2b4857b04a600e42f5814d02a209246588cb9196a32245c68cb71976179c16c861701ee060c38e8d068493001c59e87c9064a44dc1248d791b0233946c182df056a17c4753881084930e1490985af049105462f58d111a262eac6498cd71a2e345468c85e70c2e0b4c1ac81831022341c38e9444829b17ac0038b3d007215ac3e4832508ba12cc310913709c205441a4814d09ee12c4235859b0b3a48ea27bc02b168511ae2f583251a0e34e45a38cdd1a6a0b7c1a3835911f2095461b43499a3a34bc69585f106910546310815108d51386058800324260924859848508e248145b2920e88d709cc8f490a51d123d446758cf308d613dc68344b38bd613842d4862f0c26169425884af0966290c1fe8bbc8c5f2f545eb8ba105be204475382b48b5316a45e685f117ad17ae429884f10a236ba2d2cd070b4a0b7c5ef45a98bce17ac5e745a59a0e253c5d188e1056913865d68bb1176a2edc5d985f10c2621441a4445d88ba214430c803909c216942d48d068c3312c425784b319460ff453c45a98be217ac65e44e18c42184c5c8445d998233245ca8cd3199a17c430981c5109e0d26a52881084a715a42b586610cb2034406c80dd01b602c400181f307b60d242c88a97268a1ab4066866508ba067429284e104a6334c66686d519550d262b4856b01a2036406e80db016204d456185830aa21ab4270825319820d246648c9b172a334c64685f1095e184c1a78151109e4cb2129c8510b4a1d146508c8b192a2e3c65e8cbf095e0d3c0a885eb0d12094c8ac847122c516966618ccf193a2e5c6478ccb0bce12c41a781510c424cb2270c0b100064d1427087490e8e35346778d951b222f3c69182730d12054439244e1869212bc2d28d991a7233e413984e08b4b213c3a58ced1b1e348416982b50c2617ac472864c8af702240c981348ad3160492143db87b632c465c874519750f6e2b483db1af515a63a4874b1b150f6e3a38d7c874f1cbc40a87708137026c06c858701a203740fc83a70faa04d4317811f0ad10e9e06c85870af5026e06c858701a20dcc0fc809b07b6212204dc5a50e861f0c06c85870866034406e80b1001631e41b981f904be1c1c11d87010cf21fac04d889b074d026e06880d901ba036c9b883e90a6a026c1afd09d0653006c7ec409b87de02c400182030b52026c33281f128de18641af832923620a2c87a4619a19a1a6483d4329933e0d7c49786191c960ca473c4619851643822d4c7430a5e299489591ab21de356c2d78f068b4b03642c3843301a202c41b981f90af61f5409a85350c5e212411d8f0d238a02c4001866503e2088485285a509ea0f5c22085a9003640322d4c6bd1eb22dbc89b45a5a3be3d649e3887b208e49347f045878c6e0dd411d946a8af7037463c83e9113603440fc83a68a0f4d1492c83d289b748749118471217d10ce068837303f22114416865107b718bc1d3c14702690e160a88b8d04e62e721c0c5a912e10dfe00e8fe686f71af47b843519046068a1a4cd4b194a1d2c6aa432d8ac62b1a193c5c70b7a2e0c40342ed85960bb2086c10d19a90bb605884630cee3bca123c0b10ce213c433d82850996091a12cc2d924d1093e1638432848f038c39f84ef16a61dcc1768795247d088e33986710eba))))) (q (q (q (ReplayFast.packedGroup 6 0x71600880fc835f115c3d941a18a2649820c7c65b0cc214b420083cf09824e6a0c5d403040a4f7a0c3c3d707424d120c1c00301624d12099c0bd026505460eb85a710250536228844c8267156c10241238176075a088cbfd25c503de020945b12e902e6200840303ae195c2b181bf0b5604c204dc91d030d022e7be801b202d022622483b880571b1c248809b08d20fa457a808b01ce00ac9b88563099e02e434d80888173367405c8d5081db1e646a940e78d5209b2044c1ed190a022205ecb210afa2b52045c02b09221b1c388870d011602f2049c5c70cd102368e4931f225501d6835801b1f3d00ae1d6802b0d8e3742015c57d012601d4075809300ea0234015846901ce0404273857d0d8e124459683e90b064ff407b85c3086e110429a83ef076e374c481909f254603b207bc1d708ca189421b409389220fa459685830d8e024c07b84ad0782354421b883b133903de24883e9165a160c046802b01ee040497c858e81ef12441f4809304c62cb429a808d00561b1c07b83e907de04cc091811109ce374c877411187d20fbc74191c51d064eb44978111238104ce8f591c70772240c9518e831c7a4472091d1bf077223fc77a91e50223262c4b18e2481ef12441f48b2d0b0614d41f784690d8e15f422084370b2e17342e181d7099e24ac38688210222410c091905f01ee4182091c12320a636ac834412381ee411a088c44902223ff47fc80f71ffd0446224811100364302088c11101ee1a3a088c01b217503de3c287a91312263c4a992890d9e1a42049c49107d21b1c0498111086e132407b8d5110760e5a088c49107d22cb42c186c70b9a062a07bc49107d211a46b0408d800e10ba015c491011a15f436383e9086e170c2e68b2d0b06075c267870d107a1c4401584010b1e175c68d83ad01ee14d41f785971ba204447ca4115a6ae4222088c0eb1b5635cc8bf40f784662f4c1548164815f081c34a408d805612442eb809b0d8e15f41f493710ac6154408d8469078a132405783970c1618240888125011a1fec3fb871504ba1cf4116408d82220bc41f493710aa2106441e808d0ffe19c4154808907860592046c83d06720a7418c402b813612440468389072a0e4c07b8115022e2a5c19e834b033200ac1f483c509921fec41d81d682370fa49b88563039900ae2488a970d8e15f421b85cd07d22cb40eb84cf12561c443868125047e1fa401581fe81ef124436384f528ce0bf41f48b2d07de14d4057858f097a10042be80f6815f0fa41df80ae811b026c04684910d8e0fa408d84ad077e12f208dc09b011a1244a3382fd165a14d41f483ef09ea15f4057858f01ef03ac1dd890325461014076c8c5109503ae84c80e980363f52057c3e9099202ba073c4910d8e01d49fe84bd015f180c232409b800210ba046c4910bae1b1c08a8117152e0bf40d08f350c1610da045c6c70b762cb2044d359045209a4388407589221ff2033c01d202501860588003000e05945f4866480bb0844109816480b7084410986830cca0aac0b240338542454a015c06700ba00cc3398373117a08ec04d8075011a019c03080330ce60dcc45e870104761b943f886290fbe07e404d89ab0f92097c0b2832518f207cc0978137031e02241ec83e9078a1dcc35187d501ca0e7400a929103b236140c181970956106c015808b015e016c65d40af815e20442f888c8815f26a496e80e9182e1b5c65b408b972e2fcc5c9402b8bd60c9404582df0522235c993931525ba3a644d780af01ce00ac07582b517462e6c5cf85ef102103ae5db8bb30dae2df2015c32501d203ac15a83590056096c9a640eb984e33a436b8ce681cf039c0748a7f056a2a12074c62108f5039e51b82b5146902be0e281cb0c8211ec51e408b815e29140e2808a815f02bc07382731852338436c8cf481cf00ac68686d91869022e5338a8115162a9412a828c80cf00cc1b988bd047618a404d81f900ce039c0c78e490115039e2fd867303f20e1c0b4800d079a039c08d8d2d0b6d0186019867306e622f411d8629013607e43a1806100ce022c1c38169001a0f34073852e811717ec09b8569031e20bc244852880cf17542718587026d01860fc809b0e8601841b988bd0e021fc43ef825f02ca0c940f9805d00ce022c046c1f9013618a463c8373117a08ec1fe83e9031e00cc339825f019a198444d80e728d204ca045c5eb011a03a43a58d2119da364c0458aa081d317ac67c8daf1a722aa4045c2d3011502363a4874705be2a8c6918cef1b2a022e15a81cb04b60d3c640406780ba31e40fc809b006619cc1b988bd047618a4033808b0faa0fa403a818e81170dcc45e823b03f2026c339812f00eb0e1c0b481df0019019e0fc809b0e86018463c87df07b6016c02e80330ce60dcc45e8701047618a4073818f078a076434e88c90e8a333436c8caa80bb00cc1b988bd0e0208ec3f886290fbe026c12f816518f207e42ea84ef0a9a04040f18587064604bc0a380e900ba13540d78197132d0176339805d008e179422f405d832e01d41a6405b86e622f411d87010c321f7c2f580330dca1fc4314809b04be059419281f91986333c6698c9d191e0b641a7808d00ba175491c8587172e07140a381e30ce6097c0b2832501d2329c344808b25d229f412a81af1846016c03340e98d460c746d6841280bb) (ReplayFast.packedGroup 6 0x840814295900e1cfc14a80570a221f1c59f82fc82070ddc08142558b220cda08ac4451d41040e1b48103022a0ae41fd90b50d86106c12a943721550fee1df841b07f62bec12a943721850fee361841b0aba037479193f304aa106432c86510b2220ac6f4897702620ac473d816907f64a1c852828b20d50ae600d810308360f6c7ea825583c64dfc9f980dd0aba1a8400c8ba902e60ae41098253070a051c12a83368947004458e4103820615dc1ed84a2820705b42bb8115211a424c08190890d0a00642bc87310a32066a2bcd0950d8642443d485788aef05b41b4811500363f2c1df801b1f9e3f343d485770af34dfc23393f307de4b644ad8c0b1506258c4ac85970d220e1427a86d50e9915de3618fd08947422439d855d01ba078ca1e8acf042d040ea1b86c30205045633f841b022a08545cc944103fa197c00a837d04324dfc1df82f90f86128c38186ae822b0f6c1dd81148a83006c84c43c581c60f120ecc02b03b10b9625782e4848f036c2a04087848e021a04fc3ab013d0f3e05883ce84ab157412a4575816216aa14dc7390c75052e14d814a8adf0bd4514456b8c464dfa089c113086115a60698c7a84671824119403381c600ca05ec4d7017907462f981d085b3174c16c40bb88a202ea275c73709d51596069867c8ac31b0c68442ef8cfe3b02086c3430219097e12f82ee852b1ce414a423fa14207a600d8fdc83971b0c36091a883731b2c1e541738aba1a8411f81cb05f218d40f4410395ba425205fc60f0e6e1574791937f26ee037405f84a5070a06e40ef92d302620bac08182d106c605ca2aac0e10b82459a0f4c0bb03d110f635e843c8aa31adc33c452d8baa518c085c10b0a59152e06d8fd28a9316bc21ec43d254d14be0588f0c839f00747d0410b816a042c0e7452d839e181c07840f7836a03da295c2891be9149618b8df5008206d470e83431d85144e00e900e8a1700747f043b78e5e0eda284c02528a913de00e8fa489e700747d144e1803a3f4a26dc01d1fd5135600e8fd8899700747cf44c1801e2c7225ec6c50e6a20e448a84bc854313d40c142178e76232c2ae85c909de0cdc5598f3707160ffa019c15f00ae091c01982a1042d12f641c87350d8a2244259c5ff0ff112c6362935487070ac41c144ab803a3f52248c021003a3e4a05ec73b0d920eb405e888507960406058810081230fd40484489804a4732039c0b500e6073a243c01d1ef910fe578909a81eb0a2c27e80f481f300fc36480f9087610fc2e6849e81f300fc24a8291093e03e20e0c38b038111e623c90808907009409989b108f7007425f4477801e03f223ac3ef2861062e76d928524a504ce00e8fd682030404636873b0ba21b241178555031618143ff81330fed10f627a843c848b08847b34111822250fc122447381ba36d2043c0e3010e057c019833f1ad5030606d80c085bb1d841678727292a0b7431a947688d713ec3d540e79d3e31a40738ea288d3006c7dc41418abe0502123c2a10a3a091a232c01f1f71117e00f8fbe88bb352483c42ed8d824fe207fc0ff05d90d8606885e481ff036c07f42cb8e720b2c2b3949116ba0d8207fc567059603fc1b0444d85121d720e8c55f03a110f693b83d6886f06049ba8af884a7072c1d4855d04a64dfa219c4f512e510be1fa81c2885b11145984413888a36da204c01d1f0d101600e8fbe87fb165ca4f84f507090f9600e8fae87b74fc44ef413b92b619b4398813a877f15741df409b81ba026a1b4c73b0313157446580dd06d1027e1008727292a159c16e800d013e18d40c441a7834e1eca164c4fb150d045e068811681831ce416480c0879f000c1f5824b0ac22572176c56705da0d82089c0190a4e044c70f43cd881215e20a0c737075e037447182cf028215943d286790c521fb4a3c43c58e7e1a0c14f925d0f5a132c33343b991fa3022183c015053a0ee20e8c947100e0744165916f11820c1a1e1c2150d5e2ccc46143c181ba25da1dfc73101ba0da449c437781c61cfc2ae83768777006402a43b996a6095c3d643798e6e0de21dbc67b07950e8623a89de870b157473d43598d76475a1a9ca7702f10d3e31988408697007c7de4349804242a219ec62b0bbd0cde5748130864718cc076431d86da05a41ff402d9cee00b44fc43078c1a51e217ec79d1e7a1e9217cc55d01ba0612170c14705d6098a16fc6810a3e4af216ec567026d07360e68b1285b3038477d8b1285a70cfc3c542b5860a09da148c4870a950a3e3d98e1f098a0a362c484168397157400b851b01ae0f5c33884ee8247072c091427381ba15640df8ab284db1cfc071837684c70374969425b8c9e194429642598cea1c4212ac0dd156618d49bf41cb8a1a100c0c18af3079d048e12a84ad0396123c0914255815a19bc33a93d50a1a144c1f584012172075a0c2c185026d08fe070823f09920efc20185a109d903ce00b851b01e5094e0f0851b01ae17f4313935c84930374559423f8bfa180c276406984d6133403480ce84671fd440e834525b508b68d68f632259081656883410451078628d80d709d9077e27984ed0e622f220ecc7370afe2b120e6c67509e102ce2c0842c815b02b42aa8549029a120c1f2843d012602ca056d39b0aaa15240a6843d012602b20e5c4ad012610da0e3c2651c81004e1c8801301f9)) (q (ReplayFast.packedGroup 6 0x3f7a0f1cee90252078a15ec23b1952125c0938be0852f007c7be40898cda0fcc482808880d301a43eb42959fae331c8e740c784aa4732051c23b036a010406380a316be07f2136c01f1fb1098e00f901084ab007c7ed4253803e404a083c1070d6101ae35d91f880d3010c24b823b00d201aa128c01f1fbd08be1f88e6482f30aac3bb4069814e01a40fe417182f20c840b841f78086194c24a945c81ff0b2c07f41478b22051a0f1c493002615d20e9c5b103a5078606e82fe80ef037403b41558b6644fc657815483b30fa456b8d8483a7055497a8c6683030e2c0c041cd875e03746b841cb88ae29b2039c0e100e506061cd82bd0301070627c8a86836702c4001843c832716b454c9375254d042e5c487a280e70ebc6b880730326042a0d7c7310a1e2c7a0d2c3af0a5906562af876105fe0e1c31f410b80860ebc2e981b503a6042c0e64073875e174c0398f12820b1cdc2af810511c5064e02183af0ba6042c78988db09da13c40c8867510c90626207849e80e701cc0ca82d9016e153414841578706055a0c0c297143505ce26682e30dcd01de39b82cf0abe01da0b6c3050b620552049c0170c7223d420580bb03ae024c2ac81e0824713f41fb4087875a018a019c033010d040639382cf08c5038e0bf81fc813b13f404e40cf855a1442050c44703010276145842881070c142ab40658e6a0ca202bc3770aba020c774809d00ae0194897409d8aba020c2f6937107d63c8c24d859102e6075a032c0dd0756052404e80570142048c04180dd06f215741f6805701420da49f983ef00ca020c06e83790aba0fb402b83692326468c8d2810101c60c141fe8c5e80cb0dec0328512817b0c148f14065a52e0074182901080af0ddc041836900ca015c2ae83ed286e1b0c360801d2029019602b81f3083603741d58065017a027612980cf013a2cd205ec05706fe015c0f9806501790276041809d26fd033e06e855d075604c417c824928f60e12032c08301ba0de42ae83ab036a010405a85ed189a0bac168838d06d60d8c05580a300ca122c06740bd80ae106c1b4808301ba0de42ae83ed017a458412982fd02da44e4159801d1f362f047dd416d83122bba05ec08301ba015c1b483790aba0fb40b680bd1f61062617e9297003a2c5a05ec0bd003a0acc7ff416d8d861b0491540bda4f20c1400e900080af0f6c2ae826d0836020c06e83ab00ae00649be800d04a6157404193710d42027417c405788360da404180dd06f215741f680a1020246748cb919b2316015c8cc80bd232a2cec791937f04a2119c0b9891b224102f6411924f0c5a4b941588c4d22420c1405e405786d203742ae80830e6224e402b84ef065a51e40da8ab281431574041937102da197c59d941d002a028417c417389ba06ca0b6c0dd0aba020c9b883eb18e6126c32c8de90b2217b44bb412389b64632080c1cb233e1afc8d2402f8f521b044ad89530e32517c017869081c7467c41191a4817b208c3ec40ad840615ca041c08302461cfc07180ad02e602f42ae81e30312232c0988807060e0f142de8532817b04040418123015a038c015855b06fa02f4117880707aa16f42e381d9052a519c1ab416b8cfe0f2a091c0830246064c0b5816d081241ca0b6c0830056048c06e837902d61574636816d21a2423c85890d3056619720b6c12302d605b47c690868313020c0c981e301ba157459d81891e464fcc558809303ae0cdc1c285171e761f540f7416d8106048c06e855d18da07140c981e321521afc182927925120ac445088d104c609dc0d2828902ae165c9bf816d0c8a00041c4838d26c505ae041819305c203742ae82548247020c091816b0382020c0c98021223d064e2e9804502db35942b5416b82da05ac0e081ae82d707040b58021230d05ae080814902b607040b58021010600ac8c1918910463a4406e855d26e20efc247834f066e34a40c981f724f105ae182816a8383020c2ae80dd05b60624791937f27e60b640e0425583123c8c9bf93f30383197c20c848f04a9043608683fa8203020c0e084a9010600ac26b81008383020c3648e448107020c0e0909c86530eac2a84327a1e60a2c8ef40ad895a02b41938946824702b4143812285c3048c05682db81ba4dc40c4842b26810a1e1f59371091e0e5a10bc01b201505ce39f94bb1bdd02f605e80e30ab608bc40385bd03b20f9ca3381728383020c1944189800600042ae81891e464fcc9bf8675091e15ac2e98255012506be010917682e7101c049416b80424622083c2d50d5d040e8f88286817f10040d7408382da0704041841b05b605cc28c829f02d61eb2041c10303e602fc2ae80dd287a085c2ae943d01ba1cec46585c9066e13bc0f18083020d0ae63428118817f0efc0e0841b02e60ae40e082e1020607cc20d8577217a430c86090ab217e208c159862d217602fc9bf849920ed15de15c81c105c250da24cc467123507061b482b908362bec0e09437213107062ae8499038114ce91c8532820f00540a18107089707bc92f81f082d71cfc465816b08951466071873f0aba201c5d3858927e50b6e0f1830682e703742ae8f2327e64dfc0e086a102e6377431a825305b604c2288d29107f707bc90081f085fb1b0436191f885c3106c3618e5c83834dfc9f980dd0aba1a840b9833704a60b840e081468573) (q (ReplayFast.packedGroup 6 0x12a626a849900ce132c11986c30b5a007424dcc531fc112660af8d7285ef0bdc3cd431f853e00642638685063e112a1e7c0db004d0bde17b85e324b60f3c925431f8716265418f885a838f4b6c0e38d6e84b7096c44483d6892b335467d83d688f30e7c8b84463a3be0d748f14037891a00da185c29906150e7e0ed821b061605921cad0550852416211ac67f1b4500de11a803701510c7e18f8393063e0a641ca415d82ba02a2175c03b00220e8c1758164872f50444e842ff8042405c543909885c30e7c17f41c98a9211e2041c01d1fa6007423180830d0a3f52041c01d08c6020c7ea82e103920e5c7ec89b1097d0e5e0e48fdb00320ea402a8fdd092a3f7c36080211f1602d41cb449580ce3e7c72489811fc218747f1442f9f3602d47c243c9804a3ecc05a8f908107007404182e180ae0722041c01d08c63f540e48067003211ec7ed8f7d1f3e3f941d480b503c63ebc0ad85e1162e020c2d8817d09ea0b845a041e383c61f5a1dfc3ef07910dc6103842e82471aeca6481228483124c1df87d6814f00ac24988f1014e0dc4120448f81b2481a0fbc1bf03ed122e112909a88f302d486d446388c6007401280671fae015c7ed8f9f08f21b241cf84be88f3015c7ed80671f3e2dac7ec439f80860e7a231c01d004a019c7eb80571fb63f947cf84631ef911d6878802b21f1118e27d909685070ec42738439293e0fcc1414439a1ea3f6c1dc91e8872b0e5419d8a9c80cf019c0afc0570265035e28e84310362057c06b873124520d1c6b5442b899e1aba1f6c3ed2399106624281c485073df40e08fe0823b0a7433880b1050619cc00a803d023a11b2207c03d2705102e0c6803d224a372a204c0150552089c0f8440784ca08a46eb83930b3e087a1feca8720310f96012827881af035c28e8546815f20f4057437d9c1a00ac1be43d187564f2a19ac165061e06ee0dd856480cf04cc03384ff07a1019e033833528ad0f6e71590d8876f1b241db43d1866a04cc00a8067237e047c86c87d723b10cd6099833508f61af41d58015279600741cbd4171f5d0d861d181ec866b034400a84d506671f5c23d42e98d7a476a09fc021185902be2598800812720e439a86c5286612f40f8406780ce0ae4057806701261382057c47b0752168c09f847b00ce26c40578113803a1072057c0af056604fc23d801700aa07cc9438289022502be09f806708f626c41d48017279602bc8f591e122720ba4a0b42ff80422d3a174c6bd23c104fe4e88017075251cc01289d1002e04fa142c03f027104fe13c8685027d09e635e91ca827f0ea48e691cb0a920892057c067015e1a1477340af8752019c3428981027e00948e6827923ce47947ed8edb0e3252444a980ae84f3009409f820b239904fe23d83a900ce1a144c09065027e005c2a493cb07c9089605a912c827f00941d480670d0a2604832813f25b2258c8e591dd23b6524438c8fd9015f0fbc057413f804a005c02a8c7e82731b245b640f38076115c09f40d5844a0e8c18781b70ac902ee223880a81271cf406a406780ce035c1d4809328220ba2049c02500ce36b428d8f1f09920ba405d805701261104079912d153e475a079c057239502ee00b82848127146c06b8017017612d409c80930a36015c00b827901e64d141e886710ae20cd2174c06700ae2742142c3a9016904ce0128132846700747f241ad8c624dc20c9c0232141044e00b80d1075202d408940d5853a035411941138d0a005c0d6406783e6005c1d480210226019ca398192835b06b46b7419383e6044c0c982e900ce101c7c6909f002e034490390750d9a2c3a0c9c1f30226019c00b83a928e6064a119c3330509044e11981128327082c593406780ce005c1d491ed213e02d42d1840880cf019c1b0839714421a1400b83a907b64a7c05a8193081e0bfa1edc01714420f6c7c9801f21890e5e0338685002e0ea414e8b27016a168c1fd839709ea288494492a3004a43ac26f436187fa019e00b83a906c2427c05a85a300ce1026898904123b210162238a9e86c30d840f9801700aa0ba451083a9081202d4202840b07b6103e89786cd23bd102e45f82fe880b0ea405a8a21080a505c8f14409802e2884203868503264272203c01d1f310ff601291d6835b15bc2254113886206c4089826503590ba6342801701aa0a740f88d6f0896099417482f507160e4c114827f08da0c7a1fbd1db239611e48ee43f1901e1f1a1f6c02b23cd0f9e8d7802b23650f6e34281928467149c4a581b1178e0ab435582330ee50f0e33f83c2831f015c0c7424b80ae092a0f2c6bd03c905e6341817887ab036429f41738cc205ca04fc2cf013d0f3e02b83ce877f12b421c414b8e4e052a1cbc0d5154d044e1568112870f003c2b4438581aa09fa088c2b302210dde1bb909a832b03740ca43838d7a46f21bec6bd235d0cbe06e832e86f70ea403140778bf201da1bcc01f05010dde00f8f8a86d30eb41b1c6c70cf109e62c8841682af0c142d88e2d02ae09e21abcb730b1a11b21a7c20308e90cde857848521550cb67f684851fcd0ca600d8fae86431a2c85b430780ae10fa17fc043235d0bf638783230e210b6616c91d2857b09b48e54069857a01a2035c6b900d50be647e8cc685d7030c69242e38b5e10f2170cdf707ad0b6e237803085b3007c7f042cb8d72) (ReplayFast.packedGroup 6 0x140e690ac80cb00bc0498065237a004401291cb041a1242049c0670996024c09f806500ce057c273895b24c6380c032865501270194017801101260e0c10683e481270194033815f02ce256c9318093238a491c8f44093a51223444ad9263051609dc17d940d237e314c4d1811280cb019c01786850022001405791af064e477c879809323b213f4231811107ca01948f0861d00aa0ba2088d1df09fa118c5e08d43027a0ac415985350f4e012c8f0409380ce02bc87991df000a46bc34283a901262884832873b096226048ed91e101ba0442049c02f0d0a068402b8005015e46bc8ef806721e60c9c0088473213a2f0493e82b305f6478447184f50a1a118c25d809303960fda057c47b005e04cc02b86850752004403380af1f8e072487a40af8d7a00bc099801100ae0ea405a801d015d059e00284e081ff3f6c2a48fae815f096c7ed4051875e0374a08402f810600160fa80050d920eb46e881f5000a1b2439e815f00ce02bc02884e7026605ac01790ef21fa43ec87b89871f3d00be0fa80050d9204cc028806702be139c24c802f01fe0b8416b40ffa54e165c0b3865506620bfa028c00503ea1a145bf4031804a36a2017c005001300ac099400583ea057c033800500a241940048d73026600bc8798b0d237900be0fa800500ce057c7148009040e35ca004c02f077604ca002c02f00ce07d400280310012057c273813320ca00742988fd4801307d40178005015e00641498009026500c60fa802f000a02bc832815f04e2019c87a91d923d2479c76d924f24c6245ca0691bf00320a4c00491cd004611bc84f8bf9006236d482040af81fe04ca04ac01106c100269f58095015e4eda002c009000902be33f821b03da09a408340058e7a08d4002800b05264c140c780af02c9063e33f821b0c921c8c16a86b0801319fc39e82350d8a20e4004800500160994a198293260a0c4c13d816511821e7c10d87230b0a1ac49b6870c805f1354033802f0932063c1e74207895600747cf89011f5d063e00c84ab003a2dac7cf40518d061cf4362852f251e009a017c06702be00bc342805109ce063c8f091df23b646f44c38fd8831f00bc342806702be139c02881f5040e088c35e831516d6436c87d90f7031e43f2111cd571605081e27391bf1da60e0c8e391c50226063e2958428822747148778d45225501460af802f00a24194089801d0d0a02c433980ff004a14241cb900503823e02089c0ff091101460fa8223005f0c5c0fa80511bea057c033811320ca00bc96c8963040e0a6c8f091dd23be476c0c78fd8840f3e7c87d90f721fa43e40c7c2070e32517a017d1eb23b247a48f28fdb005e479a089c31703ea01446fa815f00ce0adc119818f057a044c141418f831e3e7a119cd57239a08cc7ed40af862602ba18bc0510eb90a6e8328283803a096a132c00500160a6a081c313058a26e2057c6c5015d014600e805100221264033841d020609947d28fab1f361cac2a48fa084cb040c24c8fd9083a096e33692ab1fc21a947d7410381be01440088499007a009472a800d0756109c8028f011fe9014600e805109320a24033841d020644bc7d28f83201a25940be84fd19bd040e20e80510932019c7d78f9f0b5e126a028c1f50932057c0338103056e014400e90651fc23df40e08fd4820707d40338102831f007c87841038a4a2742028c31701be0adc1d582990e7a006412d849500a2063c25283e926e2100c34f8102846747a48f2837123d507d613283db07da01ac0fa829f02be019c0f98283004a0c7c24c848524ba454c15882fb06660d241e6835b21fe43e411990fd04121364638435b80d62c321a4d03d059243c2199c1f5063e1264242925d053e454c34187330eba199c169833f0eb60d24253431f83e607d42558283853e1ccc6b781c725b60c7c203821d10b650e41c4835a83eb09941ed81f4846743fc80f909721dd07d6033815f08260fb4035823303ea139c132828323922a1c825428380ce057c2738283262214d4774847a850740f484b91ba83eb139c14181f5238a47248e3844d06b908ce012801904ca019c11990f10042078c83542338a1608cc20983ed00d609941388c53066616c46dc433380320cca209c2650826057c00883ad0042495484f441382be41048f680670826057c01291cd04ca006401081e3213d104e2739097237d0fb6132802b04e20fb40128af687db0994372806707da009423a43ed87da12cc13286c70056104c0009071092e2742209c2650056104a259c4b304ca00ac28444b384ca00ac00c841287db0994372815f004a0fb2243c067090d12b627d833196620cc495344a9804200747c24487804a13ca21cc01d1ef105d61e9817507ad0bce40782f288271f5c4e843db8022036c07e43498cb2162c40e895684cb135403384cb04ca12a424c823309f6121401380110d8616b467f8931122e44fc24342658826004425483db090a019c0af826509ce2be401291d71c560d22209c26502be019c1ed84e7095208cc36185ad19fe24c448b913f1266411a1edc15f095209c47ba91e9082641045fc8067002210e41ed91cc8827019c0af841321e912a613284aa85ef00441e741cf80ce073a149c67f052608740f7426584e2019c0f98019004a12a40138af700323a1414f92db04ca1ccc013868505ed)))) (q (q (ReplayFast.packedGroup 6 0x18c066933b00f6089c20581430bfa194c22785d88287003c01e818d019a01ec06f80d300c64cec113840b0bfa0dec23b845a819b021c066806301a6037c10585fd099a0dec22d40cd80c6130406f80d311b2099c113840b019a196c32984770bb1035613b81b680c7003c0a180d50a720a0c87381ed0ce6018a0a1c143054611b20a2c00f007a0634153852103ae05141c342a788ae01ec26887b2836f30ac8c7401384ce13040c6803d001e15941ea81b70b7e059432d866102860a9c00942838a72133446c4267831a00f4007807b04ce2362105c03d05c2102a091c05720d9012602483bb22f21124091404980920eec8bc4049a2fa01245b590e882473f0400d9085008600ac8c183ab1a7a43a417a84fb230a0ef41db8905296a4622024c04900ae45fc8be867f002a0af47e09185041645e40918445003642141e8911f050613d406742bda2fa015c8bf820b22f213e415e42f580ae45fc27e825b0a6a3ba4175cff121090ba627c826a85c30e4c1c4800f08120e8c15480b10a8504ee22281bc803b007409d42df803a16e204ec01d01390b5e00e839482ab00740aa42d5803a0ff2044c01d01110b2e00e82f8838300740e042c9803a312a161c01d09010af600e842c856f00749224115803a0452159c01d150d0a9600e949e853b0074214429b803a39320e1c01d03850a4e00e8a14852300745b74285803a0f1a141c01d185d09ee00e8bc084f30074a42426b803a2cc2132c01d250d097e00e92a684b70074988424f803a4a22124c01d249d090600e84228473007420f4235803a1092119c01d0de5088e00e86f0843f007493c403189ea3c7c1f782890e9200c210dc01d1e61083600e8964840f00741dc40cf802a033a08ec01d0591037e06f8011007a063414e811d03de11b40f882f507460c440b7838483f719843e188c283eb23ec6d983ea83c31ccc0f041eb858e51020f0c29f16cd061e55e882f030d073e00e86f528bd05765ba815d1f1d072600e86f6838f469c02d41bd803a4e4a0d7c1a7069e2ea20cac01d25b1063e00e895a831333640b5c01d0cd9059e154813e82bb0fcc1fa90ba80ef01dc0ca402f80ae00ba057c05706ed017e161930500ba0aec1278b6701de0b1c8b4805f015d04be03b8140815f04bc09b944d05e202ba09fd27f234e059416091a700ba07fa091d17f01e712148bc409381b22d22035c73b04dd007600e80930d6e03cc0358da90f12006c5a7406b803a03cc0358483012600ac091413d8056120c091d17b00d203e600d909a80d70074035802b06b100760499065003a03e461680e7003e09e200ec6bd003a45f2089c239283a0dba02dc0110d064bfc02d809481f3006c049401d803a024a079c01f0125038682d805720c502de02b893c8127001404940a781ba06ba049c41d01260b2c01582811fad024e20e8fc100d20b2a01ac1c7007e0ce401a831903f601f60de817e80cf1cf40818e6d16ce0ce402e40658556017201fcdb10212097c96d403190c235ba017cb1b21150086a119190802714a41c3400991c6157c0f08273049206d4a3c400588f60014099802f0022015410684aa800b0084017803f0022001400491c1004a15148e74009804200bc0028011004a01f48e74005800a1adc0328021075a37440028021001201aa002c013004200bc08989d1004201941d6907d02ce004c0108005005e00441d680670cda259448288d50062024c012928b23ae0c141124093a1fa47546c691ea802700840178133002612aa048c3ad0d060d8a018c051005d0016002806709950016010802f002200140f9803108f501f601f8391268100c601f8493204e090477483e90a9e438c24f80a700f900164e880650042001401780f901221a0c2fb8093004200bc3648489006212b2049c021005e0a1428440918ba213aa002c065005e07cc008812305120214002801d0042019434185f7005e01ac00883ad2512234413b8b17079100164e8802100ca1a0c017803f0022019c0f9800519a207c40f682ab043e0e3413582eb00fa114c04885d301c213ac0c44005804200bc0498005050a0246079813e800b00bc00880210126019434185f703e6048c15283a3016e04fc20c8005012103ce0178021075a50442428488816f1cb401f8453257a17a416f85230ece105c148813d01e6031456b815d016d024e01780110126008207fd141090a44ea010c0ff00ce13dc01081c9002203fc033818f02d6073a0e4c18f004203fc03381c90d7a007408a8fa08043063c07f80190d7a015c1d580650d06019c010801d085e15247d341c980ce10e20d0c9671231063e07f848682d7083425440ff81fe13520acc683054a08740f5413f800a0dfa07fc02f02660074008805700ca1a0c35e8dfd027e2dac07f8fd4827f015c7ed413d86d62faa091c72d0d0607c422587bd0f35044600c832e8123485c7f6920b01224852057c2f503d5020e14584850a060ef495d89070b2e224c46a815880cb00140338065026602bc0418013022643ba057c13300ca00140418013015e044c8e240af80ca0444002808300ce04cc009805709ce00ac0578113823e0712057c28b00ae02bc16b91bf027a2f046a187a70f020ac429a804b238d0446002813300ae01948da91b106fa350c29a8ee921c902be8e491c5024646fa049c021004a) (q (ReplayFast.packedGroup 6 0x3f62014cba90422084c06881a70faa100c001824b0162036406d8389059a469c594840d01a635dc114813506e607c429a856305120abc21083d7088205340a8802908d20a4410b402981b641fc86990b10586431a005c07b018e000c32f800701fe012c0058389071a08a40848143046e01f2005c04b01fe01ec06380030cbe00fc04091cf000601ec07f804b018e00fc040909b0016089401f87610006031c07f804b0102036c03d80b1235a446c7eb903d23aa05f404e91d300520884084806503e100a65d7887d00a600a401640818006197c0038201024e038c04b403f81ba012c0dd86e5018e000c32f80d101b2036c058803f013208c40408165013e069c5d4818103ea1f5405cc0b90c9e212406586150ff6078c36583cb0e82148c3b940cb8302000c06c809f01ba036c05882ab068a1fec3a081e30371026612180cb04220422040c22b009606ec06380030cbe02c41188165190a080c0fc809901f60204155872d0c2a05e49cc85230f4e042c147846103ee1082085c72d0456012c06380d101ba000c3b5857502521e94410810b0e320e04119410b80f6000c32f91ce8103034406e80b10006141c040865b099205d207dc0030162321410180c7021603ec17181ac821701ec001865f018e02c46428203055607c4110802d239d026600180b1190a07e4101822b009606ec37280c70cb21984407828f08c2106c04c80fb0556147c30a877281f7000c32f807b01fe031c06d80b1035a06540b589632556473c38c89f90dde00b434981a307de12bc110861f030611f40f884f511da0a2406a825b1bda2704085830101f5042e10688d501b609dc8d640998ca23b9c2a9810a809703fc372807b018e000c32f80b1000e0584206805b0cca0bcc0958079023e0b3c6e0805d06860a9c04086510aa6012c085408181a203740588003082e141a03cc0b10cca000c00381a7175209f4201805d0686020403c84590132046a095c0b10cca016c0638003000e1d8408f8ba9040201740ea812b06864dc404084590749047e03d80c701ba000c32f80d10162047c0d682e3246a48c45829113013a48ca0d6c07b0006197c06c80db1f52456489e8bc5013a456a0b0c0030cbe050e84d8097815a4282030c061059a034c09a856303ae025c935411f800e04e40b040ff80f6031c5d4820301fe0fbc0d38af081ff27e4001865f03d101ee22a83d9028603fc034807a81ff031c0a180ff07b206b4001865f0366110408f81cb0162000c127818f11a225b415a828903e208842ca82508397000c32f8f2c837702c4001839b072608a466841b381b203740588003000e0f4c1eb8ad7051906b607f8ee0828703fc06380dd028606b4131816f04a506b613680dd04aa050c2d981b3018d050e06c912f01b2037407f845f018e000c058801f086e3ed207fc0ff023e06b40a180c704da034400f80070d920e3c22080030cbe02c47f18fdd1f3e14f404e825b032a063c7f084f512c625b49d98183077e3f7a0d6c143035a06ec6b48454837703fc063800301620b8c06c834a835b03fc06380d9035a05bc1a541ad818e06b40b780d908c906b6063811f0006197c06c852f02de007c7a28fb7013a3eea08fc01f0a9503fe06380b11dce050c22a80b10006007c1718fd8818f06b406c80db01ba031c07f80030cbe001c08f91ff23f60cb434691fd036e006c19b411f835a036c06e80c7090a047c90541ad81b60374063801f0659050e06e8254818f050c08f848501ba031a0a1c0dd237e03ac0dd81cb0fa646ec0d6800301b2037432f840d057e027c05892ff03ea059464282ab03e20e9c6eb8f4b02861dca0e5c7d32376000c06c809f0cbe356c29d91c1238e3f5404e91c50036016c206909883771f4c8dd800701ba0364001865f01d606de24989b103b106b600180d9013e197c0f980d1035a44342ee9225013a488a0d6c16b01a20364149868d14c243748a6809d06550636897910d20a24454913418b85560e9a0c3c635035906060d38401080602c40018d9f030d02b60d380ad175105860588003000e114c2f4828f054e2b5c2618161118d05ce224818a82df16bc0d9415980461a2a0a2c01b2149050e27a825e8277483482691fb2412186c09d41198422141207bc6e707d2134407b40df8562099206ad20f24220a7490640d387120db435a40cd80820f52013c1590e660c4423c8026818b006408c81110c7a08546b78c85040a2b4415781cb0e52030e6af86ae810f063c4ac873b05721a1400c811109ae47dc8f790f923ea0a2c5b884332635018e2d9806280f7008c1bb406f927a00ba031c56112320c14142401381b60602007c00f01a606342078062801f021c031800f018a004c327862b0c4e159403788d9261e07c466882610b4501be009862b0aca18942e780d300c6037c0c6803d044e0c6c0b78c4c8027165c0438063000a037c007806f11b2089c03d85c50bf60e1c5b98e1f05e20a2415680b5002606d41d182fb04c22ca4233917d230a030c48c88d1134a0352061d129047101ee03788d900c601ec06180c5010e13042ec81d706ae0a8c18781bb074501be031807b0186031404384c1001e17f4987806f0bb21024668833480f70314043818d007a003c03d85fd028a116a062c063031a00f400780c502e601ea031c4c101be063401e800f01a6) (ReplayFast.packedGroup 6 0x31c82180bb23b501460288067806e0a5a028c0510271017e736830d02061cec15d805f00ce05946f7823122d100de0128037093a048a01bc4490112007c13c802516c63f7401b8138811302247e9409385ae415a03bd1df1fb230248794037842a3a8c01b4013802601da039c11f242501be7eb801b0915018e012812280270ebc08280b5002501360128b63006f19fc32f8105042a086401180af00ae0afc037809300e6013401b8106809b197c0088809004602bc0318057020a0afc10c941d005e01bc0498015033a0c94000821528821a1c8ba87291aea029433084cf02420dd446187c30eda0aac19d804c8127197c0088001288250742ac854d025a075c0a982ef101245d405240738126197c0828001042a19fca0e821900e64fd433a8731020e45d46ba843a80e7197c27a801100e5024e32f8015004602bc031801100ae0afc037806d037e0f0427a8073803e0acc7be404d80e6007c1f083df169a2a4464f8d3f009a2b82039c01f00e60f746a78bef1a022a54571884d06aa083a039cb5b1ab232cc573804d153501be26286590cb6104439482ee80db03dc06c86590ca20f02031d441059a197c0088015000208641388073036a069407d80630bda03dc0a385931185018e27486cb04dd00ce0a78d3b225d003e00790f0805f08c411b816480431a141d980c4803b015c7eb91cf059246ea009c141039a01da001c01d00060854751800980ae0ddc00d81391fad000e002811100ae00841d7801d278600148c480030066002405b802e801300742aa80a70e62004c0eb8721075e4f0c06b8683000606d4020848d0012054c05586b128d208f410e82d1012500ce0298005075e02dc05780cb22ee1a0c002873100ae448c8ae85b300c613d41da401d8066014c00e8036806700dc01980d70d06000c3988141027e0ecc0e38393055603443ba879b0a2a07c43b6800100da02bc02b8023045a006c8018f8118ea3ecc0aa900680db08ec654827302fe04b42ef84b8806f04443a18057028646ea019c0d70d061cc40888057094600cc09f83b307260aac09780d10eea4e643cd929505a607c406680010132165c01b80650222053496880ae80cb3d0490d403781ae128c019813f05561cc41c98683025e03449cc92950eea0ecc169879b03e2000404c859709ea015c1da82a5045e472a019c111000a015c01084a3000a014c2aa80d7075e457405b9085160203c2009c5590b9612e2001c73100660744009868303c2034c14f82c50f5a025c03280030cce038c302833f00da075c0b2873101a6001402b83c5097204b401b806e80071cc401981d103c200148be829f0f5a0bec341809702220bdc06982c50026015c1d793c32312000c08d8057003e45ea032c60d0ab203f2001c3cf05ee034c341830b00ca000c0b28db104d21ac420884c30ca6354c389414d80ae46ea014c0570051050e00f802a81af1a0c1d980d68273008c05741378612095a003c0070ee504d622481bc8263133c394412b8ca64d42070c249122e015c26b8b85088e40c463180e08103020433f8215020e2f740fd9426825319843e140818cfe02046af8bdd1185049e22482ca823f3fac8fe82072209046e7e28f7b1f5a05547ce410f87520064006402789ea4fd2001c003004d033e00180ce80bf000c02f401d80060072085c00302ad03fe001817081fb000c1b240fb80060d4a07bc003030903d600181de81e7000c32540e38006129a06ec00302c5036e0018a5481b3000c55940d380064972068c003247d032e00194108193000c71540c780061f5a061c00317a502e6001947a8163000c098409f800604da04ec003021d0036001800c8133000c0bb409780061cc428787750b0a13ba040c213018501f627c82a480f7000c07e4079892603da035c0030389019610e839e80c31a0c0c540598716034a02ac6c900d5014e002917c8097000c13f403f800636d201ac059048100b60018041268100ae7f081111fa9002e80491d8800f07540ff8b8b03f9000e0028003001641ba001c0050016001c01f8003072245f40b7804a800700140058f43007e002c00180050069000e02580050016001c015803f00060154058802d044204240f891811bce40dc8c1820305123b6c4fc888b07de0a84946402d809600140058007007e000c02a90372302001400580070056460c002803f001602c40018edb005a39dc4458203088207bc1eb828921ae379a025c00500163d0a01fc005001603ca003c04b001612148bc803f000e00d60b7917c800f00d4025803f0016379c24291790162001c02980c902724af48c1918909ea3da45d74053890a45e481b817d049e223c450816d2312093407a9184806b012c00580db289600d2025c025006900fe01a8025001603648914035801600a6002917a8017031c01480030016037432f89091fb602b45b8801b1ede427a014c00b00f603748e6400b80f6002c01491d100f600a401a8069087d00d6014807b0da200a403d80c702de472a014c0c701a2000c00381a71752092c20187d5042608440148061018e103403c812a8053000c06c809f01ba197c0638ba9042607d406881a70faa060400580db0162001c014805d007e3dbc01a80b8807f002c01f804b00a600ac85140538d1a4272025c0d920e900fe00d800b01b22aec0158faf0d1a))) (q (ReplayFast.packedGroup 6 0x3a8c09c4001800600240338009004200041d986850fa50026010800100ae00248e5813d1fad0026010800107661a1439d814d088609ac026928280070ebc065800880030024010927f001a08ec00084b90cea00ac095803e80030ebc0658021047632a4751813f001a0004001855910c6049401f866f0cea4f9c086804f003a2f0c154809c803b1274010823b000232a443185591d4600fc337800d0cea4f9c02784f5025a14d41d780cb00d2015c01d84670046007424e802119520ac400083af016a032c0348057003e05ac10f8905011a190c58b803280472c1c09d816b121a0f8a006c023006e000401083af001a009402a8027008e08ec036882d0c562c54a3c867527e9015600080370046009402a805f004208040fe813f05520ebc006804700c606641fd85df0cde18a442f4063813a045c09084e528f2036c329803a80ab008401283af0002003401b823b00be011a012c49d00062e1c01b802300022c740ad83af0196008409f91a707fe02c405c80f7044e0aa40cb834c804712740018b87000200841d78625004a003458e921902b6180409f8227069a0aa40114025875e0004006803709c60e7400184e90c4a008402a805f0bbe011c32d8601195208ec91682b1025a0494054885d08ce018c070802480c7127400180370b2e05ac96188a3120a01cc03b818c80bf0004013405580420ebc000800d006e3a8c0138046806f00dc010403f8042044c0d540018042000401bc069001100060088001004200247518ca9047605fc416885f0cea028c09681bf27ea51e425c402b8042080433a825906462c52013c3af016a0022011c021004632a40044023893a000c01f802103ba3a8c33886850cde0b9c157834515a20c24158828900ae009c05787ff0ba2008c0ac802b04ca4822015c0570136235400d82751fd1009e010849d000600fc0ee83af03ce003475186710d0a009c33f866f05ce0abc1a1834105622b441448d5300be00ac727870d09a650ac03f824f11a209d401b402b88ce00ac25c853500a900ae23380570b2e0c7421a80fd0a6a00aa01fc49d00060b9c157834100420ecc01f867500c6131408494151c020bf2031c03f0cea00841d980630cbe10547008b1501da218c31480f480c7008415882890022359c11d830704ca12740018037a35600dc810904f040e3dfa02fc05704ca483c88191fb0a06035201fc49d000600841d982e705620a241d7867906d200fc00880191ace076c11d86fd020e01942cb806327ea13d4040805f049e4b0c468827500e5020602b802501260adc0a64063893a0ac402b806280cb1274010836900ae12e4031c53500c6017c02ac16b121a0f8c011815c807f00841b4849d00060ecc17382af06822b44158828900ae0ebc32f81ed1c0200fc25c93e70a6a218c2ac804f17864d4438984670942032c02a816b049e243446883e304ea007c5854055893a00841b4805700c5013e010941501661c4c2618a5c807f0ebc006802106d20ecc027819b1b3e3cec27180b1007e17b419e404f80421274001865f05ce0abc1a081ed1c020ebc006836907660ac4568828900ae009c6a980550e264d4432d84d3009e48642ef930b00be018e132813a80bf1274001824f11a209d40398471015d015624e8003004e197c2cb83af00420da41d9805708ce013c32d85c10942032c02a824f258623448978073017a09da02ac05700a9013e24e8003004e197c2cb83af001a00841b483b300ae48642ef80a302d203f429a804f00ab009409d81a10469013e02b802b82d64b0c4868065045e0f8a013c6510ab22eea001c0210e620244001402580ae48c491a9233246e063c14d87a9100a256429a80270e990086027802b0f9e2d4c12e8021004a0152026c4f50b2e4f9a015c021003e017c027802b00420134a208fc2809f017c010804f16c5017e012802080ab2d8c010404f8056015c24e805500521cdc262865f002a017c46183c3009e16249fa405f8e6e20343df8bba809f230c027841080ab008409c849d02220ebc065802b004201348d580372071013e10a867f0856230a014c2150cfe020408c866b05ce041c01481290e5100ee05480ab007648b2014c10702621aca010c0290056004ca2082b100ae4744014802b009e127402b805523961cec01082ed2375013e02b91d523a23b6401c802b0052135c8eb867f042a07f416682c10cbe13141158095002a46ec81e90f10566112410483030a020b940de402b80ae00ac02f8111009e47448e791d3031e254c002917b002647543d481cf0d22080c1f78109048a1eca02fc02b00ae0ebc02f816b019624148dd903d08920a5202fc02b00be018c057805723760e848e5819f02f613d4159903c80c700ac02b91d080bf00ac02b91d10056015c1248c7d23ae013c8e7909b1be6015c84d801323aa208c1a8808f04450146158827a807f036425c831d0c8d00ae015801300c500ae044816b24e600641d78023005647dc85380cb018e412416d91e0805700fc04480230032001402883af0056460c85180cb016a031c822913523ba10148fc808700be46ca015c24918fa063c4a9816b121a0064088871900561a4404b87a908de477c06390a480571c641f783f50f66110473b82210212080ca2f802a812f11fc1f1408980a21f4a01fc051238247bc0c98019007e) (q (ReplayFast.packedGroup 6 0x197c6fc400b800a002400780030002001c005807d1bf20fcc32f8fc080170b64004c0110006123c00680090002001c0058013049205ac1068189113e4aac2b688d509ea005400d8fe11fa63ebc011810b1fc9005600e90a4802700240008007031213ec03a400b8016000c0008007079e03bc61d818880230034004800706be0454045400d800601ec1d58071001200041af868d065200ea005c0051f8200145b480098012000c06480c7000e014c81f865f23b6049c7ec40098002000c064802d00121a348164009822a001a001c00b0022001400480028017004400a8003000e0084005800d001e00941f78013026a407a009c003002a0044010800b001a003c01283ef0002086c003400d8002001c00f82df1f3d002e000800721fa047482440098d0e00047e09037006600aa001c0150002001c008800321ee047482140038022001c000816b0006086c6fc8f73001d000e003816b120a3e7c80f8449198d00060008007076200148bf8003236200248f48fdb0016005487a84e7001a0b248f2400d80a25102005c001000a45fc00680011fb6001c165800b08864762005c0011fb6031c86a400980023f6c86a8001000a45fc00491e50cbe00448208215036243d410c941d000e3a8c01791e70eda0cec1a38221019a05cc8984009800200240359041000e049c7ed400980023f6c00383f9000a45fc8ec8009208234ec4828013213e007c00780e70015004e000884a801300047ed800522fe016c20690d48007000400383b1000a45fc00180e5018247ac0f582c703c247947ed81ff23d2139c1018da4800f0004004800522fe46fc00c8007001b197c8f240078002002400391eb001a005c007400d80020024002917f002646fa003c0010d0e0024002917f237e00348f48017000e003a00bc00100120952006c001031e254c0048fdb000a45fc8df81af00550026006800f00121f4a006c001001200348de806b1faa009c343801b2132010c03c81b6801b002400291790756003484c82bf0d1a05ac89582930082165c57281b5018603fc079400d81d200263428027001200341bc800e8013009c00c800d001e0214004801f007d002600483a900320214006800f003e00f2006c00d0032001417580c7005a45f4346911e801b2ea401b8213001a005c01a82c7048e012a006c6870062001e5d481a7001a1f54109840100520374925805d05564b6c30a80070842061c2b180b08063043c00c80311fc200e48ef804505c644da022c041028900e606381448063004c018937108ce2ea410181a707de00641ec80390386063c0e48fe31dfe254c34b87af008a011c12f804923c2031c84140498c222e142cc84b706cd011e00c84f509b2387c21e828723c1011612792a308ce096c9d684f521fa387c0d48441170a4782018c535008e01140c7825b0402254c01880de808f14d40d3840108063f842b181d700320ea412d84f51c3e11448ef801b0d1a429405a9136808b14d45d482130406069c200840307de00640e1825b1fc613d427e85631c3e43f40eb860b022e420c154802e8027043c00c81a70802100c16782dd005252542b3809f0082123c31a8012802f2ea41098203034e0fbc343801707e246d40e191b7059e1d840a594950ace1e8c39a8eee802f2ea410981a70d0e0114925800d0faa037402e805b00c240e48dc80ad01420f9a006c00d002d011600c83a905ba00a467b8016807f3e2c0638fd8807b3e2c05a8fae8077032c0389074806f2ea4109821100322ca409b825d0be9009e01391c1047e00641d480b5018e44cc8ed8f2d006d00d616382990095009e0138035000a45e201ac027077604cc8364027898a009c8e18fd5042a3a8c2a040278076131401381eb2355009e138877b0dca085432f821903fa005400890ef207603ac017803d04420cec1a38027019a44ac0be8035237a008c8e4808d03a500d62d78447006900f6000821503fa0864017865f002240ec00a90ef28820ac4335876d05120ce41a184e704ea03344698537225500ee26282151b82471a01bc68d001d00ce02491808057007c007c0010056472c8e6800f2376006434283a905c601ba007c001000a45ec01591cb239a0ec422180370732474c0f285ad23ae39a4000814923a60ec48e691ad0066003c01e8082806f000401591cb088600148bd91cd16d605ac87889050362085414a402b806e46ec035903d005600ec34182b309ea13ec06790f0805700048e6803f008e00ac22e8045008f0eb402380cb0065011e1908047009a011c27c806b05a9013600d806b03823e02023c1452009003e019800f22590116022810e807f00048e6803723763f5c01f8047075a46b4106816b0036229446a89052556426c085804323ae34f458490f108d6473a023c03f000a07848bd403f800200fc8e991cd1fae13e4174825f0882165c2d8801b23ae258484d403f806e46ea01dc001239900de7eb802b01f100ce00091cd237640f40e091d2805700640634029a92237043ea8100804f00a4a204025842a07f41f4917505dd008e1d6907c804308546e0401d8d06033a00bc6850a4e033a009c017094a075c290819102ce045a006c68508122ea405f805d0b6a01642b182cd013d002600c82e28007000487a80ef22fd00060af81230026008400082151d460c1c0008021042a) (ReplayFast.packedGroup 1 0x4800f000a2d8c004800f003e0034001800b0012003c0008007054a086c27a8f9f03620ab42188117068e01742068280801b000c004800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39238 : (runProg 6 (evenMask 217) (s39238,get4 s39238 0) p39238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39238 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3157,(R Z6847 u68 68),(R u65 Z20 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4580,Z7691,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1845,Z5417,Z1845,Z1845⟩,⟨(R u112 Z2378 112),Z6036,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z298,Z3393,Z7080,Z298⟩,⟨(R Z1302 u81 81),Z4846,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2002,Z5579,Z2002,Z2002⟩,⟨(R u113 Z2556 113),Z6226,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,Z3635,Z7238,Z497⟩,⟨Z1478,Z5067,Z1478,Z1478⟩,⟨Z2154,Z5711,Z2154,Z2154⟩,⟨Z2822,(R (R Z6488 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z678,Z3832,(R (R Z7572 u21 21) u85 85),Z678⟩,⟨(R u32 Z1636 32),Z5214,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2269 112),Z5829,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3009,(R Z6722 u68 68),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3211,Z6906,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1095,Z4754,Z7742,Z1095⟩,⟨(R (R Z1894 u5 5) u33 33),Z5440,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u48 Z2410 48),Z6090,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z346,Z3446,(R (R Z7112 u21 21) u85 85),Z346⟩,⟨Z1343,Z4886,Z1343,Z1343⟩,⟨Z2025,Z5610,Z2025,Z2025⟩,⟨Z2669,Z6328,Z2669,Z2669⟩⟩,⟨⟨(R u75 Z544 75),Z3675,Z7413,(R u75 Z544 75)⟩,⟨(R Z1517 u85 85),Z5104,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2177,Z5735,Z2177,Z2177⟩,⟨Z2872,Z6546,Z2872,Z2872⟩⟩,⟨⟨Z721,Z3868,Z7609,Z721⟩,⟨(R u96 Z1655 96),Z5253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2306,Z5862,Z2306,Z2306⟩,⟨(R Z3049 u115 115),(R Z6754 u68 68),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3258,(R (R Z6975 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R Z1196 u85 85),Z4779,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R u48 Z2460 48),Z6148,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z379,Z3510,Z7135,Z379⟩,⟨(R u75 Z1394 75),Z4932,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2058 112),Z5635,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2693 49),Z6440,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z591,Z3719,Z7437,Z591⟩,⟨(R u96 Z1556 96),Z5143,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2210,Z5757,Z2210,Z2210⟩,⟨Z2942,Z6602,Z2942,Z2942⟩⟩,⟨⟨Z774,Z3885,(R (R Z7646 u21 21) u85 85),Z774⟩,⟨Z1750,Z5280,Z1750,Z1750⟩,⟨Z2328,Z5951,Z2328,Z2328⟩,⟨Z3092,(R (R (R Z6806 u21 21) u68 68) u85 85),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z282,Z3324,Z7020,Z282⟩,⟨(R u96 Z1235 96),Z4807,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1974 u118 118),Z5503,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u112 Z2481 112),Z6193,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3575,Z7196,(R u65 Z450 65)⟩,⟨(R u32 Z1430 32),Z5013,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5677,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z6464 u21 21) u85 85),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z651,Z3771,Z7461,Z651⟩,⟨(R u32 Z1582 32),Z5176,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2232,Z5799,Z2232,Z2232⟩,⟨Z2985,Z6664,Z2985,Z2985⟩⟩,⟨⟨(R u82 Z926 82),Z4236,(R (R Z7665 u21 21) u85 85),(R u82 Z926 82)⟩,⟨(R u3 Z1783 3),Z5312,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2346,(R Z5990 u68 68),Z2346,Z2346⟩,⟨Z3135,(R (R (R Z6826 u21 21) u68 68) u85 85),Z3135,Z3135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u54 Z3166 54),(R Z6857 u68 68),(R u65 Z30 65)⟩,⟨Z1008,Z4660,Z7697,Z1008⟩,⟨Z1852,Z5427,Z1852,Z1852⟩,⟨(R u112 Z2388 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z308,Z3399,Z7097,Z308⟩,⟨Z1307,Z4855,Z1307,Z1307⟩,⟨Z2009,Z5590,Z2009,Z2009⟩,⟨Z2645,Z6300,Z2645,Z2645⟩⟩,⟨⟨Z502,Z3644,Z7242,Z502⟩,⟨(R Z1490 u21 21),Z5071,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2159,Z5720,Z2159,Z2159⟩,⟨Z2829,Z6494,Z2829,Z2829⟩⟩,⟨⟨Z695,Z3850,(R (R Z7577 u21 21) u85 85),Z695⟩,⟨(R u96 Z1643 96),Z5230,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2279 112),Z5834,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6735 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3225,Z6914,(R u3 Z147 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4760,Z7753,(R (R Z1145 u85 85) u118 118)⟩,⟨Z1900,Z5451,Z1900,Z1900⟩,⟨(R u112 Z2430 112),Z6104,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3452,(R (R Z7117 u21 21) u85 85),(R Z351 u67 67)⟩,⟨(R u82 Z1350 82),Z4901,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2029,Z5621,Z2029,Z2029⟩,⟨Z2673,Z6344,Z2673,Z2673⟩⟩,⟨⟨(R u75 Z551 75),Z3686,(R (R Z7423 u21 21) u85 85),(R u75 Z551 75)⟩,⟨(R u32 Z1521 32),Z5116,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2183,Z5742,Z2183,Z2183⟩,⟨(R Z2890 u118 118),Z6558,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z739,Z3873,Z7629,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5259,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3054,(R Z6758 u68 68),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z247,Z3262,(R (R Z6980 u21 21) u85 85),Z247⟩,⟨(R u32 Z1203 32),Z4783,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u54 Z1943 54),Z5476,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u48 Z2466 48),Z6160,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z401 u68 68),Z3528,Z7149,(R Z401 u68 68)⟩,⟨Z1401,Z4953,Z1401,Z1401⟩,⟨(R u112 Z2067 112),Z5644,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2724 113),(R (R Z6449 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z618,Z3741,Z7445,Z618⟩,⟨(R u96 Z1560 96),Z5147,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2217,Z5770,Z2217,Z2217⟩,⟨Z2962,Z6614,Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4084,(R (R Z7651 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5287,Z1756,Z1756⟩,⟨Z2333,(R Z5958 u68 68),Z2333,Z2333⟩,⟨Z3105,(R Z6810 u68 68),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z286,Z3335,Z7034,Z286⟩,⟨(R u96 Z1242 96),Z4811,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1980,Z5537,Z1980,Z1980⟩,⟨(R u112 Z2485 112),Z6200,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z472,Z3591,(R (R Z7215 u21 21) u85 85),Z472⟩,⟨(R u96 Z1444 96),Z5053,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2121,Z5685,Z2121,Z2121⟩,⟨Z2795,(R (R Z6468 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z659,Z3794,Z7466,Z659⟩,⟨(R u96 Z1602 96),Z5184,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2236,Z5807,Z2236,Z2236⟩,⟨Z2989,Z6692,Z2989,Z2989⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4444,(R (R Z7670 u21 21) u85 85),(R u82 (R Z930 u81 81) 82)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5362,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2350 48),(R Z6000 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3143,(R Z6830 u68 68),Z3143,Z3143⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3181,(R Z6862 u68 68),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1016 82),Z4720,Z7703,(R u82 Z1016 82)⟩,⟨(R Z1866 u68 68),Z5432,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2402 48),Z6062,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z320,Z3418,Z7104,Z320⟩,⟨(R Z1333 u18 18),Z4860,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2015,Z5597,Z2015,Z2015⟩,⟨(R (R Z2649 u50 50) u51 51),Z6306,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z507,Z3656,Z7255,Z507⟩,⟨Z1504,Z5089,Z1504,Z1504⟩,⟨Z2166,Z5725,Z2166,Z2166⟩,⟨(R Z2836 u115 115),Z6512,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z704,Z3858,Z7588,Z704⟩,⟨(R u96 Z1647 96),Z5242,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2286 112),Z5845,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3031,(R Z6739 u68 68),Z3031,Z3031⟩⟩⟩,⟨⟨⟨Z158,Z3233,Z6937,Z158⟩,⟨Z1180,Z4769,Z7770,Z1180⟩,⟨Z1907,Z5459,Z1907,Z1907⟩,⟨(R u112 Z2434 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z356,Z3458,Z7124,Z356⟩,⟨Z1360,Z4910,Z1360,Z1360⟩,⟨(R u48 Z2038 48),Z5625,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2677 u115 115),(R (R Z6404 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z3701,(R (R Z7427 u21 21) u85 85),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1532 32),Z5126,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2187,Z5746,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z6572,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z748,Z3877,(R (R Z7636 u21 21) u85 85),Z748⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨Z2314,Z5870,Z2314,Z2314⟩,⟨Z3073,(R Z6783 u68 68),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z267,(R u48 (R u32 Z3283 32) 48),Z6993,Z267⟩,⟨(R u32 Z1212 32),Z4792,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1955,Z5484,Z1955,Z1955⟩,⟨(R u112 Z2473 112),Z6175,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3559,Z7168,(R u75 (R u65 Z434 65) 75)⟩,⟨Z1408,Z4986,Z1408,Z1408⟩,⟨(R u112 Z2074 112),Z5649,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u54 Z2742 54),(R (R Z6454 u21 21) u85 85),(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z634,Z3760,Z7451,Z634⟩,⟨(R u32 Z1574 32),Z5158,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u75 Z2224 75),Z5779,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6628,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4124,(R (R Z7656 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1760,Z5298,Z1760,Z1760⟩,⟨Z2338,(R Z5964 u68 68),Z2338,Z2338⟩,⟨Z3121,(R Z6817 u68 68),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z290,Z3352,Z7050,Z290⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨Z1990,Z5543,Z1990,Z1990⟩,⟨(R u113 Z2508 113),Z6207,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3615,(R (R Z7229 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5059,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2134,Z5692,Z2134,Z2134⟩,⟨(R Z2808 u51 51),(R (R Z6477 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z666,Z3818,Z7477,Z666⟩,⟨(R u96 Z1606 96),Z5189,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2248 48),Z5813,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2994,Z6706,Z2994,Z2994⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4488,(R (R Z7675 u21 21) u85 85),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1821,Z5377,Z1821,Z1821⟩,⟨(R u48 Z2360 48),(R Z6018 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3147,(R Z6835 u68 68),Z3147,Z3147⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3203,Z6892,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1024,Z4734,Z7715,Z1024⟩,⟨(R Z1870 u68 68),Z5436,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2406 48),Z6072,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z336,Z3436,(R (R Z7108 u21 21) u85 85),Z336⟩,⟨(R u82 Z1338 82),Z4875,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2020,Z5604,Z2020,Z2020⟩,⟨Z2665,Z6316,Z2665,Z2665⟩⟩,⟨⟨Z511,Z3666,Z7282,Z511⟩,⟨(R Z1513 u85 85),Z5097,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2170,Z5730,Z2170,Z2170⟩,⟨(R u54 Z2841 54),Z6536,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z716,Z3862,Z7594,Z716⟩,⟨(R u96 Z1651 96),Z5247,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2300,Z5850,Z2300,Z2300⟩,⟨Z3038,(R Z6747 u68 68),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3248,(R (R Z6971 u21 21) u85 85),(R Z167 u2 2)⟩,⟨Z1192,Z4774,Z7781,Z1192⟩,⟨Z1919,Z5464,Z1919,Z1919⟩,⟨(R u48 Z2456 48),Z6136,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z366,Z3464,Z7129,Z366⟩,⟨(R Z1385 u11 11),Z4924,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2045 48),Z5629,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z6422,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z565,Z3708,(R (R Z7432 u21 21) u85 85),Z565⟩,⟨(R u96 Z1546 96),Z5139,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2192,Z5750,Z2192,Z2192⟩,⟨(R u113 Z2934 113),Z6590,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 Z763 75),Z3881,(R (R Z7642 u21 21) u85 85),(R u75 Z763 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5267,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2318,Z5887,Z2318,Z2318⟩,⟨Z3080,(R Z6789 u68 68),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R u112 (R u96 Z3309 96) 112),Z7007,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z4802,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1968,Z5492,Z1968,Z1968⟩,⟨(R u112 Z2477 112),(R (R Z6186 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3564,Z7189,(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1420 32),Z5001,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2084,Z5658,Z2084,Z2084⟩,⟨(R u54 Z2750 54),(R (R Z6459 u21 21) u85 85),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z646,Z3764,Z7455,Z646⟩,⟨(R u32 Z1578 32),Z5164,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u75 Z2228 75),Z5790,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2978,Z6644,Z2978,Z2978⟩⟩,⟨⟨(R u82 Z922 82),Z4152,(R (R Z7660 u21 21) u85 85),(R u82 Z922 82)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨Z2342,(R (R (R Z5981 u21 21) u68 68) u85 85),Z2342,Z2342⟩,⟨(R Z3131 u57 57),(R (R (R Z6821 u21 21) u68 68) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z294,Z3372,Z7073,Z294⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4834,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1996,Z5557,Z1996,Z1996⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6218,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z489,Z3619,(R (R Z7234 u21 21) u85 85),Z489⟩,⟨(R u96 Z1458 96),Z5063,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2144,Z5705,Z2144,Z2144⟩,⟨Z2815,(R (R Z6482 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z670,Z3824,(R (R Z7568 u21 21) u85 85),Z670⟩,⟨(R u32 Z1628 32),Z5208,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2255 48),Z5818,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z2998,(R Z6714 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z967,Z4536,(R (R Z7684 u21 21) u85 85),Z967⟩,⟨Z1834,Z5389,Z1834,Z1834⟩,⟨(R u48 Z2364 48),(R Z6028 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3153,(R Z6842 u68 68),Z3153,Z3153⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z6848 u68 68),(R u65 Z21 65)⟩,⟨Z989,Z4620,Z7693,Z989⟩,⟨Z1846,Z5418,Z1846,Z1846⟩,⟨(R u112 Z2385 112),Z6044,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z299,Z3394,Z7081,Z299⟩,⟨(R Z1304 u81 81),Z4848,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2004,Z5582,Z2004,Z2004⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6228,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z498,Z3637,Z7239,Z498⟩,⟨Z1482,Z5068,Z1482,Z1482⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨Z2823,(R (R Z6489 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z679,Z3842,(R (R Z7574 u21 21) u85 85),Z679⟩,⟨(R u32 Z1638 32),Z5217,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2273 112),Z5830,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3018,(R Z6723 u68 68),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3222,Z6909,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1116 u18 18) u21 21),Z4755,Z7745,(R (R Z1116 u18 18) u21 21)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5441,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u48 Z2411 48),Z6092,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3447,(R (R Z7114 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R u82 Z1347 82),Z4887,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2026,Z5613,Z2026,Z2026⟩,⟨Z2670,Z6336,Z2670,Z2670⟩⟩,⟨⟨(R u75 Z545 75),Z3679,Z7414,(R u75 Z545 75)⟩,⟨(R Z1518 u85 85),Z5106,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2179,Z5736,Z2179,Z2179⟩,⟨Z2873,Z6548,Z2873,Z2873⟩⟩,⟨⟨Z723,Z3869,Z7610,Z723⟩,⟨(R u96 Z1656 96),Z5256,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2307,Z5863,Z2307,Z2307⟩,⟨(R Z3050 u115 115),(R Z6755 u68 68),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3259,(R (R Z6976 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R Z1198 u85 85),Z4780,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u54 Z1930 54),Z5470,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u48 Z2461 48),Z6154,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z382,Z3512,Z7136,Z382⟩,⟨Z1397,Z4934,Z1397,Z1397⟩,⟨(R u112 Z2061 112),Z5636,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2698 49),Z6444,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u75 Z594 75),Z3733,Z7438,(R u75 Z594 75)⟩,⟨(R u96 Z1557 96),Z5144,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2211 u11 11),Z5759,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2946,Z6604,Z2946,Z2946⟩⟩,⟨⟨Z777,Z3886,(R (R Z7648 u21 21) u85 85),Z777⟩,⟨Z1751,Z5281,Z1751,Z1751⟩,⟨Z2329,(R Z5954 u68 68),Z2329,Z2329⟩,⟨Z3101,(R Z6807 u68 68),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z283,Z3328,Z7021,Z283⟩,⟨(R u96 Z1236 96),Z4808,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1975 u118 118),Z5505,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u112 Z2482 112),Z6194,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3578,Z7198,(R u65 Z452 65)⟩,⟨(R u32 Z1431 32),Z5015,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2110,Z5679,Z2110,Z2110⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z6465 u21 21) u85 85),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z652,Z3773,Z7462,Z652⟩,⟨(R u96 Z1599 96),Z5178,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u75 Z2233 75),Z5800,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z2986,Z6668,Z2986,Z2986⟩⟩,⟨⟨(R u82 Z927 82),Z4320,(R (R Z7666 u21 21) u85 85),(R u82 Z927 82)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5314,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2347,(R Z5992 u68 68),Z2347,Z2347⟩,⟨Z3137,(R (R (R Z6827 u21 21) u68 68) u85 85),Z3137,Z3137⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u54 Z3167 54),(R Z6859 u68 68),(R u65 Z32 65)⟩,⟨(R Z1010 u18 18),Z4664,Z7698,(R Z1010 u18 18)⟩,⟨Z1856,Z5429,Z1856,Z1856⟩,⟨(R u112 Z2389 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z309,Z3412,Z7098,Z309⟩,⟨Z1317,Z4856,Z1317,Z1317⟩,⟨Z2010,Z5591,Z2010,Z2010⟩,⟨Z2646,(R (R Z6301 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z503,Z3647,Z7245,Z503⟩,⟨Z1498,Z5072,Z1498,Z1498⟩,⟨Z2162,Z5721,Z2162,Z2162⟩,⟨Z2833,Z6502,Z2833,Z2833⟩⟩,⟨⟨Z697,Z3852,Z7578,Z697⟩,⟨(R u96 Z1644 96),Z5236,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2280 112),Z5835,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6736 u21 21) u68 68) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3226,Z6916,(R u3 Z148 3)⟩,⟨Z1148,Z4761,Z7765,Z1148⟩,⟨Z1901,Z5453,Z1901,Z1901⟩,⟨(R u112 Z2431 112),Z6110,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3454,Z7118,(R Z352 u67 67)⟩,⟨(R u82 Z1351 82),Z4903,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2030,Z5622,Z2030,Z2030⟩,⟨Z2674,Z6348,Z2674,Z2674⟩⟩,⟨⟨(R u75 Z554 75),Z3688,(R (R Z7424 u21 21) u85 85),(R u75 Z554 75)⟩,⟨(R u32 Z1522 32),Z5120,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2184,Z5743,Z2184,Z2184⟩,⟨(R Z2892 u118 118),Z6560,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z740,Z3874,(R (R Z7633 u21 21) u85 85),Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5260,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2311,Z5867,Z2311,Z2311⟩,⟨Z3055,(R Z6761 u68 68),Z3055,Z3055⟩⟩⟩,⟨⟨⟨Z261,Z3264,(R (R Z6981 u21 21) u85 85),Z261⟩,⟨(R u32 Z1206 32),Z4784,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1946,Z5478,Z1946,Z1946⟩,⟨(R u48 Z2467 48),Z6162,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z403,Z3536,Z7151,Z403⟩,⟨(R u75 Z1402 75),Z4959,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2070 112),Z5645,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z6450 u21 21) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z621,Z3756,Z7446,Z621⟩,⟨(R u96 Z1561 96),Z5148,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2218,Z5771,Z2218,Z2218⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4088,(R (R Z7652 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1757,Z5288,Z1757,Z1757⟩,⟨Z2334,(R Z5960 u68 68),Z2334,Z2334⟩,⟨Z3108,(R Z6812 u68 68),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z287,Z3337,(R (R Z7041 u21 21) u85 85),Z287⟩,⟨(R u96 Z1244 96),Z4814,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1981,Z5538,Z1981,Z1981⟩,⟨(R u112 Z2487 112),Z6202,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z475,Z3596,Z7224,Z475⟩,⟨(R u96 Z1445 96),Z5056,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2130,Z5688,Z2130,Z2130⟩,⟨Z2796,(R (R Z6469 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z660,Z3799,Z7468,Z660⟩,⟨(R u96 Z1603 96),Z5185,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨Z2990,Z6698,Z2990,Z2990⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4456,(R (R Z7671 u21 21) u85 85),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5368,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2351 48),(R Z6006 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3144,(R Z6831 u68 68),Z3144,Z3144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3190,(R Z6868 u68 68),(R u65 Z68 65)⟩,⟨(R u82 Z1017 82),Z4724,Z7709,(R u82 Z1017 82)⟩,⟨(R Z1867 u68 68),Z5433,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2403 48),Z6063,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z328,Z3420,Z7105,Z328⟩,⟨(R u82 Z1335 82),Z4861,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2016,Z5600,Z2016,Z2016⟩,⟨(R (R Z2650 u50 50) u51 51),Z6312,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z508,Z3660,Z7257,Z508⟩,⟨Z1505,Z5091,Z1505,Z1505⟩,⟨Z2167,Z5727,Z2167,Z2167⟩,⟨(R Z2838 u115 115),Z6524,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z705,Z3859,Z7589,Z705⟩,⟨(R u96 Z1648 96),Z5243,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2287 112),Z5847,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3032,(R Z6740 u68 68),Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z159,Z3234,Z6939,Z159⟩,⟨Z1181,Z4771,Z7773,Z1181⟩,⟨Z1911,Z5460,Z1911,Z1911⟩,⟨(R u112 Z2435 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z357,Z3460,Z7125,Z357⟩,⟨Z1375,Z4913,Z1375,Z1375⟩,⟨(R u48 Z2039 48),Z5626,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2678 u115 115),Z6410,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z3703,(R (R Z7428 u21 21) u85 85),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1533 32),Z5127,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2188,Z5747,Z2188,Z2188⟩,⟨(R u113 Z2928 113),Z6578,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z749 u11 11),Z3878,(R (R Z7639 u21 21) u85 85),(R Z749 u11 11)⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨Z2315,Z5871,Z2315,Z2315⟩,⟨Z3075,(R Z6784 u68 68),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R u48 (R u32 Z3284 32) 48),Z6999,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z4796,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z5487,Z1957,Z1957⟩,⟨(R u112 Z2474 112),Z6182,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3560,Z7169,(R u65 Z437 65)⟩,⟨(R u32 Z1414 32),Z4989,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2076 112),Z5650,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u54 Z2743 54),(R (R Z6456 u21 21) u85 85),(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3761,Z7452,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5160,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u75 Z2225 75),Z5785,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6630,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4140,(R (R Z7657 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1761,Z5303,Z1761,Z1761⟩,⟨Z2339,(R Z5972 u68 68),Z2339,Z2339⟩,⟨Z3125,(R (R (R Z6818 u21 21) u68 68) u85 85),Z3125,Z3125⟩⟩⟩,⟨⟨⟨Z291,Z3353,Z7069,Z291⟩,⟨Z1255,Z4826,Z1255,Z1255⟩,⟨Z1992,Z5547,Z1992,Z1992⟩,⟨(R u113 Z2509 113),Z6208,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3616,(R (R Z7230 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5060,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2135,Z5700,Z2135,Z2135⟩,⟨(R Z2809 u51 51),(R (R Z6478 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z667,Z3820,Z7483,Z667⟩,⟨(R u96 Z1607 96),Z5192,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2249 48),Z5814,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2995,Z6708,Z2995,Z2995⟩⟩,⟨⟨Z936,Z4508,(R (R Z7676 u21 21) u85 85),Z936⟩,⟨Z1822,Z5383,Z1822,Z1822⟩,⟨(R u48 Z2361 48),(R Z6020 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3150,(R Z6836 u68 68),Z3150,Z3150⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z3205 u118 118),Z6895,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u82 Z1028 82),Z4741,Z7733,(R u82 Z1028 82)⟩,⟨Z1871,Z5437,Z1871,Z1871⟩,⟨(R u48 Z2407 48),Z6074,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z340,Z3437,(R (R Z7109 u21 21) u85 85),Z340⟩,⟨Z1340,Z4877,Z1340,Z1340⟩,⟨Z2021,Z5605,Z2021,Z2021⟩,⟨Z2666,Z6319,Z2666,Z2666⟩⟩,⟨⟨(R u75 Z539 75),Z3668,Z7287,(R u75 Z539 75)⟩,⟨(R Z1514 u85 85),Z5100,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2171,Z5731,Z2171,Z2171⟩,⟨(R u54 Z2853 54),Z6540,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z718,Z3863,Z7595,Z718⟩,⟨(R u96 Z1652 96),Z5249,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2302,Z5852,Z2302,Z2302⟩,⟨Z3044,(R Z6749 u68 68),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3251,(R (R Z6972 u21 21) u85 85),(R u65 Z221 65)⟩,⟨Z1193,Z4775,Z7800,Z1193⟩,⟨Z1920,Z5466,Z1920,Z1920⟩,⟨(R u48 Z2457 48),Z6138,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z375,Z3465,Z7131,Z375⟩,⟨Z1388,Z4926,Z1388,Z1388⟩,⟨(R u48 Z2047 48),Z5630,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z6434,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨(R Z587 u11 11),Z3710,Z7434,(R Z587 u11 11)⟩,⟨(R u96 Z1547 96),Z5140,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2200,Z5751,Z2200,Z2200⟩,⟨(R u113 Z2936 113),Z6596,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z764,Z3882,(R (R Z7643 u21 21) u85 85),Z764⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5272,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2319,Z5914,Z2319,Z2319⟩,⟨Z3081,(R Z6790 u68 68),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z276,(R u112 (R u96 Z3310 96) 112),Z7008,Z276⟩,⟨(R u32 Z1221 32),Z4803,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1971 u118 118),Z5499,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u112 Z2478 112),(R (R Z6188 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3566,(R (R Z7190 u21 21) u85 85),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u32 Z1424 32),Z5005,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5659,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u54 Z2754 54),(R (R Z6460 u21 21) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z647,Z3765,Z7458,Z647⟩,⟨(R u32 Z1579 32),Z5166,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2229,Z5792,Z2229,Z2229⟩,⟨Z2979,Z6648,Z2979,Z2979⟩⟩,⟨⟨(R u82 Z923 82),Z4164,(R (R Z7661 u21 21) u85 85),(R u82 Z923 82)⟩,⟨Z1770,Z5308,Z1770,Z1770⟩,⟨Z2343,(R (R (R Z5982 u21 21) u68 68) u85 85),Z2343,Z2343⟩,⟨Z3132,(R (R (R Z6822 u21 21) u68 68) u85 85),Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z295,Z3375,Z7074,Z295⟩,⟨Z1281,Z4835,Z1281,Z1281⟩,⟨Z1998,Z5561,Z1998,Z1998⟩,⟨(R u113 Z2550 113),Z6221,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z492,Z3620,(R (R Z7235 u21 21) u85 85),Z492⟩,⟨Z1466,Z5064,Z1466,Z1466⟩,⟨Z2145,Z5706,Z2145,Z2145⟩,⟨Z2816,(R (R Z6484 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨Z671,Z3829,(R (R Z7569 u21 21) u85 85),Z671⟩,⟨(R u32 Z1629 32),Z5209,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2259 48),Z5820,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z2999,(R Z6718 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4540,Z7688,(R (R Z984 u81 81) u115 115)⟩,⟨Z1840,Z5408,Z1840,Z1840⟩,⟨(R u112 Z2375 112),Z6030,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3154,(R Z6844 u68 68),Z3154,Z3154⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z3163 54),(R Z6853 u68 68),(R u65 Z23 65)⟩,⟨Z996,Z4624,Z7694,Z996⟩,⟨Z1847,Z5422,Z1847,Z1847⟩,⟨(R u112 Z2386 112),Z6050,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z300,Z3395,(R (R Z7095 u21 21) u85 85),Z300⟩,⟨(R Z1305 u81 81),Z4851,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2006,Z5583,Z2006,Z2006⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6232,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z500,Z3639,Z7240,Z500⟩,⟨Z1485,Z5069,Z1485,Z1485⟩,⟨Z2157,Z5713,Z2157,Z2157⟩,⟨Z2827,(R (R Z6490 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z692,Z3847,(R (R Z7575 u21 21) u85 85),Z692⟩,⟨(R u32 Z1640 32),Z5221,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2274 112),Z5832,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6731 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3223,Z6910,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u82 Z1133 82),Z4757,Z7746,(R u82 Z1133 82)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5442,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2428 112),Z6100,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3449,(R (R Z7115 u21 21) u85 85),(R Z348 u67 67)⟩,⟨(R u82 Z1348 82),Z4898,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2027,Z5614,Z2027,Z2027⟩,⟨Z2671,Z6338,Z2671,Z2671⟩⟩,⟨⟨(R u75 Z548 75),Z3680,Z7415,(R u75 Z548 75)⟩,⟨Z1519,Z5107,Z1519,Z1519⟩,⟨Z2180,Z5738,Z2180,Z2180⟩,⟨Z2876,Z6556,Z2876,Z2876⟩⟩,⟨⟨Z724,Z3870,Z7611,Z724⟩,⟨(R u96 Z1657 96),Z5257,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2308,Z5864,Z2308,Z2308⟩,⟨(R Z3051 u115 115),(R Z6756 u68 68),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3260,(R (R Z6978 u21 21) u85 85),(R u65 Z238 65)⟩,⟨Z1199,Z4781,Z1199,Z1199⟩,⟨Z1931,Z5473,Z1931,Z1931⟩,⟨(R u48 Z2462 48),Z6156,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z383,Z3514,Z7137,Z383⟩,⟨(R u75 Z1398 75),Z4935,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2064 112),Z5641,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2718 113),Z6446,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u75 Z595 75),Z3735,Z7440,(R u75 Z595 75)⟩,⟨(R u96 Z1558 96),Z5145,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2212 u11 11),Z5764,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2958,Z6606,Z2958,Z2958⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4052,(R (R Z7649 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1753,Z5283,Z1753,Z1753⟩,⟨Z2331,(R Z5955 u68 68),Z2331,Z2331⟩,⟨Z3103,(R Z6808 u68 68),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z284,Z3331,Z7023,Z284⟩,⟨(R u96 Z1238 96),Z4809,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1976 u118 118),Z5506,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u112 Z2483 112),Z6196,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z459,Z3579,Z7199,Z459⟩,⟨(R u32 Z1432 32),Z5028,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2115,Z5682,Z2115,Z2115⟩,⟨Z2787,(R (R Z6466 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z654,Z3774,Z7464,Z654⟩,⟨(R u96 Z1600 96),Z5179,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u75 Z2234 75),Z5801,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2987,Z6670,Z2987,Z2987⟩⟩,⟨⟨(R u82 Z928 82),Z4428,(R (R Z7667 u21 21) u85 85),(R u82 Z928 82)⟩,⟨Z1796,Z5323,Z1796,Z1796⟩,⟨Z2348,(R Z5994 u68 68),Z2348,Z2348⟩,⟨Z3139,(R (R (R Z6828 u21 21) u68 68) u85 85),Z3139,Z3139⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R u54 Z3175 54),(R Z6860 u68 68),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1014,Z4668,Z7699,Z1014⟩,⟨Z1858,Z5430,Z1858,Z1858⟩,⟨(R u112 Z2390 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z310,Z3415,Z7101,Z310⟩,⟨(R Z1328 u18 18),Z4858,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2013,Z5595,Z2013,Z2013⟩,⟨Z2647,(R (R Z6302 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z504,Z3649,Z7249,Z504⟩,⟨Z1499,Z5077,Z1499,Z1499⟩,⟨Z2164,Z5722,Z2164,Z2164⟩,⟨(R Z2834 u115 115),Z6506,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z702,Z3854,Z7580,Z702⟩,⟨(R u96 Z1645 96),Z5239,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2281 112),Z5837,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3026,(R Z6737 u68 68),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3228,(R (R Z6934 u21 21) u85 85),(R u3 Z149 3)⟩,⟨Z1167,Z4763,Z7768,Z1167⟩,⟨Z1905,Z5454,Z1905,Z1905⟩,⟨(R u112 Z2432 112),Z6112,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z353,Z3455,Z7119,Z353⟩,⟨(R u82 Z1353 82),Z4904,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2032 48),Z5623,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2675 u115 115),(R (R Z6401 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z3697,(R (R Z7425 u21 21) u85 85),(R u75 Z557 75)⟩,⟨(R u32 Z1523 32),Z5122,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2185,Z5744,Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u11 11),Z3875,(R (R Z7634 u21 21) u85 85),(R Z746 u11 11)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2312,Z5868,Z2312,Z2312⟩,⟨Z3056,(R Z6780 u68 68),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z262,(R u48 (R u32 Z3274 32) 48),Z6983,Z262⟩,⟨(R u32 Z1209 32),Z4786,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1951,Z5480,Z1951,Z1951⟩,⟨(R u48 Z2471 48),Z6164,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z404 u68 68),Z3553,Z7155,(R Z404 u68 68)⟩,⟨(R u75 Z1403 75),Z4969,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2071 112),Z5647,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u54 Z2736 54),(R (R Z6452 u21 21) u85 85),(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z622,Z3758,Z7447,Z622⟩,⟨Z1570,Z5149,Z1570,Z1570⟩,⟨(R u75 Z2219 75),Z5772,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6620,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4096,(R (R Z7653 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1758,Z5293,Z1758,Z1758⟩,⟨Z2335,(R Z5962 u68 68),Z2335,Z2335⟩,⟨Z3109,(R Z6815 u68 68),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z288,Z3339,Z7046,Z288⟩,⟨(R u96 Z1245 96),Z4817,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1988,Z5540,Z1988,Z1988⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6204,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z478,Z3613,(R (R Z7227 u21 21) u85 85),Z478⟩,⟨(R u96 Z1446 96),Z5057,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2131,Z5690,Z2131,Z2131⟩,⟨Z2797,(R (R Z6470 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z663,Z3810,Z7470,Z663⟩,⟨(R u96 Z1604 96),Z5186,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2243 48),Z5811,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2991,Z6702,Z2991,Z2991⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4460,(R (R Z7672 u21 21) u85 85),(R u82 (R Z932 u81 81) 82)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5369,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2352 48),(R Z6008 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3145,(R Z6832 u68 68),Z3145,Z3145⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3191,(R Z6880 u68 68),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1019 82),Z4732,Z7712,(R u82 Z1019 82)⟩,⟨(R Z1868 u68 68),Z5434,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u48 Z2404 48),Z6064,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z334,Z3433,Z7106,Z334⟩,⟨Z1336,Z4862,Z1336,Z1336⟩,⟨Z2018,Z5601,Z2018,Z2018⟩,⟨(R (R Z2651 u50 50) u51 51),Z6314,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z509,Z3661,Z7279,Z509⟩,⟨Z1508,Z5092,Z1508,Z1508⟩,⟨Z2168,Z5728,Z2168,Z2168⟩,⟨(R Z2839 u115 115),Z6528,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z706,Z3860,Z7591,Z706⟩,⟨(R u96 Z1649 96),Z5244,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2292,Z5848,Z2292,Z2292⟩,⟨Z3035,(R Z6742 u68 68),Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z160,Z3235,Z6943,Z160⟩,⟨Z1184,Z4772,Z7774,Z1184⟩,⟨Z1912,Z5461,Z1912,Z1912⟩,⟨(R u112 Z2436 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z359,Z3462,Z7127,Z359⟩,⟨(R Z1381 u11 11),Z4916,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2041 48),Z5627,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2679 u115 115),Z6414,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3704,(R (R Z7430 u21 21) u85 85),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1534 32),Z5137,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2189,Z5748,Z2189,Z2189⟩,⟨(R u113 Z2930 113),Z6580,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z761 75),Z3879,(R (R Z7640 u21 21) u85 85),(R u75 Z761 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5265,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2316,Z5872,Z2316,Z2316⟩,⟨Z3077,(R Z6786 u68 68),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R u112 (R u96 Z3300 96) 112),Z7003,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z4799,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z5490,Z1959,Z1959⟩,⟨(R u112 Z2475 112),Z6184,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u65 Z440 65),Z3561,Z7170,(R u65 Z440 65)⟩,⟨(R u32 Z1418 32),Z4992,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2079,Z5652,Z2079,Z2079⟩,⟨(R u54 Z2748 54),(R (R Z6457 u21 21) u85 85),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3762,Z7453,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5161,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2226,Z5786,Z2226,Z2226⟩,⟨Z2973,Z6632,Z2973,Z2973⟩⟩,⟨⟨(R u82 Z920 82),Z4144,(R (R Z7658 u21 21) u85 85),(R u82 Z920 82)⟩,⟨Z1762,Z5304,Z1762,Z1762⟩,⟨Z2340,(R Z5978 u68 68),Z2340,Z2340⟩,⟨(R Z3127 u57 57),(R (R (R Z6819 u21 21) u68 68) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨Z292,Z3355,(R (R Z7070 u21 21) u85 85),Z292⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4828,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1993,Z5550,Z1993,Z1993⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3617,(R (R Z7231 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5061,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2136,Z5702,Z2136,Z2136⟩,⟨(R Z2810 u51 51),(R (R Z6480 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z668,Z3821,Z7484,Z668⟩,⟨(R u96 Z1608 96),Z5197,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2253 48),Z5815,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2996,Z6710,Z2996,Z2996⟩⟩,⟨⟨Z941,Z4512,(R (R Z7682 u21 21) u85 85),Z941⟩,⟨Z1828,Z5386,Z1828,Z1828⟩,⟨(R u48 Z2362 48),(R Z6024 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3151,(R Z6839 u68 68),Z3151,Z3151⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z3208 u118 118),Z6902,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u82 Z1030 82),Z4748,Z7738,(R u82 Z1030 82)⟩,⟨Z1873,Z5438,Z1873,Z1873⟩,⟨(R u48 Z2408 48),Z6076,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z341,Z3439,(R (R Z7110 u21 21) u85 85),Z341⟩,⟨(R u82 Z1341 82),Z4878,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2022,Z5606,Z2022,Z2022⟩,⟨Z2667,Z6320,Z2667,Z2667⟩⟩,⟨⟨(R u75 Z541 75),Z3670,Z7290,(R u75 Z541 75)⟩,⟨Z1515,Z5101,Z1515,Z1515⟩,⟨Z2172,Z5733,Z2172,Z2172⟩,⟨Z2859,Z6541,Z2859,Z2859⟩⟩,⟨⟨Z719,Z3864,Z7596,Z719⟩,⟨(R u96 Z1653 96),Z5250,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2304,Z5853,Z2304,Z2304⟩,⟨(R Z3046 u115 115),(R Z6751 u68 68),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3252,(R (R Z6973 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1194,Z4776,Z7812,Z1194⟩,⟨Z1922,Z5467,Z1922,Z1922⟩,⟨(R u48 Z2458 48),Z6140,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z377,Z3467,Z7133,Z377⟩,⟨(R u75 Z1389 75),Z4927,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2048 48),Z5633,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z6436,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨(R Z588 u11 11),Z3713,Z7435,(R Z588 u11 11)⟩,⟨(R u96 Z1548 96),Z5141,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2203,Z5752,Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z6598,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 Z767 75),Z3883,(R (R Z7644 u21 21) u85 85),(R u75 Z767 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5273,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2326,Z5922,Z2326,Z2326⟩,⟨Z3082,(R Z6791 u68 68),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z277,Z3318,Z7016,Z277⟩,⟨(R u96 Z1229 96),Z4805,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,Z5501,Z1972,Z1972⟩,⟨(R u112 Z2479 112),Z6190,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3569,Z7192,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1425 32),Z5007,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5661,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z6461 u21 21) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z648,Z3767,Z7459,Z648⟩,⟨(R u32 Z1580 32),Z5167,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u75 Z2230 75),Z5794,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2983,Z6652,Z2983,Z2983⟩⟩,⟨⟨(R u82 Z924 82),Z4172,(R (R Z7663 u21 21) u85 85),(R u82 Z924 82)⟩,⟨(R u3 Z1772 3),Z5309,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2344,(R (R (R Z5984 u21 21) u68 68) u85 85),Z2344,Z2344⟩,⟨Z3133,(R (R (R Z6823 u21 21) u68 68) u85 85),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z296,Z3378,Z7075,Z296⟩,⟨Z1283,Z4836,Z1283,Z1283⟩,⟨Z1999,Z5562,Z1999,Z1999⟩,⟨(R u113 Z2551 113),Z6222,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z495,Z3632,(R (R Z7236 u21 21) u85 85),Z495⟩,⟨Z1472,Z5065,Z1472,Z1472⟩,⟨Z2146,Z5707,Z2146,Z2146⟩,⟨Z2817,(R (R Z6485 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z676,Z3830,(R (R Z7570 u21 21) u85 85),Z676⟩,⟨(R u32 Z1631 32),Z5211,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2260 48),Z5821,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3005,(R (R (R Z6719 u21 21) u68 68) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4548,Z7689,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1843,Z5409,Z1843,Z1843⟩,⟨(R u112 Z2376 112),Z6032,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3155,(R Z6845 u68 68),Z3155,Z3155⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3165,(R Z6855 u68 68),(R u65 Z28 65)⟩,⟨Z999,Z4652,Z7696,Z999⟩,⟨Z1850,Z5423,Z1850,Z1850⟩,⟨(R u112 Z2387 112),Z6052,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3397,Z7096,(R u3 Z305 3)⟩,⟨(R Z1306 u81 81),Z4854,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2007,Z5586,Z2007,Z2007⟩,⟨Z2628,Z6298,Z2628,Z2628⟩⟩,⟨⟨Z501,Z3641,Z7241,Z501⟩,⟨Z1489,Z5070,Z1489,Z1489⟩,⟨Z2158,Z5715,Z2158,Z2158⟩,⟨Z2828,(R (R Z6492 u21 21) u85 85),Z2828,Z2828⟩⟩,⟨⟨Z694,Z3848,(R (R Z7576 u21 21) u85 85),Z694⟩,⟨(R u32 Z1642 32),Z5224,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2275 112),Z5833,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6733 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3224,Z6911,(R u3 Z146 3)⟩,⟨(R u82 Z1138 82),Z4758,Z7747,(R u82 Z1138 82)⟩,⟨Z1899,Z5446,Z1899,Z1899⟩,⟨(R u112 Z2429 112),Z6102,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3451,(R (R Z7116 u21 21) u85 85),(R Z349 u67 67)⟩,⟨Z1349,Z4900,Z1349,Z1349⟩,⟨Z2028,Z5615,Z2028,Z2028⟩,⟨Z2672,Z6340,Z2672,Z2672⟩⟩,⟨⟨(R u75 Z550 75),Z3684,Z7416,(R u75 Z550 75)⟩,⟨(R u32 Z1520 32),Z5110,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2182,Z5739,Z2182,Z2182⟩,⟨(R Z2887 u118 118),Z6557,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z738,Z3871,Z7614,Z738⟩,⟨(R u96 Z1658 96),Z5258,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2309,Z5865,Z2309,Z2309⟩,⟨Z3052,(R Z6757 u68 68),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3261,(R (R Z6979 u21 21) u85 85),(R Z244 u85 85)⟩,⟨Z1201,Z4782,Z1201,Z1201⟩,⟨(R u54 Z1934 54),Z5474,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u48 Z2463 48),Z6158,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z400 u68 68),Z3515,Z7148,(R Z400 u68 68)⟩,⟨(R u75 Z1400 75),Z4942,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2065 112),Z5643,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2719 113),Z6448,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z617 u68 68),Z3739,Z7444,(R Z617 u68 68)⟩,⟨(R u96 Z1559 96),Z5146,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2214 u11 11),Z5767,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2959,Z6608,Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4080,(R (R Z7650 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1754,Z5284,Z1754,Z1754⟩,⟨Z2332,(R Z5956 u68 68),Z2332,Z2332⟩,⟨Z3104,(R Z6809 u68 68),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z285,Z3333,Z7024,Z285⟩,⟨(R u96 Z1241 96),Z4810,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨(R u112 Z2484 112),Z6198,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z471,Z3589,Z7200,Z471⟩,⟨(R u96 Z1440 96),Z5030,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2116,Z5683,Z2116,Z2116⟩,⟨Z2789,(R (R Z6467 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z658,Z3793,Z7465,Z658⟩,⟨(R u96 Z1601 96),Z5183,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u75 Z2235 75),Z5803,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z2988,Z6672,Z2988,Z2988⟩⟩,⟨⟨(R u82 Z929 82),Z4440,(R (R Z7669 u21 21) u85 85),(R u82 Z929 82)⟩,⟨(R Z1812 u115 115),Z5332,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2349 48),(R Z5996 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3141,(R Z6829 u68 68),Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u54 Z3176 54),(R Z6861 u68 68),(R u65 Z66 65)⟩,⟨(R Z1015 u18 18),Z4716,Z7702,(R Z1015 u18 18)⟩,⟨Z1865,Z5431,Z1865,Z1865⟩,⟨Z2401,Z6058,Z2401,Z2401⟩⟩,⟨⟨(R u3 Z319 3),Z3417,Z7103,(R u3 Z319 3)⟩,⟨Z1330,Z4859,Z1330,Z1330⟩,⟨Z2014,Z5596,Z2014,Z2014⟩,⟨Z2648,(R (R Z6304 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z506,Z3654,Z7254,Z506⟩,⟨Z1502,Z5083,Z1502,Z1502⟩,⟨Z2165,Z5723,Z2165,Z2165⟩,⟨(R Z2835 u115 115),Z6510,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z703,Z3855,Z7587,Z703⟩,⟨(R u96 Z1646 96),Z5240,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2285 112),Z5844,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3028,(R Z6738 u68 68),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3229,Z6936,(R u3 Z151 3)⟩,⟨Z1173,Z4768,Z7769,Z1173⟩,⟨Z1906,Z5455,Z1906,Z1906⟩,⟨(R u112 Z2433 112),Z6120,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z354,Z3456,Z7121,Z354⟩,⟨Z1356,Z4908,Z1356,Z1356⟩,⟨(R u48 Z2035 48),Z5624,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2676 u115 115),(R (R Z6402 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z3699,(R (R Z7426 u21 21) u85 85),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1531 32),Z5125,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2186,Z5745,Z2186,Z2186⟩,⟨(R u113 Z2924 113),Z6568,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z747 u11 11),Z3876,(R (R Z7635 u21 21) u85 85),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2313,Z5869,Z2313,Z2313⟩,⟨Z3066,(R (R (R Z6781 u21 21) u68 68) u85 85),Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z263,(R u48 (R u32 Z3280 32) 48),Z6989,Z263⟩,⟨(R u32 Z1210 32),Z4789,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,Z5483,Z1954,Z1954⟩,⟨(R u112 Z2472 112),Z6166,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z405 u68 68),Z3555,Z7160,(R Z405 u68 68)⟩,⟨(R u75 Z1406 75),Z4971,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2073 112),Z5648,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u54 Z2737 54),(R (R Z6453 u21 21) u85 85),(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨Z628,Z3759,Z7450,Z628⟩,⟨(R u32 Z1573 32),Z5152,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2223,Z5778,Z2223,Z2223⟩,⟨(R (R Z2968 u50 50) u57 57),Z6624,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4112,(R (R Z7654 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1759,Z5296,Z1759,Z1759⟩,⟨Z2337,(R Z5963 u68 68),Z2337,Z2337⟩,⟨Z3115,(R Z6816 u68 68),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z289,Z3341,Z7047,Z289⟩,⟨(R u96 Z1247 96),Z4818,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1989,Z5541,Z1989,Z1989⟩,⟨(R u113 Z2507 113),Z6205,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3614,(R (R Z7228 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5058,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2133,Z5691,Z2133,Z2133⟩,⟨Z2807,(R (R Z6472 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z665,Z3813,Z7471,Z665⟩,⟨(R u96 Z1605 96),Z5188,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2247 48),Z5812,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2993,Z6704,Z2993,Z2993⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4464,(R (R Z7674 u21 21) u85 85),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1818,Z5376,Z1818,Z1818⟩,⟨(R u48 Z2359 48),(R Z6016 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3146,(R Z6833 u68 68),Z3146,Z3146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3194,(R (R Z6889 u21 21) u85 85),(R u65 Z70 65)⟩,⟨Z1022,Z4733,Z7714,Z1022⟩,⟨(R Z1869 u68 68),Z5435,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2405 48),Z6070,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z335,Z3434,(R (R Z7107 u21 21) u85 85),Z335⟩,⟨Z1337,Z4868,Z1337,Z1337⟩,⟨Z2019,Z5603,Z2019,Z2019⟩,⟨(R (R Z2652 u50 50) u51 51),Z6315,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z510,Z3665,Z7280,Z510⟩,⟨Z1511,Z5093,Z1511,Z1511⟩,⟨Z2169,Z5729,Z2169,Z2169⟩,⟨Z2840,Z6534,Z2840,Z2840⟩⟩,⟨⟨Z714,Z3861,Z7593,Z714⟩,⟨(R u96 Z1650 96),Z5245,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2295,Z5849,Z2295,Z2295⟩,⟨Z3037,(R Z6745 u68 68),Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z161,Z3236,(R (R Z6959 u21 21) u85 85),Z161⟩,⟨Z1191,Z4773,Z7775,Z1191⟩,⟨Z1918,Z5462,Z1918,Z1918⟩,⟨(R u112 Z2437 112),Z6126,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z360,Z3463,Z7128,Z360⟩,⟨(R Z1383 u11 11),Z4918,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2044 48),Z5628,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2681,Z6418,Z2681,Z2681⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z3706,(R (R Z7431 u21 21) u85 85),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1535 32),Z5138,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2191,Z5749,Z2191,Z2191⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z762 75),Z3880,(R (R Z7641 u21 21) u85 85),(R u75 Z762 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5266,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2317,Z5883,Z2317,Z2317⟩,⟨Z3078,(R Z6787 u68 68),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R u112 (R u96 Z3306 96) 112),Z7006,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z4800,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1963,Z5491,Z1963,Z1963⟩,⟨(R u112 Z2476 112),(R (R Z6185 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z441 65),Z3563,Z7171,(R u65 Z441 65)⟩,⟨(R u32 Z1419 32),Z4998,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2083,Z5655,Z2083,Z2083⟩,⟨(R u54 Z2749 54),(R (R Z6458 u21 21) u85 85),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3763,Z7454,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5163,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2227,Z5788,Z2227,Z2227⟩,⟨Z2975,Z6641,Z2975,Z2975⟩⟩,⟨⟨(R u82 Z921 82),Z4148,(R (R Z7659 u21 21) u85 85),(R u82 Z921 82)⟩,⟨Z1763,Z5305,Z1763,Z1763⟩,⟨Z2341,(R Z5980 u68 68),Z2341,Z2341⟩,⟨(R Z3130 u57 57),(R (R (R Z6820 u21 21) u68 68) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨Z293,Z3357,Z7072,Z293⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4831,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1995,Z5551,Z1995,Z1995⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z3618,(R (R Z7232 u21 21) u85 85),Z486⟩,⟨(R u96 Z1457 96),Z5062,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2143,Z5704,Z2143,Z2143⟩,⟨(R Z2813 u51 51),(R (R Z6481 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z669,Z3823,(R (R Z7567 u21 21) u85 85),Z669⟩,⟨(R u32 Z1627 32),Z5203,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2254 48),Z5816,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2997,Z6712,Z2997,Z2997⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4528,(R (R Z7683 u21 21) u85 85),(R (R Z958 u17 17) u51 51)⟩,⟨Z1832,Z5388,Z1832,Z1832⟩,⟨(R u48 Z2363 48),(R Z6026 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3152,(R Z6841 u68 68),Z3152,Z3152⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z3210 u118 118),(R (R Z6905 u21 21) u85 85),(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1040 u68 68),Z4751,Z7741,(R Z1040 u68 68)⟩,⟨(R Z1892 u33 33),Z5439,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u48 Z2409 48),Z6080,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z342,Z3445,(R (R Z7111 u21 21) u85 85),Z342⟩,⟨(R u82 Z1342 82),Z4879,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2024,Z5609,Z2024,Z2024⟩,⟨Z2668,Z6324,Z2668,Z2668⟩⟩,⟨⟨(R u75 Z542 75),Z3672,(R (R Z7411 u21 21) u85 85),(R u75 Z542 75)⟩,⟨(R Z1516 u85 85),Z5103,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2176,Z5734,Z2176,Z2176⟩,⟨Z2865,Z6544,Z2865,Z2865⟩⟩,⟨⟨Z720,Z3866,Z7608,Z720⟩,⟨(R u96 Z1654 96),Z5251,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2305,Z5859,Z2305,Z2305⟩,⟨(R Z3047 u115 115),(R (R (R Z6752 u21 21) u68 68) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3254,(R (R Z6974 u21 21) u85 85),(R u65 Z227 65)⟩,⟨(R Z1195 u85 85),Z4777,Z7837,(R Z1195 u85 85)⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨(R u48 Z2459 48),Z6142,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z378,Z3506,Z7134,Z378⟩,⟨Z1390,Z4930,Z1390,Z1390⟩,⟨(R u48 Z2050 48),Z5634,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2692 49),Z6438,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z590 u11 11),Z3716,Z7436,(R Z590 u11 11)⟩,⟨(R u96 Z1549 96),Z5142,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2206,Z5753,Z2206,Z2206⟩,⟨(R u113 Z2939 113),Z6600,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 Z768 75),Z3884,(R (R Z7645 u21 21) u85 85),(R u75 Z768 75)⟩,⟨Z1749,Z5277,Z1749,Z1749⟩,⟨Z2327,Z5942,Z2327,Z2327⟩,⟨Z3086,(R Z6792 u68 68),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z281,Z3322,Z7019,Z281⟩,⟨(R u96 Z1232 96),Z4806,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1973 u118 118),Z5502,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u112 Z2480 112),Z6192,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3572,Z7194,(R u65 Z449 65)⟩,⟨(R u32 Z1426 32),Z5008,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5671,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z6462 u21 21) u85 85),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z650,Z3769,Z7460,Z650⟩,⟨(R u32 Z1581 32),Z5173,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u75 Z2231 75),Z5798,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2984,Z6660,Z2984,Z2984⟩⟩,⟨⟨(R u82 Z925 82),Z4212,(R (R Z7664 u21 21) u85 85),(R u82 Z925 82)⟩,⟨(R u3 Z1774 3),Z5310,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2345,(R Z5986 u68 68),Z2345,Z2345⟩,⟨Z3134,(R (R (R Z6825 u21 21) u68 68) u85 85),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z297,Z3392,Z7078,Z297⟩,⟨(R Z1301 u81 81),Z4841,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2001,Z5564,Z2001,Z2001⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6224,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z496,Z3633,(R (R Z7237 u21 21) u85 85),Z496⟩,⟨Z1476,Z5066,Z1476,Z1476⟩,⟨Z2151,Z5708,Z2151,Z2151⟩,⟨Z2821,(R (R Z6487 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z677,Z3831,(R (R Z7571 u21 21) u85 85),Z677⟩,⟨(R u32 Z1633 32),Z5213,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2261 48),Z5824,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3006,(R Z6720 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4564,Z7690,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1844,Z5414,Z1844,Z1844⟩,⟨(R u112 Z2377 112),Z6035,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3156,(R Z6846 u68 68),Z3156,Z3156⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39238 ok39238)
