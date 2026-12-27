import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s42845 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3490065) (lf 1125981278890704916) (lf 1335443)) (node (lf 95668787273890) (lf 1080958479508570156) (lf 95668787273890) (lf 95668787273890)) (node (lf 1515681) (lf 8043555122140730982430) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 1157554862176436328) (lf 14832853149) (lf 14832853149))) (node (node (lf 82209907429036952849072140) (lf 3522875) (lf 9224110711864247484442) (lf 82209907429036952849072140)) (node (lf 1062946280693858444) (lf 1117004868713644108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15705260236) (lf 9372026952319524274228) (lf 15705260236) (lf 15705260236)) (node (lf 132506789159081) (lf 747672308289945608) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 963857191877664914) (lf 3244399) (lf 945847186716246054) (lf 963857191877664914)) (node (lf 12148056213) (lf 7822194185559232315408) (lf 12148056213) (lf 12148056213)) (node (lf 14027448465) (lf 1157509776025010188) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 7305649320498383061004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 121506572230797) (lf 963859940656201752) (lf 8707755023276515573828) (lf 121506572230797)) (node (lf 4094124085) (lf 9372080980121890029592) (lf 4094124085) (lf 4094124085)) (node (lf 14967038103) (lf 1157562553523453978) (lf 14967038103) (lf 14967038103)) (node (lf 140204578660539) (lf 747675606287958030) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 109962438246537) (lf 3522841) (lf 8781596016378737475604) (lf 109962438246537)) (node (lf 89464347826477860678565896) (lf 1144009973803499566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 7379535385880762466334) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 8707493781512778776584) (lf 8523604047) (lf 8523604047))) (node (node (lf 10134659219) (lf 3211591) (lf 1044919782925025306) (lf 10134659219)) (node (lf 131403519221903) (lf 1080981569252753494) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611405) (lf 9372026955618059157562) (lf 15906611405) (lf 15906611405)) (node (lf 62129722466349) (lf 891787497708077064) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307280507017) (lf 3539321) (lf 8707908129171172032550) (lf 119307280507017)) (node (lf 1515577) (lf 7379400274593406222360) (lf 1515577) (lf 1515577)) (node (lf 981902380739747986) (lf 725164211931660302) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1007699) (lf 1044912086343565324) (lf 1007699) (lf 1007699))) (node (node (lf 34636696838159) (lf 954852741669879836) (lf 9224444009022999085138) (lf 34636696838159)) (node (lf 16980091061) (lf 8043537106642709839900) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 882796790993436705) (lf 16711885015) (lf 16711885015)) (node (lf 16980599005) (lf 882783596854001678) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 112711552966797) (lf 3309861) (lf 7748380190965030502422) (lf 112711552966797)) (node (lf 6789194545579406164104) (lf 927841589735833654) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57730333745221) (lf 8855419026968287068190) (lf 57730333745221) (lf 57730333745221)) (node (lf 761945) (lf 6124985639985762959368) (lf 761945) (lf 761945))) (node (node (lf 99516071190675) (lf 3457359) (lf 7231871364596804927524) (lf 99516071190675)) (node (lf 7583703085) (lf 6198790635077291409424) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 9372026971011221946454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399415980) (lf 8781596009781667708936) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 6107160603) (lf 3539327) (lf 1044943972181000234) (lf 6107160603)) (node (lf 12416622745) (lf 7822131139562495524888) (lf 12416622745) (lf 12416622745)) (node (lf 14295916741) (lf 141297176690708) (lf 14295916741) (lf 14295916741)) (node (lf 17047683286) (lf 8560235083095773691916) (lf 17047683286) (lf 17047683286))) (node (node (lf 8191075032088930599054) (lf 954852741804097566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 8855274910680699322396) (lf 12819325111) (lf 12819325111)) (node (lf 12765696388745191374874) (lf 141303082745898) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 140204578824383) (lf 8781596013080202592270) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 113810124972175) (lf 3375405) (lf 1125982378402398230) (lf 113810124972175)) (node (lf 59927477723179) (lf 1135009371618508858) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 9372080988917983051816) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777825) (lf 9224047651573859532808) (lf 1777825) (lf 1777825))) (node (node (lf 47830836387863) (lf 3375457) (lf 8560172045895129923620) (lf 47830836387863)) (node (lf 3959857203) (lf 9371648630159615164432) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 738665108095639560) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773485263) (lf 666609713483513868) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 981886983952621714) (lf 1080953530431176720) (lf 1062957271447273522) (lf 981886983952621714)) (node (lf 32439015923739) (lf 7895990173451506008088) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641372183) (lf 1125988427595989014) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 7305586271203111387150) (lf 16711884985) (lf 16711884985))) (node (node (lf 29140078370853) (lf 963862690173468712) (lf 29140078370853) (lf 29140078370853)) (node (lf 499745) (lf 9298140883638609985564) (lf 499745) (lf 499745)) (node (lf 16846119067) (lf 945863684692525124) (lf 16846119067) (lf 16846119067)) (node (lf 3350935) (lf 738671705568083988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 40133852274697) (lf 3277077) (lf 1044916484390141972) (lf 40133852274697)) (node (lf 26940786663461) (lf 810743601377476654) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105505) (lf 6862972508620426952734) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 1157562559026380908) (lf 16980353229) (lf 16980353229))) (node (node (lf 97316511015053) (lf 3440961) (lf 9224119719063502241818) (lf 97316511015053)) (node (lf 1433647) (lf 963883580894396494) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 8043681238323460374586) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957033337000) (lf 8707610875103090622472) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1253401) (lf 3441009) (lf 1125991174495420454) (lf 1253401)) (node (lf 31339772698647) (lf 8043618164838932889616) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 88520081686540) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 8781388846397831544844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6936696433977169445004) (lf 1134996726496591896) (lf 8707908145663846449220) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 6641539521041959993372) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 90163309215777) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 7748380186566983991310) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 352269) (lf 3473693) (lf 693636809342795798) (lf 352269)) (node (lf 128104447402149) (lf 918833290969448500) (lf 128104447402149) (lf 128104447402149)) (node (lf 179226167328839) (lf 7896044219945569435678) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070927) (lf 6051171642093026263048) (lf 14967070927) (lf 14967070927))) (node (node (lf 14161207443) (lf 3342663) (lf 7748515301152875118618) (lf 14161207443)) (node (lf 855780697969049742) (lf 1080983768276009050) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323533) (lf 9371864833728054919240) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639371844329504812) (lf 1071931485487251464) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 107756703334442) (lf 7969714099905612644488)) (node (lf 8120639543) (lf 8043483061248158040088) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 78073983025166) (lf 1744981) (lf 1744981)) (node (lf 16980582581) (lf 882782497342373900) (lf 16980582581) (lf 16980582581))) (node (node (lf 86441664369572614550798350) (lf 1116982328255512604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 9297933718055750565916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 3355787297) (lf 14564368537) (lf 14564368537)) (node (lf 16980484285) (lf 1062927584633176078) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 918828892453732493) (lf 3227943) (lf 82466727870486) (lf 918828892453732493)) (node (lf 8560118009301034123400) (lf 1080963977066709046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 9372026940224896368670) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 106390194915959185433296928) (lf 7305577260705321746440) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 117110136283283) (lf 3539285) (lf 90163309264932) (lf 117110136283283)) (node (lf 11879702701) (lf 6715299469142098378768) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 9372081016405773746266) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 9224416946743304585224) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 756694357259911184) (lf 1062964968028782634) (lf 102815008792731)) (node (lf 16711622809) (lf 9371657641756916432920) (lf 16711622809) (lf 16711622809)) (node (lf 119311307415701) (lf 1125981278890631188) (lf 119311307415701) (lf 119311307415701)) (node (lf 17047404726) (lf 8707908114877520871436) (lf 17047404726) (lf 17047404726))) (node (node (lf 1318945) (lf 1116982328389730334) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 8043681221830785957916) (lf 12819292335) (lf 12819292335)) (node (lf 16846135515) (lf 107756703334433) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099197104318) (lf 8781713106670514438158) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 113260302041231) (lf 3522861) (lf 9224254824853300346902) (lf 113260302041231)) (node (lf 59926403915789) (lf 954873083104755784) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 9371783753541599313964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925283) (lf 7748326140072920563720) (lf 1925283) (lf 1925283))) (node (node (lf 1252047979033067543) (lf 3490145) (lf 9224317882944665042980) (lf 1252047979033067543)) (node (lf 31339638579237) (lf 6641539514444890226704) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 141296371384328) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 675616913275142156) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 51129237069845) (lf 734172511369134104) (lf 1044943972181000242) (lf 51129237069845)) (node (lf 94905178124558541550665770) (lf 7379508360984463310872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384979) (lf 88521021145114) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979451) (lf 693632410759413774) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 99517413531813) (lf 1134999476013858856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056817) (lf 6420223629252828135454) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 1126007667169984545) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 8707601874500905631764) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1188989886728896521) (lf 3277079) (lf 7305793440084505690132) (lf 1188989886728896521)) (node (lf 26940786663433) (lf 918829992434565166) (lf 26940786663433) (lf 26940786663433)) (node (lf 178125984563269) (lf 8043564129339985739806) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911))) (node (node (lf 114910844559503) (lf 3547567) (lf 945840589646413850) (lf 114910844559503)) (node (lf 61026184060967) (lf 1144027565989544014) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285802504204) (lf 9371864826031473524794) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846266603) (lf 882780298319052808) (lf 16846266603) (lf 16846266603))) (node (node (lf 84628054144109948558278664) (lf 3539313) (lf 9224254833649393369126) (lf 84628054144109948558278664)) (node (lf 11437260579666835947542) (lf 9372026932528314974224) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1728595) (lf 945832893064945676) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 7748380185467472363532) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8117414157133615890572) (lf 774708756574732316) (lf 8781596043866528170054) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 7600770212876601507868) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 1062939679260966945) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 78068681359374) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1155085) (lf 3408159) (lf 6125057705276382412822) (lf 1155085)) (node (lf 128104447402121) (lf 981883685752750132) (lf 128104447402121) (lf 128104447402121)) (node (lf 14362935495) (lf 9297996769550045495326) (lf 14362935495) (lf 14362935495)) (node (lf 17114587351) (lf 7305550239107557474312) (lf 17114587351) (lf 17114587351))) (node (node (lf 29139004497941) (lf 3539273) (lf 9224263834251578359834) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 1117024659922944112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629901) (lf 9298113888429124780108) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 8781532959386884407304) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269787) (lf 3506557) (lf 129749620244522) (lf 1269787)) (node (lf 3825541145) (lf 9371648634557661675544) (lf 3825541145) (lf 3825541145)) (node (lf 51132995510293) (lf 1044913185855119374) (lf 51132995510293) (lf 51132995510293)) (node (lf 16913465524) (lf 1062926485121548300) (lf 16913465524) (lf 16913465524))) (node (node (lf 122606218076311) (lf 774708756708950046) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 6862999529118679597084) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 107756703268897) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893577404510) (lf 8781532962685419290638) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 25840603766799) (lf 3375401) (lf 1071939182068580374) (lf 25840603766799)) (node (lf 3959791659) (lf 900822190994817082) (lf 3959791659) (lf 3959791659)) (node (lf 110514274869385) (lf 8043618178033072422952) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105567) (lf 9224038644374604775432) (lf 2105567) (lf 2105567))) (node (node (lf 117110136348821) (lf 3473751) (lf 1044925280483098660) (lf 117110136348821)) (node (lf 11879686313) (lf 9371630615761105649680) (lf 11879686313) (lf 11879686313)) (node (lf 16040714439) (lf 88520082333708) (lf 16040714439) (lf 16040714439)) (node (lf 69826438094895) (lf 6124958620587021942796) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120409073885339) (lf 819744752043212816) (lf 1071984262045827114) (lf 120409073885339)) (node (lf 33539064487963) (lf 6862963498122637312024) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832803989) (lf 88520752709654) (lf 14832803989) (lf 14832803989)) (node (lf 1693423836756377656) (lf 666610813532012558) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 270353) (lf 783718705078321192) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 9371864809538799108124) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 127554154201138) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 6051225691885624573972) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1187857) (lf 3375413) (lf 8781695096670051434518) (lf 1187857)) (node (lf 130304007577765) (lf 1117002669690388552) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 9371927868729675431980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 738665108498317320) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118207768879251) (lf 3211625) (lf 9224434976534976888868) (lf 118207768879251)) (node (lf 11363464596172608782372) (lf 7526983229984559317008) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965261) (lf 1157554855733985288) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 693631311784656908) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85837127537679366701088780) (lf 783715955561054232) (lf 1044950569250865202) (lf 85837127537679366701088780)) (node (lf 138001528610971) (lf 8043618169236979400728) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384919) (lf 84671052791834) (lf 14564384919) (lf 14564384919)) (node (lf 8523833435) (lf 9224065669270903930894) (lf 8523833435) (lf 8523833435))) (node (node (lf 98967590576290) (lf 819749701120606252) (lf 98967590576290) (lf 98967590576290)) (node (lf 1564849) (lf 7895963155152276619294) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1157562556476244038) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 8560036929110215540756) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 110512261177481) (lf 3408153) (lf 8781532965983954173972) (lf 110512261177481)) (node (lf 57727112224777) (lf 981880387217866798) (lf 57727112224777) (lf 57727112224777)) (node (lf 116561924391109) (lf 7896017198347805163550) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087583) (lf 630578717441228808) (lf 6376087583) (lf 6376087583))) (node (node (lf 7674566190327676371080) (lf 3260741) (lf 1125984577425588250) (lf 7674566190327676371080)) (node (lf 61026049810447) (lf 1117009266760155220) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432077) (lf 8855419042361449857082) (lf 14027432077) (lf 14027432077)) (node (lf 2056427) (lf 1062924286098227208) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 3424633) (lf 9224263840848648126502) (lf 84122774184073)) (node (lf 12819292327) (lf 6346382606463792283672) (lf 12819292327) (lf 12819292327)) (node (lf 120410953392339) (lf 1062926485121409036) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107210014896) (lf 76969169731596) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 52228882915351) (lf 837759151358033948) (lf 9224416980828165046342) (lf 52228882915351)) (node (lf 12685107357) (lf 8855148809891132719132) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 1125990077601628196) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 1044913185855193102) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 42334217805837) (lf 3522847) (lf 8560027923010472411158) (lf 42334217805837)) (node (lf 128105521160357) (lf 1144013272338382900) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 9371864810638310735902) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587295) (lf 8781289765007005958152) (lf 17114587295) (lf 17114587295))) (node (node (lf 1243022086335823893) (lf 3490125) (lf 9224416956638909235226) (lf 1243022086335823893)) (node (lf 3288719377) (lf 1144050655733727352) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 9372081008709192351820) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 8781541966586139164680) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3959660571) (lf 3408255) (lf 945863679390810154) (lf 3959660571)) (node (lf 12416639145) (lf 6641539518842936737816) (lf 12416639145) (lf 12416639145)) (node (lf 14564368595) (lf 1157507577538592788) (lf 14564368595) (lf 14564368595)) (node (lf 17114800343) (lf 9224254819355742208012) (lf 17114800343) (lf 17114800343))) (node (node (lf 105014031999119) (lf 837759151492251678) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 7600896313666168111132) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 115459526115370) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002892771967038) (lf 8781541969884674048014) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 5301854223) (lf 3506473) (lf 945838390623223830) (lf 5301854223)) (node (lf 59926672416811) (lf 963872585778118714) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502125705) (lf 8043699242826365239336) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 675614714251886600) (lf 2105565) (lf 2105565))) (node (node (lf 954862087519248530) (lf 3391835) (lf 945846087204618276) (lf 954862087519248530)) (node (lf 16174686377) (lf 6862891436130552741904) (lf 16174686377) (lf 16174686377)) (node (lf 16040714383) (lf 630578723279699976) (lf 16040714383) (lf 16040714383)) (node (lf 132507192090831) (lf 8707502790911056789516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 837756402579759250) (lf 927831143100301328) (lf 1126030756914511914) (lf 837756402579759250)) (node (lf 67624193450035) (lf 9371720692151699734552) (lf 67624193450035) (lf 67624193450035)) (node (lf 48934106587159) (lf 1157540563022135318) (lf 48934106587159) (lf 48934106587159)) (node (lf 2040025) (lf 6051207674188580175886) (lf 2040025) (lf 2040025))) (node (node (lf 1319057) (lf 900812295390167080) (lf 1319057) (lf 1319057)) (node (lf 516129) (lf 9371900838335818137628) (lf 516129) (lf 516129)) (node (lf 138003676356763) (lf 137449758998578) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 8707556838504631844884) (lf 2105593) (lf 2105593)))) (node (node (node (lf 44531361882121) (lf 3424567) (lf 738675004102967322) (lf 44531361882121)) (node (lf 130303739076749) (lf 954875282128011340) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772377293) (lf 9372026949020989390894) (lf 15772377293) (lf 15772377293)) (node (lf 1621357445551554600) (lf 8560027915313891016712) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 100615985488019) (lf 3195245) (lf 945847186716180518) (lf 100615985488019)) (node (lf 12416622741) (lf 8855148803294062952464) (lf 12416622741) (lf 12416622741)) (node (lf 7583965201) (lf 725160913262510092) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184976) (lf 8781343810401557757964) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86322065875085) (lf 900809545872900120) (lf 1071984262045827122) (lf 86322065875085)) (node (lf 1126004373065261210) (lf 8855337958876459368472) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211661586583) (lf 945840589646340122) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140459) (lf 7748371179367729233934) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 161631296618535) (lf 927836092177694764) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548465) (lf 7379472335485979164702) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1126015363751493665) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 945837291111530516) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1327250) (lf 3522833) (lf 882786895388885012) (lf 1327250)) (node (lf 100066833784994) (lf 1116987276527599660) (lf 100066833784994) (lf 100066833784994)) (node (lf 2105529) (lf 9297933719155262193694) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 1126027460996972648) (lf 14832804045) (lf 14832804045))) (node (node (lf 82209907429036952849072136) (lf 3350935) (lf 747682203357724698) (lf 82209907429036952849072136)) (node (lf 1062952877965025420) (lf 1135019267223158860) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15705260238) (lf 9372080995515052818484) (lf 15705260238) (lf 15705260238)) (node (lf 136904835670185) (lf 7231871349203642138632) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 963870386017198226) (lf 3285391) (lf 1044926379994791974) (lf 963870386017198226)) (node (lf 846777897163456660) (lf 8043555114444149587984) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432137) (lf 738667307118895116) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 7748371178268217606156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121508719730843) (lf 981874339165716504) (lf 9224263857341322543172) (lf 121508719730843)) (node (lf 4094124077) (lf 6198817663272125448220) (lf 4094124077) (lf 4094124077)) (node (lf 14430036119) (lf 747687700647411745) (lf 14430036119) (lf 14430036119)) (node (lf 138004481663163) (lf 747675606824828942) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 109962438312073) (lf 3375389) (lf 9224317874148572020756) (lf 109962438312073)) (node (lf 97318121824421) (lf 819754099167117364) (lf 97318121824421) (lf 97318121824421)) (node (lf 47834058006599) (lf 7527109338470707314718) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 9224002615577585745928) (lf 6375989279) (lf 6375989279))) (node (node (lf 10403094675) (lf 3227975) (lf 1062934181702942746) (lf 10403094675)) (node (lf 105015105872015) (lf 1117010366271782998) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738445) (lf 9372080998813587701818) (lf 14832738445) (lf 14832738445)) (node (lf 68726792233005) (lf 945830694041829384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094446217) (lf 3187075) (lf 8781695105466144456742) (lf 101715094446217)) (node (lf 3825655861) (lf 7600761203478323494936) (lf 3825655861) (lf 3825655861)) (node (lf 117661972979858) (lf 738668412871671822) (lf 117661972979858) (lf 117661972979858)) (node (lf 1007667) (lf 1062926485121482764) (lf 1007667) (lf 1007667))) (node (node (lf 86440483642843358226989070) (lf 963859940924637212) (lf 8781713156148537688168) (lf 86440483642843358226989070)) (node (lf 12684992669) (lf 6862963500321660567580) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1044926379994693665) (lf 14564384921) (lf 14564384921)) (node (lf 16980598973) (lf 891790796242960398) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 94568470151309) (lf 3326245) (lf 8560036930209727168534) (lf 94568470151309)) (node (lf 8560118009301034123428) (lf 954863187500105782) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 9150566932148176764958) (lf 57729259970569) (lf 57729259970569)) (node (lf 761889) (lf 666607514460258312) (lf 761889) (lf 761889))) (node (node (lf 117108257235091) (lf 3277139) (lf 7748380198661611896868) (lf 117108257235091)) (node (lf 3288670225) (lf 6346364587667236257808) (lf 3288670225) (lf 3288670225)) (node (lf 14027448519) (lf 9372081014206750490710) (lf 14027448519) (lf 14027448519)) (node (lf 1080994218401956012) (lf 9224317867551502254088) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 50031738740763) (lf 734170311808974864) (lf 1062958370958917674) (lf 50031738740763)) (node (lf 16711622837) (lf 8043492068447412797464) (lf 16711622837) (lf 16711622837)) (node (lf 117112149942421) (lf 1157540562887917588) (lf 117112149942421) (lf 117112149942421)) (node (lf 17047683254) (lf 8707809035685718540300) (lf 17047683254) (lf 17047683254))) (node (node (lf 8191210140627843104918) (lf 963859941058854942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 9150422815860589019164) (lf 12819325103) (lf 12819325103)) (node (lf 14832853203) (lf 137447141097505) (lf 14832853203) (lf 14832853203)) (node (lf 17114718431) (lf 9224317870850037137422) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 113811198713999) (lf 3391789) (lf 7305793441184017317910) (lf 113811198713999)) (node (lf 59926403964941) (lf 1144016570873266234) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 7379481350381815316524) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105553) (lf 693629112224530440) (lf 2105553) (lf 2105553))) (node (node (lf 47832447000599) (lf 3408225) (lf 8560181053094384680996) (lf 47832447000599)) (node (lf 3959873587) (lf 6198817656675055681552) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 747672307484598280) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 666609714020384780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 1116982327450206224) (lf 1071964470836232242) (lf 1286173)) (node (lf 67623924949035) (lf 8043564126041450856472) (lf 67623924949035) (lf 67623924949035)) (node (lf 12617996333166656897046) (lf 738675003700289562) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2056315) (lf 7748308128972945932302) (lf 2056315) (lf 2056315))) (node (node (lf 160531650773029) (lf 981877088682983464) (lf 160531650773029) (lf 160531650773029)) (node (lf 466977) (lf 9371927859933582409756) (lf 466977) (lf 466977)) (node (lf 9224371956933029675162) (lf 1157552660737228868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 738671706104954900) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 40134926016521) (lf 3293461) (lf 1062930883168059412) (lf 40134926016521)) (node (lf 31338833174565) (lf 819750800632234030) (lf 31338833174565) (lf 31338833174565)) (node (lf 9445588753034933305504) (lf 7379481342685233922078) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 1126030756914511905) (lf 14832738461) (lf 14832738461))) (node (node (lf 114908697059469) (lf 3473729) (lf 84665751126042) (lf 114908697059469)) (node (lf 26941189349415) (lf 1080977171206242382) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 8855337977568157040698) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355079848104) (lf 8781397851398063046664) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 13745439023113) (lf 3457393) (lf 7748515307749944885286) (lf 13745439023113)) (node (lf 34638307680295) (lf 9297996761853464100880) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 141296639819788) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 9224110704167666089996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8117288054694580748428) (lf 1144003925751349272) (lf 8781695121958818873412) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 6862900449926877265948) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 882795691481792545) (lf 5973401673) (lf 5973401673)) (node (lf 1135045110511911098) (lf 8560036925811680657422) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 221199) (lf 3490077) (lf 7231817313704694988822) (lf 221199)) (node (lf 97318121824393) (lf 927840490224205876) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 8043618172535514284062) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 6124958618387998687240) (lf 17114587355) (lf 17114587355))) (node (node (lf 14161240211) (lf 3424585) (lf 9224254827052323602458) (lf 14161240211)) (node (lf 1071961176731410598) (lf 1117012565295038554) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130306960629957) (lf 9372026963314640552008) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441399271468) (lf 1125974681821003784) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 108856349179946) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 8855139800492854706200) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 882783596853862414) (lf 51132995625029) (lf 51132995625029)) (node (lf 16711852213) (lf 891789696731332620) (lf 16711852213) (lf 16711852213))) (node (node (lf 86441664369572614550765582) (lf 1134996726765027356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9371720694350722990108) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 10804936746) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 1071934784022134798) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 112161730035853) (lf 3260711) (lf 891795194289405974) (lf 112161730035853)) (node (lf 8560118009301034107016) (lf 1116992774085738550) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 9372080983420424912926) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 7748299118475156291592) (lf 1827037) (lf 1827037))) (node (node (lf 99516339658901) (lf 3359063) (lf 882795691481841700) (lf 99516339658901)) (node (lf 11879702697) (lf 6862873421732043227152) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 9372063014101892137072) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 9224443968341068857352) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120407194837147) (lf 774708755769425936) (lf 1071972167417741354) (lf 120407194837147)) (node (lf 9150418326558640242840) (lf 7379454317788934766616) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368533) (lf 1125988427461771284) (lf 14564368533) (lf 14564368533)) (node (lf 2039929) (lf 8781713105571002810380) (lf 2039929) (lf 2039929))) (node (node (lf 270367) (lf 1134996726899245086) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 7822338307344378200092) (lf 12819292319) (lf 12819292319)) (node (lf 14832853147) (lf 107762944606258) (lf 14832853147) (lf 14832853147)) (node (lf 2105473) (lf 9224443971639603740686) (lf 2105473) (lf 2105473)))) (node (node (node (lf 113261375783055) (lf 3359023) (lf 8560181045397803286550) (lf 113261375783055)) (node (lf 90673421238059478307651596) (lf 963880282359513160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 7527172396562072010796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1917090) (lf 8559982879317617229832) (lf 1917090) (lf 1917090))) (node (node (lf 1252047979033116695) (lf 3514795) (lf 8707908128071660404772) (lf 1252047979033116695)) (node (lf 33538661834789) (lf 6715326490739862650896) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 1157540562082611208) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 6051225687487578062860) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 33537051025421) (lf 734173610880778264) (lf 1062958370958917682) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 7896026202248525037592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 141297579278362) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615707) (lf 693632411296284686) (lf 8389615707) (lf 8389615707))) (node (node (lf 810742502202319010) (lf 1144006675268616232) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 96718788214909369626001440) (lf 6862945487022662680606) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1157562556342026308) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 747678905359712276) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1188989886728962057) (lf 3293463) (lf 7748515297854340235284) (lf 1188989886728962057)) (node (lf 57727112241161) (lf 927837191689322542) (lf 57727112241161) (lf 57727112241161)) (node (lf 178126521434181) (lf 6862999530218191224862) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087639) (lf 5682227753418909384712) (lf 6376087639) (lf 6376087639))) (node (node (lf 97316510998665) (lf 3178821) (lf 1044919782924959770) (lf 97316510998665)) (node (lf 25841409253391) (lf 963886879429279828) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 8043708259921224646714) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941739) (lf 891787497708011528) (lf 1941739) (lf 1941739))) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 7748524314949199642662) (lf 84628054252200188107210772)) (node (lf 101717107859607) (lf 9372080975723843518480) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033618231379) (lf 945844441829752844) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057660081) (lf 8560036924712169029644) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 783715955829489692) (lf 9224317901636362715206) (lf 1302559)) (node (lf 8389107741) (lf 7822131141761518780444) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1157554857613033508) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 882783596853936142) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 24740957921293) (lf 3440927) (lf 738672805079711766) (lf 24740957921293)) (node (lf 97318121808009) (lf 1080962877555081268) (lf 97318121808009) (lf 97318121808009)) (node (lf 14362984647) (lf 9371783745845017919518) (lf 14362984647) (lf 14362984647)) (node (lf 14967038111) (lf 7748272096877392019464) (lf 14967038111) (lf 14967038111))) (node (node (lf 46731190542357) (lf 3391821) (lf 8560235090792355086362) (lf 46731190542357)) (node (lf 1450033) (lf 1135039058432458864) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 9371927886321861476428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 9224254817156718952456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080612379) (lf 3539325) (lf 130849266090026) (lf 2080612379)) (node (lf 8120639529) (lf 6198817661073102192664) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429731860) (lf 1157554856136638478) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 138555109834932) (lf 1125976880844259340) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 105014032031887) (lf 783715955963707422) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 8043591149838238384156) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 107762944606250) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577404478) (lf 9224254820455253835790) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 43432789811215) (lf 3408169) (lf 1125982378402332694) (lf 43432789811215)) (node (lf 3959808043) (lf 918836589504331834) (lf 3959808043) (lf 3959808043)) (node (lf 128107132035271) (lf 8855337967672552390696) (lf 128107132035271) (lf 128107132035271)) (node (lf 1826977) (lf 6051207670890045292552) (lf 1826977) (lf 1826977))) (node (node (lf 810733705035423890) (lf 3490135) (lf 1071946878649974820) (lf 810733705035423890)) (node (lf 11879686289) (lf 5829873768000938803216) (lf 11879686289) (lf 11879686289)) (node (lf 13893165199) (lf 88520619204628) (lf 13893165199) (lf 13893165199)) (node (lf 1648386740367253582) (lf 639588115719241740) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 102815008776339) (lf 837759150552727568) (lf 1126027458379579434) (lf 102815008776339)) (node (lf 67624059232299) (lf 7822194189957278826520) (lf 67624059232299) (lf 67624059232299)) (node (lf 14295802005) (lf 141297310842902) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070709319761976) (lf 8559955861018387841038) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1319071) (lf 810740302842593320) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 8043708243428550230044) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 141302814277682) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 693635709831168020) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9346855575561) (lf 3391797) (lf 8781713111068560949270) (lf 9346855575561)) (node (lf 130304007577741) (lf 1135017068199903304) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 9372026947921477763116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 738665109035188232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 100615985504407) (lf 3228009) (lf 91262820892710) (lf 100615985504407)) (node (lf 11363464596172608782356) (lf 7822131135164449013776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436448785) (lf 1125988426656464904) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 7231817308207136849932) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 810737553325326360) (lf 1062964968028782642) (lf 85837127663781805736280084)) (node (lf 104466222637210) (lf 8855274908481676066840) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631495) (lf 141297579343898) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833403) (lf 6125057700878335901710) (lf 8523833403) (lf 8523833403))) (node (node (lf 1368103) (lf 837764099630121004) (lf 1368103) (lf 1368103)) (node (lf 1564833) (lf 8043537107742221467678) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1157552661676752978) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 81367216242708) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 110512261243017) (lf 3424537) (lf 9224254823753788719124) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 1080959579020197934) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13691846853) (lf 8043591150937750011934) (lf 13691846853) (lf 13691846853)) (node (lf 6376054863) (lf 630578717978099720) (lf 6376054863) (lf 6376054863))) (node (node (lf 7674638256168252850316) (lf 3293509) (lf 882790193923768346) (lf 7674638256168252850316)) (node (lf 61026049777679) (lf 1135023665269669972) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 9150566947541339553850) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 1071931485487185928) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462613) (lf 3449251) (lf 8707809049979369701414) (lf 101715094462613)) (node (lf 12819292311) (lf 6420169582758764707864) (lf 12819292311) (lf 12819292311)) (node (lf 118211795902611) (lf 1157554856002420748) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445818464107209818288) (lf 882782497342308364) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 34636696870927) (lf 900809546141335580) (lf 8781695129655400267858) (lf 34636696870927)) (node (lf 16980091067) (lf 9150296715071022415900) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 1157562554194542628) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 1062927584633110542) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 95118293082253) (lf 3178789) (lf 8781388851895389683734) (lf 95118293082253)) (node (lf 128104447385737) (lf 837769597188259894) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8043708244528061857822) (lf 40136939708425) (lf 40136939708425)) (node (lf 778333) (lf 9224011622776840503304) (lf 778333) (lf 778333))) (node (node (lf 1243039678521868309) (lf 3359055) (lf 9224434971037418749978) (lf 1243039678521868309)) (node (lf 7583703087) (lf 1144052854756982908) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330831) (lf 9372026966613175435342) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057627309) (lf 9224263824355973709832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6107144219) (lf 3441023) (lf 1071964470836232234) (lf 6107144219)) (node (lf 12416639129) (lf 6862900447727854010392) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530389) (lf 81366679298068) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800311) (lf 8707754992490189996044) (lf 17114800311) (lf 17114800311))) (node (node (lf 122606218043535) (lf 900809546275553310) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 7822257242551085383708) (lf 4228243487) (lf 4228243487)) (node (lf 12765570287955625000986) (lf 127550328487969) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17114816751) (lf 9224263827654508593166) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 5301985295) (lf 3522857) (lf 1044917583901769750) (lf 5301985295)) (node (lf 33538124898341) (lf 981886984287633466) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 9371864816135868874792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810593) (lf 7231799291609604079624) (lf 1810593) (lf 1810593))) (node (node (lf 954862087519273109) (lf 3440987) (lf 1044925280483164196) (lf 954862087519273109)) (node (lf 16174686353) (lf 7822122127965194256400) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491847) (lf 1157502079175065608) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 8781289767206029213708) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 981871590655615122) (lf 954852740864573456) (lf 891820483057057842) (lf 981871590655615122)) (node (lf 34638576050203) (lf 6862972505321892069400) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106488855) (lf 1157552657650221078) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039993) (lf 6124994650483552600078) (lf 2039993) (lf 2039993))) (node (node (lf 1351843) (lf 918826693899681832) (lf 1351843) (lf 1351843)) (node (lf 1056831) (lf 8043744272225569259548) (lf 1056831) (lf 1056831)) (node (lf 16846119123) (lf 141304022384690) (lf 16846119123) (lf 16846119123)) (node (lf 2105585) (lf 8781343814799604269076) (lf 2105585) (lf 2105585)))) (node (node (node (lf 44533509398537) (lf 3359035) (lf 738675004639838234) (lf 44533509398537)) (node (lf 130304812884109) (lf 963882481382768716) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772377295) (lf 8043618184630142189620) (lf 15772377295) (lf 15772377295)) (node (lf 1621361843598065704) (lf 8707601867903835865096) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 118208171532435) (lf 3244397) (lf 1125991174495354918) (lf 118208171532435)) (node (lf 103915996881045) (lf 9297870661063897497616) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448525) (lf 666609719321985036) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991999184944) (lf 9224065668171392303116) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 103914386186389) (lf 918823944382414872) (lf 1126027458379579442) (lf 103914386186389)) (node (lf 137451571470490) (lf 9371864807339775852568) (lf 137451571470490) (lf 137451571470490)) (node (lf 14430134423) (lf 1157552657918656538) (lf 14430134423) (lf 14430134423)) (node (lf 140204713140443) (lf 8560027918612425900046) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 161631833489447) (lf 954857689941966892) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548449) (lf 7527046288075924013086) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 1126015366369067090) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 1044916484390076436) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1122313) (lf 3178773) (lf 891794094777843732) (lf 1122313)) (node (lf 100067236438178) (lf 1135001675037114412) (lf 100067236438178) (lf 100067236438178)) (node (lf 1450145) (lf 9371720695450234617886) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 1157562558757945448) (lf 16980353237) (lf 16980353237))) (node (node (lf 82209907429036952849055752) (lf 3375425) (lf 747682203894595610) (lf 82209907429036952849055752)) (node (lf 1062952877763625100) (lf 1144026466477916236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 8043618185729653817398) (lf 1679437) (lf 1679437)) (node (lf 136355549880520) (lf 7305658325498614562824) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 963870386419859607) (lf 3375473) (lf 1062940778772709414) (lf 963870386419859607)) (node (lf 1499191) (lf 9297933711458680799248) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 76968632786956) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107217) (lf 8560027917512914272268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506572181645) (lf 1080953530968047640) (lf 8781596042767016542276) (lf 121506572181645)) (node (lf 4094124061) (lf 6346391615862070296604) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 90162772344865) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663447770) (lf 7231871352502177021966) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 122893) (lf 3391773) (lf 9224416953340374351892) (lf 122893)) (node (lf 101716168335525) (lf 837768497676632116) (lf 101716168335525) (lf 101716168335525)) (node (lf 179225630408775) (lf 7600896314765679738910) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523603999) (lf 5460875831733246869512) (lf 8523603999) (lf 8523603999))) (node (node (lf 14161191059) (lf 3260743) (lf 1071941381091901466) (lf 14161191059)) (node (lf 131403384938639) (lf 1135024764781297750) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 8855355999663247949896) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441600868428) (lf 1044909887320375304) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 119307280490633) (lf 3219847) (lf 8781713119864653971494) (lf 119307280490633)) (node (lf 3825655849) (lf 7822122132363240767512) (lf 3825655849) (lf 3825655849)) (node (lf 119860996235410) (lf 78068144414734) (lf 119860996235410) (lf 119860996235410)) (node (lf 679987) (lf 1071933684510441484) (lf 679987) (lf 679987))) (node (node (lf 86441664234464075638292494) (lf 981874339434151964) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 8043555121041219354652) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 1071947978161569825) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180221) (lf 945833992576712718) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 112160656195725) (lf 3162407) (lf 8781397859094644441110) (lf 112160656195725)) (node (lf 8560081976655523119240) (lf 963870386754863158) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 9298140884738121613342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729121) (lf 666607514997129224) (lf 729121) (lf 729121))) (node (node (lf 99516339626131) (lf 3391829) (lf 8560036937906308562980) (lf 99516339626131)) (node (lf 7583703081) (lf 6420151563962208682000) (lf 7583703081) (lf 7583703081)) (node (lf 16040730831) (lf 9298239996915272777818) (lf 16040730831) (lf 16040730831)) (node (lf 1135037413930401964) (lf 8707908112678497615880) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6107389979) (lf 734172510832263184) (lf 1126008766681628714) (lf 6107389979)) (node (lf 12416524441) (lf 8855148807692109463576) (lf 12416524441) (lf 12416524441)) (node (lf 14295916693) (lf 1157552657516003348) (lf 14295916693) (lf 14295916693)) (node (lf 139654621479094) (lf 8781596011980690964492) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 8191210140627843104910) (lf 981874339568369694) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9297996768450533867548) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 137449758998570) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114718399) (lf 8707908115977032499214) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 113811198828687) (lf 3457325) (lf 7748515298953851863062) (lf 113811198828687)) (node (lf 26941055082509) (lf 918844286085726280) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 6862999537914772619308) (lf 128107132035209) (lf 128107132035209)) (node (lf 1712289) (lf 693629112761401352) (lf 1712289) (lf 1712289))) (node (node (lf 47832447049751) (lf 3440993) (lf 8707755005684329529380) (lf 47832447049751)) (node (lf 1378133375436881971) (lf 6346391609265000529936) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1712209) (lf 74769609531400) (lf 1712209) (lf 1712209)) (node (lf 131407411798191) (lf 8559955859918876213260) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 15944730714125) (lf 1134996725959720976) (lf 1126007667169984562) (lf 15944730714125)) (node (lf 67623924949019) (lf 9297942723055982067736) (lf 67623924949019) (lf 67623924949019)) (node (lf 12617996333166656798742) (lf 738678859909857306) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 8523849851) (lf 8781325797102559870990) (lf 8523849851) (lf 8523849851))) (node (node (lf 160532187643941) (lf 1080956280485314600) (lf 160532187643941) (lf 160532187643941)) (node (lf 1056825) (lf 9372026939125384740892) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 1062957271447273505) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 7231862348601457147924) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926082057) (lf 3162391) (lf 1071938082557018132) (lf 40134926082057)) (node (lf 22542605918217) (lf 837765199141748782) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 7527055295275178770462) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 1157562559160598638) (lf 16980353181) (lf 16980353181))) (node (node (lf 97316511015049) (lf 3506497) (lf 882790193923702810) (lf 97316511015049)) (node (lf 26941189349391) (lf 1117005968225271886) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285802504260) (lf 9371846811632964010042) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1117024664621220008) (lf 9224119709167897591816) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 31337759301641) (lf 3482023) (lf 8560172046994641551398) (lf 31337759301641)) (node (lf 30239992635415) (lf 9371783738148436525072) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 882782497342234636) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 747674506776330252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414157133615939732) (lf 734173611149213724) (lf 9224416979728653418564) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 7379409283991684235292) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 891802890870751265) (lf 8120901719) (lf 8120901719)) (node (lf 1144052309766652090) (lf 8781397854696597929998) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 352271) (lf 3522845) (lf 8707556839604143472662) (lf 352271)) (node (lf 101716168335497) (lf 954862087988478004) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661570236615) (lf 8855274911780210950174) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070879) (lf 639585916695986184) (lf 14967070879) (lf 14967070879))) (node (node (lf 945840594210685075) (lf 3457353) (lf 7748524308352129875994) (lf 945840594210685075)) (node (lf 1071953480082833550) (lf 1135026963804553306) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121509793800333) (lf 9372081006510169096264) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 7748515291257270468616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969822190145161576584) (lf 3441021) (lf 115454224252970) (lf 7969822190145161576584)) (node (lf 3825639449) (lf 9150287705672744402968) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 891790796242821134) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980287669) (lf 945832893065084940) (lf 16980287669) (lf 16980287669))) (node (node (lf 87421577519247) (lf 1144003926019784732) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 6715398554930970476572) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 8657453098) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 1125977980355887118) (lf 2089087) (lf 2089087)))) (node (node (node (lf 918828892453732493) (lf 3309863) (lf 945838390623158294) (lf 918828892453732493)) (node (lf 32438747504683) (lf 1135007172595253302) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125765) (lf 7379481348182792060968) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 8559955857719852957704) (lf 1827033) (lf 1827033))) (node (node (lf 117108525703317) (lf 3408215) (lf 891802890870800420) (lf 117108525703317)) (node (lf 11879702673) (lf 8043465042451602014224) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 5682236762817187397644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102814874558611) (lf 783715955024183312) (lf 1126015363751493674) (lf 102814874558611)) (node (lf 1531963) (lf 7822176175558769311768) (lf 1531963) (lf 1531963)) (node (lf 14832804037) (lf 1157509776696098838) (lf 14832804037) (lf 14832804037)) (node (lf 1693423836756508760) (lf 9224434963340837355532) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 270365) (lf 1144003926154002462) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 8043699236229295472668) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139035) (lf 115459526115378) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 675621310784782356) (lf 1056895) (lf 1056895)))) (node (node (node (lf 927837191354318991) (lf 3195187) (lf 9224263832052555104278) (lf 927837191354318991)) (node (lf 90673421238059478307602444) (lf 981894680869027912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560226109437932765320) (lf 9371864818334892130348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 9224065665972369047560) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301523) (lf 3539297) (lf 8781695104366632828964) (lf 87421443301523)) (node (lf 33538661834773) (lf 6862900443329807499280) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465169) (lf 1044909887320236040) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 6125012663782550487052) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 51129237069837) (lf 756694357796782104) (lf 1071965570347876402) (lf 51129237069837)) (node (lf 94905178124558541550600218) (lf 7379535382582227583000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384967) (lf 84665751052314) (lf 14564384967) (lf 14564384967)) (node (lf 8389615675) (lf 7748326143371455447054) (lf 8389615675) (lf 8389615675))) (node (node (lf 94569275629730) (lf 783720904101576748) (lf 94569275629730) (lf 94569275629730)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1071965570347876385) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 7231871355800711905300) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 92919001391241) (lf 3326231) (lf 8560172037099036901396) (lf 92919001391241)) (node (lf 26940786647049) (lf 954858789453594670) (lf 26940786647049) (lf 26940786647049)) (node (lf 178126521466949) (lf 7379508364282998194206) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087631) (lf 6051162634893771505672) (lf 6376087631) (lf 6376087631))) (node (node (lf 114908697043081) (lf 3195205) (lf 1062934181702877210) (lf 114908697043081)) (node (lf 61026049810471) (lf 981901277938794580) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 8043735281518988918842) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 945830694041763848) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252200188107210760) (lf 3375481) (lf 8560181054193896308774) (lf 84628054252200188107210760)) (node (lf 12416639143) (lf 5829873772398985314328) (lf 12416639143) (lf 12416639143)) (node (lf 6107603027) (lf 1157540562351046668) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 8707610877302113878028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17044242358287) (lf 810737553593761820) (lf 8707908146763358076998) (lf 17044242358287)) (node (lf 12685107381) (lf 7895918118056491204636) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 1071946878649925665) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227553884) (lf 891790796242894862) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 42333143965709) (lf 3473695) (lf 738672805616582678) (lf 42333143965709)) (node (lf 128104984289445) (lf 1116991674574110772) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 8043681222930297585694) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 8559928836122088685576) (lf 17114587343) (lf 17114587343))) (node (node (lf 46732801155093) (lf 3440973) (lf 8707809043382299934746) (lf 46732801155093)) (node (lf 3288719405) (lf 1144046257687216240) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9372026965513663807564) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 7748524298456525225992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 32437673631771) (lf 3359103) (lf 137447141163050) (lf 32437673631771)) (node (lf 8120639513) (lf 6346391613663047041048) (lf 8120639513) (lf 8120639513)) (node (lf 12544200349672429617172) (lf 1071934784021995534) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16644735156) (lf 7748515293456293724172) (lf 16644735156) (lf 16644735156))) (node (node (lf 122606218076303) (lf 810737553727979550) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 6863008536317934354460) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 108856349114401) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577273406) (lf 7748524301755060109326) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 43433863553039) (lf 3424553) (lf 882787994900512790) (lf 43433863553039)) (node (lf 1342104577880981547) (lf 927843788759089210) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455614601) (lf 9371846801737359360040) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 6124994647185017716744) (lf 1810649) (lf 1810649))) (node (node (lf 954848893111279762) (lf 3539287) (lf 1125990074983727140) (lf 954848893111279762)) (node (lf 16174686381) (lf 6346382602065745772560) (lf 16174686381) (lf 16174686381)) (node (lf 16040845519) (lf 141303082745889) (lf 16040845519) (lf 16040845519)) (node (lf 1648386740367253550) (lf 639588116256112652) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 120407194820755) (lf 900809545336029200) (lf 1071986461069115434) (lf 120407194820755)) (node (lf 67624059232283) (lf 7895981166252251250712) (lf 67624059232283) (lf 67624059232283)) (node (lf 8117540287063797563540) (lf 141297310908438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070709319761976) (lf 8781316789903305113614) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1319069) (lf 819747502097350696) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 8043735265026314502172) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 141303082745906) (lf 16846151899) (lf 16846151899)) (node (lf 2105599) (lf 7231817312605183361044) (lf 2105599) (lf 2105599)))) (node (node (node (lf 44531361898509) (lf 3424565) (lf 9224434968838395494422) (lf 44531361898509)) (node (lf 103915460010125) (lf 1144024267454660680) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537165) (lf 9372080991117006307372) (lf 14698537165) (lf 14698537165)) (node (lf 66527500509225) (lf 7231862342004387381256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 118208171548823) (lf 3309929) (lf 882796790993469478) (lf 118208171548823)) (node (lf 11363464596172608667668) (lf 7895918111459421437968) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965257) (lf 639588115115261964) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 7748326142271943819276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663781805736280076) (lf 819744752580083736) (lf 1071972167417741362) (lf 85837127663781805736280076)) (node (lf 137451705696443) (lf 9297996766251510611992) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038163) (lf 882794047985975322) (lf 14967038163) (lf 14967038163)) (node (lf 69827243499579) (lf 738668407033200654) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 900814494413422636) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105535) (lf 9297915704756752678942) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 1062964968028782625) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 882786895388819476) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 92369178460297) (lf 3473689) (lf 8560235087493820203028) (lf 92369178460297)) (node (lf 89464347826477860678582308) (lf 1116988376039227438) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14228717765) (lf 6863008537417445982238) (lf 14228717765) (lf 14228717765)) (node (lf 8523604055) (lf 7748263089678137262088) (lf 8523604055) (lf 8523604055))) (node (node (lf 7674638256168252850312) (lf 3342661) (lf 891797393312727066) (lf 7674638256168252850312)) (node (lf 91277957943850287122169870) (lf 1144030864524427348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906480325) (lf 9298140900131284402234) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930637) (lf 1125974681820938248) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307280507029) (lf 3473785) (lf 8781596026274342125606) (lf 119307280507029)) (node (lf 12282290327) (lf 6641530511643681980440) (lf 12282290327) (lf 12282290327)) (node (lf 120410819158163) (lf 1071933684510367756) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445818464106941382832) (lf 891789696731267084) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 52228882915343) (lf 918823944650850332) (lf 9224416987425234813010) (lf 52228882915343)) (node (lf 12685058221) (lf 9297870667660967264284) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 91262283989025) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498287898684) (lf 1071934784022069262) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 112710479126669) (lf 3195173) (lf 747680004871340054) (lf 112710479126669)) (node (lf 128104984289417) (lf 900819991971561526) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745223) (lf 8043735266125826129950) (lf 57730333745223) (lf 57730333745223)) (node (lf 778321) (lf 5682263782215928414216) (lf 778321) (lf 778321))) (node (node (lf 1243039680132481045) (lf 3408207) (lf 9224443978236673507354) (lf 1243039680132481045)) (node (lf 3288703017) (lf 5756068777307456864272) (lf 3288703017) (lf 3288703017)) (node (lf 12322920488879407095878) (lf 9372026969911710318676) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 139104127393965) (lf 8560235080896750436360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 50031738724379) (lf 3473791) (lf 1126007667169984554) (lf 50031738724379)) (node (lf 16711622839) (lf 7379409281792660979736) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 88520618491924) (lf 121510330785989) (lf 121510330785989)) (node (lf 16711868599) (lf 8781541968785162420236) (lf 16711868599) (lf 16711868599))) (node (node (lf 122608365592719) (lf 918823944785068062) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 7896044218846057807900) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 141302814277674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816735) (lf 8560235084195285319694) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 43433863667727) (lf 3244331) (lf 1062931982679687190) (lf 43433863667727)) (node (lf 24741897609229) (lf 1080966176089964602) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 8043735271623384268840) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777873) (lf 7305586267904576503816) (lf 1777873) (lf 1777873))) (node (node (lf 1237015) (lf 3539291) (lf 1062939679261081636) (lf 1237015)) (node (lf 8855234388183685070992) (lf 7895909104260166680592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439662223) (lf 1157506477221642248) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 6051198665889813790732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981886983952629915) (lf 963859940119330832) (lf 945863679390810162) (lf 981886983952629915)) (node (lf 67624193450027) (lf 7379481339386699038744) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232641470487) (lf 1062938032812687382) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712016089) (lf 675618012249899022) (lf 16712016089) (lf 16712016089))) (node (node (lf 1368227) (lf 927833893154439208) (lf 1368227) (lf 1368227)) (node (lf 499769) (lf 8855419025868775440412) (lf 499769) (lf 499769)) (node (lf 14698569883) (lf 891820483057057825) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 9224065672569438814228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 82208726765350394861289480) (lf 3391803) (lf 7231862351899992031258) (lf 82208726765350394861289480)) (node (lf 846773498580074636) (lf 981896879892283468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14631420108) (lf 7896107282434980642868) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803273) (lf 8781388844198808289288) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782210711) (lf 3309933) (lf 882796790993535014) (lf 118209782210711)) (node (lf 12685058213) (lf 6641602564839673528336) (lf 12685058213) (lf 12685058213)) (node (lf 14027448521) (lf 1157507577001721868) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991998988336) (lf 738667307521572876) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 121506572230805) (lf 927831143637172248) (lf 1126029657402867762) (lf 121506572230805)) (node (lf 137451705688218) (lf 9372026936926361485336) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967038151) (lf 1062938033081122842) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140411) (lf 8707601871202370748430) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 161631833538599) (lf 963864889196724268) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105533) (lf 7822194193255813709854) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 1126015364221583442) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 1062930883167993876) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 22541666230281) (lf 3195157) (lf 945837291111596052) (lf 22541666230281)) (node (lf 1384489) (lf 1144008874291871788) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 6641611579735509680158) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 1126029660020228204) (lf 14832803997) (lf 14832803997))) (node (node (lf 79724190736521) (lf 3408193) (lf 8781397861293667696666) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 954876381639639118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 7600959380553625829434) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355549880488) (lf 8560036922513145774088) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 963870386419851410) (lf 3408241) (lf 1071947978161668134) (lf 963870386419851410)) (node (lf 31339772796967) (lf 9371720687753653223440) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 88520081621004) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107185) (lf 8707601870102859120652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730837) (lf 1116982327987077144) (lf 9224317900536851087428) (lf 121508719730837)) (node (lf 8389107771) (lf 6420178592157042720796) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 141298250367012) (lf 1777753) (lf 1777753)) (node (lf 1144052860663447738) (lf 7305658328797149446158) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 221197) (lf 3440925) (lf 693636808805924886) (lf 221197)) (node (lf 92919941079177) (lf 900818892459933748) (lf 92919941079177) (lf 92919941079177)) (node (lf 179226167279687) (lf 7822257243650597011486) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070935) (lf 5534662808028219293704) (lf 14967070935) (lf 14967070935))) (node (node (lf 10403111059) (lf 3293511) (lf 1125984577425653786) (lf 10403111059)) (node (lf 131404458745999) (lf 1144031964036055126) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 9298077857433082495048) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441600868396) (lf 1062924286098292744) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 9224443984833743274022) (lf 6789122479188201341064)) (node (lf 3825655833) (lf 7895909108658213191704) (lf 3825655833) (lf 3825655833)) (node (lf 119861130453138) (lf 88520215838734) (lf 119861130453138) (lf 119861130453138)) (node (lf 16980582613) (lf 1125976880844193804) (lf 16980582613) (lf 16980582613))) (node (node (lf 86441664369572614550798358) (lf 1080953531236483100) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 8855211860285916020764) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 16980484317) (lf 1044913185855258638) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 112161729937549) (lf 3211559) (lf 9224119716864478986262) (lf 112161729937549)) (node (lf 8560118005452542083208) (lf 981884785264377910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 9371927861033094037534) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 663585) (lf 7231790284410349322248) (lf 663585) (lf 663585))) (node (node (lf 117108525670547) (lf 3424597) (lf 8781397866791225835556) (lf 117108525670547)) (node (lf 7583703057) (lf 6641512492847125954576) (lf 7583703057) (lf 7583703057)) (node (lf 14027448463) (lf 9372026973210245202010) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399170220) (lf 8781695088973470040072) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 87421711769747) (lf 734173610343907344) (lf 1044950569250865194) (lf 87421711769747)) (node (lf 16711622825) (lf 9297870665461944008728) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 1157554856539291668) (lf 14564368581) (lf 14564368581)) (node (lf 16644751542) (lf 9224317869750525509644) (lf 16644751542) (lf 16644751542))) (node (node (lf 8191210140627843072142) (lf 1080953531370700830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 9371783744745506291740) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 141304022384682) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114587327) (lf 8781695092272004923406) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 95668115996815) (lf 3506477) (lf 8560172038198548529174) (lf 95668115996815)) (node (lf 59926672416805) (lf 927851485340483656) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 8043618180232095678508) (lf 128107668906121) (lf 128107668906121)) (node (lf 9445732885817342951584) (lf 7305604282303086018568) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1252030385236410391) (lf 3473761) (lf 8707809048879858073636) (lf 1252030385236410391)) (node (lf 1482805) (lf 6420178585559972954128) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 74775448141832) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 8707529812508821061644) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 33537051025429) (lf 1144003925214478352) (lf 945864778902454322) (lf 33537051025429)) (node (lf 67623924883483) (lf 6862999526919656341528) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441748167) (lf 84665214181402) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 6125012664882062114830) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160532187676709) (lf 1116985077504344104) (lf 160532187676709) (lf 160532187676709)) (node (lf 401441) (lf 9372080982320913285148) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 1157554859760517188) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 8560027921910960783380) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1188989885655154697) (lf 3211543) (lf 1125981278890770452) (lf 1188989885655154697)) (node (lf 57727112241189) (lf 900815593925050414) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 7822203200455068467230) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298154428528259072156) (lf 5239505895649074839560) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 114908697059465) (lf 3522881) (lf 891797393312661530) (lf 114908697059465)) (node (lf 26941189316623) (lf 1135020366734786638) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493409292) (lf 8043699252721969889338) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040960235) (lf 74770146476040) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346057) (lf 3506545) (lf 8781532975879558823974) (lf 48929945346057)) (node (lf 34638307581975) (lf 9371864802941729341456) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855378520966094717072) (lf 891789696731193356) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 747674507313201164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117414157133615939724) (lf 756694358065217564) (lf 9224444001326417690692) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7526983236581629083676) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 945846087204503585) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 9224119712466432475150) (lf 2072701) (lf 2072701)))) (node (node (node (lf 352283) (lf 3359007) (lf 9224065673668950442006) (lf 352283)) (node (lf 128105521160359) (lf 963869287243235380) (lf 128105521160359) (lf 128105521160359)) (node (lf 13826064583) (lf 9150422816960100646942) (lf 13826064583) (lf 13826064583)) (node (lf 14967038159) (lf 639585917232857096) (lf 14967038159) (lf 14967038159))) (node (node (lf 1220629) (lf 3490121) (lf 8560181047596826542106) (lf 1220629)) (node (lf 1071961176731410574) (lf 1144034163059310682) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130305886822541) (lf 8043735291414593568844) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 8560172030501967134728) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161560200) (lf 3473789) (lf 127550328553514) (lf 7969822190145161560200)) (node (lf 8120639541) (lf 9297861658262689251352) (lf 8120639541) (lf 8120639541)) (node (lf 48933972254741) (lf 945844441963970574) (lf 48933972254741) (lf 48933972254741)) (node (lf 16913465556) (lf 1044912086343630860) (lf 16913465556) (lf 16913465556))) (node (node (lf 105014032031895) (lf 756694358199435294) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341807) (lf 8043564128240474112028) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 17247387690) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663423) (lf 7748515294555805351950) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1171471) (lf 3326247) (lf 1062931982679621654) (lf 1171471)) (node (lf 3154485291) (lf 1144014371850010678) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 7379535391378320605224) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827025) (lf 8781316786604770230280) (lf 1827025) (lf 1827025))) (node (node (lf 117110136316053) (lf 3424599) (lf 945846087204552740) (lf 117110136316053)) (node (lf 16174686383) (lf 9297843639466133225488) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 9372081032898448162936) (lf 14966972615) (lf 14966972615)) (node (lf 62129856700463) (lf 6051171644292049518604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 120407060603027) (lf 810737552788455440) (lf 1062977062656868394) (lf 120407060603027)) (node (lf 33539064487979) (lf 6420241640352802766872) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510330671253) (lf 82466190925846) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756508728) (lf 666610812995141646) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 270361) (lf 774711505823563816) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 9298077833243826683932) (lf 12819226783) (lf 12819226783)) (node (lf 14967070931) (lf 141301337702450) (lf 14967070931) (lf 14967070931)) (node (lf 1056893) (lf 675621311321653268) (lf 1056893) (lf 1056893)))) (node (node (node (lf 113261375897743) (lf 3309875) (lf 9224317875248083648534) (lf 113261375897743)) (node (lf 97318390243469) (lf 1080973872671359048) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 9371900847131911159852) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 6125057697579801018376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 100615582834835) (lf 3178857) (lf 8781713118765142343716) (lf 100615582834835)) (node (lf 29140480991253) (lf 7379409277394614468624) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 1157552656710696968) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 693631311247785996) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 85835946946058649289785356) (lf 774708756306296856) (lf 1126008766681628722) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 7600896311467144855576) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441649815) (lf 88521021210650) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 8781343811501069385742) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967322140834) (lf 810742501865848876) (lf 98967322140834) (lf 98967322140834)) (node (lf 1564857) (lf 7600815249972386922526) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1126008766681628705) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 7748380189865518874644) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 110511187435657) (lf 3375385) (lf 8707745989688981749780) (lf 110511187435657)) (node (lf 31338833158153) (lf 963865988708352046) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 7600869293167915466782) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 6124949611188743929864) (lf 8523604059) (lf 8523604059))) (node (node (lf 114910844559497) (lf 3227973) (lf 1071941381091835930) (lf 114910844559497)) (node (lf 61027123585067) (lf 1080980469741125716) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906513101) (lf 8043744288718243676218) (lf 15906513101) (lf 15906513101)) (node (lf 1958123) (lf 1044909887320309768) (lf 1958123) (lf 1958123))) (node (node (lf 84628054252200188107194376) (lf 3408249) (lf 8781541983078813581350) (lf 84628054252200188107194376)) (node (lf 12416639127) (lf 6198808653873847435288) (lf 12416639127) (lf 12416639127)) (node (lf 1522266157846528083) (lf 1157552656979132428) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464107210014928) (lf 8781397853597086302220) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 34636696870935) (lf 819744752848519196) (lf 8781695123058330501190) (lf 34636696870935)) (node (lf 12685107373) (lf 8043492070646436053020) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 1125990074983677985) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227553852) (lf 945833992576647182) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 42334217707533) (lf 3490079) (lf 7305649325995941199894) (lf 42334217707533)) (node (lf 101716168319113) (lf 1135006073083625524) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 8043699237328807100446) (lf 48933166964805) (lf 48933166964805)) (node (lf 14966972575) (lf 8707502788712033533960) (lf 14966972575) (lf 14966972575))) (node (node (lf 46732801187861) (lf 3457357) (lf 9224317877447106904090) (lf 46732801187861)) (node (lf 3288719401) (lf 1135043456478969976) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330887) (lf 9372062994310682837068) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104396091597) (lf 8560181037701221892104) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50029859676187) (lf 3383707) (lf 891820483057057834) (lf 50029859676187)) (node (lf 12416639157) (lf 6420178589958019465240) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1125988427059118094) (lf 119311307530437) (lf 119311307530437)) (node (lf 16913170612) (lf 8707745985290935238668) (lf 16913170612) (lf 16913170612))) (node (node (lf 122608365592731) (lf 819744752982736926) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228309023) (lf 8043600157037493141532) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 115454224187425) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186097745982) (lf 8560181040999756775438) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 3154370575) (lf 3457321) (lf 891795194289471510) (lf 3154370575)) (node (lf 1417261) (lf 954865386523361338) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 7822338313941447966760) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 675614713715015688) (lf 1810641) (lf 1810641))) (node (node (lf 954862087250813074) (lf 3359067) (lf 891802890870865956) (lf 954862087250813074)) (node (lf 11879653521) (lf 6420169578360718196752) (lf 11879653521) (lf 11879653521)) (node (lf 14966972559) (lf 137449759055994) (lf 14966972559) (lf 14966972559)) (node (lf 1648379043718479918) (lf 7748272099076415275020) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 120409073901723) (lf 918823943845543952) (lf 1126029657402867754) (lf 120409073901723)) (node (lf 34638576115755) (lf 8043555118842196099096) (lf 34638576115755) (lf 34638576115755)) (node (lf 1761367) (lf 882787994900373526) (lf 1761367) (lf 1761367)) (node (lf 2040041) (lf 5682272792713718054926) (lf 2040041) (lf 2040041))) (node (node (lf 1319065) (lf 837761900606865448) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 9298113862040845713436) (lf 516145) (lf 516145)) (node (lf 14967070875) (lf 141303216980018) (lf 14967070875) (lf 14967070875)) (node (lf 2105597) (lf 7305604288900155785236) (lf 2105597) (lf 2105597)))) (node (node (node (lf 44531361898505) (lf 3359031) (lf 9224443976037650251798) (lf 44531361898505)) (node (lf 130304812884133) (lf 927853684363739212) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772278989) (lf 8043618181331607306286) (lf 15772278989) (lf 15772278989)) (node (lf 1621361844068098120) (lf 7305649318299359805448) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 118209782161559) (lf 3342697) (lf 891803990382428198) (lf 118209782161559)) (node (lf 12416622757) (lf 8043492064049366286352) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 725157614727577612) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695729) (lf 8707556834106585333772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85837127663781805736230924) (lf 837759151089598488) (lf 1126015363751493682) (lf 85837127663781805736230924)) (node (lf 1126004373065261210) (lf 9371783742546483036184) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430134471) (lf 891801247240732698) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 738668407570071566) (lf 8255135803) (lf 8255135803))) (node (node (lf 1324087980348211239) (lf 918828892922937388) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548473) (lf 6862963501421172195358) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1157554860700041298) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 891794094777778196) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 109961364504713) (lf 3490073) (lf 8707809040083765051412) (lf 109961364504713)) (node (lf 89464347826477860678582280) (lf 1135002774548742190) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14228750533) (lf 8043600158137004769310) (lf 14228750533) (lf 14228750533)) (node (lf 6376054815) (lf 8559919828922833928200) (lf 6376054815) (lf 6376054815))) (node (node (lf 7674638256168252833928) (lf 3162439) (lf 945840589646479386) (lf 7674638256168252833928)) (node (lf 97318524477583) (lf 981902377450422358) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 9371927876426256826426) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930605) (lf 882780298319118344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094462601) (lf 3506553) (lf 9224317884044176670758) (lf 101715094462601)) (node (lf 855785096552431766) (lf 6862891440528599253016) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119861130461395) (lf 693632410155433998) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818463007429755056) (lf 945832893065019404) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 52231030431771) (lf 927831143905607708) (lf 9224435001823744327762) (lf 52231030431771)) (node (lf 12685058205) (lf 9371657643955939688476) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 91270269976614) (lf 14564384969) (lf 14564384969)) (node (lf 16980599021) (lf 1125977980355821582) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 112711552868493) (lf 3227941) (lf 7305658333195195957270) (lf 112711552868493)) (node (lf 128105521160329) (lf 918834390481076278) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8043744273325080887326) (lf 57729259986953) (lf 57729259986953)) (node (lf 778273) (lf 6051198663690790535176) (lf 778273) (lf 778273))) (node (node (lf 86321931657363) (lf 3440975) (lf 747687701452734500) (lf 86321931657363)) (node (lf 3288702993) (lf 5829855753602429288464) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879407095822) (lf 9372081013107238862932) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1135039063399416012) (lf 8707809033486695284744) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 3959676955) (lf 3506559) (lf 945864778902454314) (lf 3959676955)) (node (lf 12416622761) (lf 7526983234382605828120) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 141297176625172) (lf 14832804051) (lf 14832804051)) (node (lf 17114521783) (lf 9224263826554996965388) (lf 17114521783) (lf 17114521783))) (node (node (lf 7010483411371519295630) (lf 927831144039825438) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 8043618171436002656284) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844770185242) (lf 129753177489450) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 17114816703) (lf 8707809036785230168078) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 96217938927759) (lf 3309867) (lf 1071939182068645910) (lf 96217938927759)) (node (lf 59926403964965) (lf 1116994973108994106) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 9372026945722454507560) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 8559964864919107715080) (lf 2105561) (lf 2105561))) (node (node (lf 30238650343447) (lf 3318163) (lf 1125990074983792676) (lf 30238650343447)) (node (lf 32439284441139) (lf 8043483056850111528976) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 725164211529007112) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 6124985642184786214924) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 981886983818403986) (lf 981874338628845584) (lf 1044942872669356082) (lf 981886983818403986)) (node (lf 67624193450011) (lf 7600842268271616311320) (lf 67624193450011) (lf 67624193450011)) (node (lf 47834326425623) (lf 1157554856673509398) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016089) (lf 675618012786769934) (lf 16712016089) (lf 16712016089))) (node (node (lf 1351717) (lf 954855490918711336) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 9150566931048665137180) (lf 499761) (lf 499761)) (node (lf 138003407855771) (lf 945863679390810145) (lf 138003407855771) (lf 138003407855771)) (node (lf 3285391) (lf 6125057704176870785044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 82209907356971112272592904) (lf 3506491) (lf 8707601877799440515098) (lf 82209907356971112272592904)) (node (lf 1062952877965025444) (lf 1080976071694614604) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15705161932) (lf 9371864822732938641460) (lf 15705161932) (lf 15705161932)) (node (lf 136905372803241) (lf 9224110701968642834440) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 819742003801809042) (lf 3211631) (lf 891803990382493734) (lf 819742003801809042)) (node (lf 12685058197) (lf 6862963493724590800912) (lf 12685058197) (lf 12685058197)) (node (lf 16174948559) (lf 725164211797442572) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 738667308058443788) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 103914386186381) (lf 954852741401444376) (lf 1126030756914511922) (lf 103914386186381)) (node (lf 1548349) (lf 9372062965723380514840) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 1125988427864424474) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067032763) (lf 8781388847497343172622) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059377319) (lf 981879287706239020) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 7895981169550786134046) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 1157562557281550418) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 1071938082556952596) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p42845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0434f839104da1c048ed886283434a8c01881df0faa1f5c65c87db196a0bc40028019161e074416384f9010a1fec3f18863034231fc0f48c6d0d3e0e4413641a18faa0bc400d8b7b0032068458742f1a54600c40ef87d90faa32dc3eb8cb90cbe102420182f1161e21845e8804b0bf20e4c0f48c7f065e21d405780b1255521d60e691f490c3198c2038409013a013c951803103be4a6c3ea8a850fae32e43ed8cb50f96197c32c840307fa00ec63682c10d3e0e4466a8cf104da218443281f10fda1f9c180882f125e04bc6a3818d0f3a2dec08581310c76357c0d281ad18710bc6951807105e207a402342f18faa0744951803103be1f6465b87d71972197c204840318fe0e3419781a116f604bc05782f510ea1f9441382f124b22f42178c7d90fae033439941a18fb21f5465b832f0fae32e41c687db196a0b1c0e881df0f96196420483fd0b36068405780b117a2063444387e310e624a41788cb325630fac44492af8fca24643a84cb38faa1f5c65c87cb255e30e40a4814b192232cc1ac85eb0f314abe3ea8a850762053464848878fb21f5465b832f0fae32e41c687db196a0b1c0e88a850f96221c1f5814d000632440a383b1187106863ec87d5196e166c19787d719720e343ed8cb509f20b1c0e892a30062077c3e5865108120fd417a88730fc61fec40c88870102044c1f5804f01ba06840e38c38a5474a6c20383fd05061f543ec8cb70fb632d4951866f195219c462d92a9161e4a6c54287d71972196420483fd18da1a7c68d803317a20644956c30103e14aa63318409080e006404f52a3a5461f549528c7f0fb21f6c32c840907fa0c040c88bd125521a1a955c12f16f54aa63ea92a518fe4a8c94d87d719721f6c65a86630812101c0f4823b18da027c0268b0ea54f1f6c3ec82290d0d4a963ec87d724dd4a8e1fe87d50fae345c54287d90cb210246e98731060206446a28bd102ca35ec392924d1be54a862c68754a53f104494ed26903c54a6e3eb87db0d261afa94cc0d106054a5e412892b1031242e3f3890a809b058c12b869f0066013468d52958eaa1124949c91d115b243445652919156246c484528f8fb61f640f4868c90b71fac42d528d814e000a945d25300054a263ec87d70e5d4a1e213928588264a0e449889ea5030b1c27c8084a4ff033c398527d858e13e4380527b871a1e7293cc3930bf21d543ce9277922e49d64958928a4e7146c0015271a4da1052937c2e70e6149b644e884303cd49ae8e781faa4d3210444dc8df1135499e20b8468a4cb1fac410526383d2090a930c7d90faa1d0a92fc7d90fae0c04398525d8aa61cba92dc76f1b0149662fc8176a4af478c48b5255882e1cba6e0cdc11a3609746c952538cb210241fe81910146063a928c011239721143f7c9230fdd213e42791cb084d493e2bc8432a49b02ac001524b8faa18d43335221a4364882924c2d103d209025d1cba3070e0e0c5d44ba397460e445e2524787d61d4c922d217111148d62819234a48736ac0bb524187ea19440e2414d829a000a907c649241e14d291ec649247a1ed291fc64923ca48f649a88e0a4770e7c0ea80c5029e0632919c1d50c0248ca91cc1d507320f042055219879248628d5c3ff07de46aa91bc2c9050548d620b846aa46718a4333523189fa18a4915866708ea48be2d2841e8e3f1f6c284871ea45b1f6c38f522b8bf617f420f52298146034a913c88707d5489637a86d6a44715f42385221840a090290fc7b5240f481c1f5521d83d2092a90dc1db03ba09025bfc7cd0fa22dfa476c7eb11d948660ff831ea42f1f9448c4dab8c92209449588e282df36ac0b752159256218a909c6970cd548460ea860b0082063a907c8e3241b24ac46248e98fd223a4324520b8bea1a8c136849310ce22e647588b8a4130fac8f29207910a24d649b8934901f24944075205925621ca901c7e3122e1d42900c3651e3147fe1e083c70e8547f61b29128a3f71a4436251f985a20e740f4827c9b3336646cd840aa3ef075c2ae865f081547d60bb82f5104e47ce48d8874824f075c09341bf83a606fa8f8c6910cd536ae41583eb0fd22232408cdaf1b56102a3efc8110fbe229421351ef87820dca69fc5410a4934f669e8d3f081504b60eb85ad025915760eb812c8ab315742ac8648a3db151429251eb8f761d228f4c7bb0de121ee49b887aa3cf1a5433547b98f9a18843dc51e58f9a1ee28f1c92b104947863e986ff23bf0fac485890d111547763e787d30d4d476e4958906909720443ef884b03f5232e49b88caa3b3241445dc9371175475e42591d5920620428e9c6590ca210241fa81550bc602a40e151c9a3921092453c8df114d47460fc81e5239f20ec42247e18fc2213a8e6c84f0852472e3f088a8a393229c46f884c90871f8442151c7893e107a402c9231009230e48188c2a38b028400151c38d321f5c3ea83fd07ea0dcc3c351c1887210928dfc7d90faa100c1fa87410e8615ec18f486d85ca07f4423886ca37b1504397483b924620ea8ddc0c5000546e63ec87d70a8a1cba8dbc08700d5224e4918892a36b1f643ea85770e8146ce2a0841ea36319a400151af8fb21f5c39848a1924a228242ec91310b91f760fe87dd109146b62bc8526908f249442351ab83ba0aa28d4c4f5058a19cc37f51a783fe090a8d2c42b08d1) (ReplayFast.packedGroup 6 0x146c04f8b110fae33341c985f9039a197c201817719b602bc004920b825e2df203bc7d50fb6198c20384090a36027c58880750fc622cc3eb8ccd0bf201dc2068417009a00d4279848e80ef4a9c3ea87db0cc6101c204851b013e2c4403a87e3125220943eb8ccd072617e43ec87cb0cbe1964235868700ee00cc01a8c7310ea07a42598c810d3649ea03bc1cd0cbe1964204840319fa05dc057812f0aaa02a42bc926f020501d63eb87d50fb633341c981cd0a361f6466587cb0cc6197c20484071032245c95c8c8100ea2df42cd8335022a044c00280b3013e32f458880070012317c655807703be07a4639803324164b2c239520b857e103420b804d09e6482a03bc7cb080e100c965824a80eb1f543ed92b919022ad432f8409080601d409580c1000501d648b851b0faa1f643ed8ccb0f96198c2048407258633042c680751622027c92b801518be0ccc3a940758faa1f643ed8ccb258633042c688e310621f5c66685f9039a146c3e5925b07aa0ccc62f9261259a03cc08c8c490c3e19240d5807700ea336a92dc7d50fb64b0c66089170faa1f643ed8ccb0b1a496a966c4090806197c09787d50fb21f6c665858d11c61f5c66685f9039a2ad43e5801b195613dc324861f189203b400152c381e2380295cc8190faa1f6c3ec8ccb19222df495c858d0b26330465e8e010cbe102420180f1018604aa95cc7d50fb61f64665832f122e496e3e58750a4af005400b8cb6996b1f543ed804d083600d400b8b1099230cbc0e6859b0162044a28dc7d70fb2146c3984c5b839e17e405892aa8dcb04dc92d451b8fb61f6462d86870fb61f5462d8663196a197c37284710a36495c62487d919964b0c5be83350b36073c3eb8ccd0f961d043a8872f0856246420b8cbb0fca013431184e711ca4b3242bc90d10ad1b9662d92c3003a021c62d87d50fb64b3c55a840707ea08043358697055d146e62d8cb50faa1f6c96787d919964b0c5be83350b3600c455a87d7199a198c32f8659080e100c1fe83f508e611a4002801d010e080495c830303da00ec157800317ca17e41c98c91016632f42aa866b0a361b942194c91839e324295cc7d50fb21f6c66592c316fa166c0e787cb015e4ada65ad2c3004631fa62dd2d7015e1f543ed87d919964b0c5be83350b36073c3eb8ccd0f960c044318c5b0ea2245c3f18cb517ca17e41c992b898b71f643eb8c5b0e5d4b5e3ea87db08060ff418181e918e64b5c93051bd8fb21f5c8de52d78fae1f543ed8ccd0722495c62492cf0fb2332c9618b7d066a166c0e787cb03fe31e41dd82b52561206e48d881aa35f0c0c8d752578faa1f6c55a80030faa1f6c55a83f50ca2102493092cf063a070c96a81310fb2332c9618b7d066a166c0e780310fae33343e592d117ca17e41c9817524ae1d4296ac0a30005222644483eaa5a3196420483fd028e0632967c7db0faa2ad43ec92cf00064b4462480f901f61d12969c36519414b463ea87db25862df43ec8ccb066a166c3e592030fae1f543ed8ccd07fa4b3c55a8003014e196420480a1031a2f941c985f925862df405481cf00621f2c3288825125205d43cc81370ec6178c66352cf88060fd418f9260a48b49141f552cd8bea1922178c2f101094b2e3368752a593073c08b8085258f206c48d87fca5874b0c70092c58faa1f6407880ef0e8921de49b8876a5871f6c3ea8ab500061024201865f02561f5c3ec80c301821cca960c5e30ec61e6295fc69b0f394af60e681370c324aee6d58174a5731f2c3318659104a24a4955879d00621a6c25952b7866a1d4408b92b5923e4ace475881ea55f03dc2ae52ab872605da6dec0a50a4532de3ed87d5196e19bc6de4cb78fb61f5465b8caaa43b101c201921ca5471f6c3eb86c0a537192404087e711cd1ffe6c988e08fcf1f9c3ff52898fd6237292fc9051b2724dc4174c91822e4a5c0bb4863a512364c0268c9118da497c431528b844e07ba648c545192149be3ec87d508060fd418f85830e81496608c80a1020547d63428242992337dc3928dd498db1f6c3eb87d518da32446664cd599aa1cc28edd269082538063ed87d51b832ad40014dbd8cea317a0f7c1db03dd364e3ed87d90fae46bc35f866919ab1cbc0648002996f19c462a4cb58fb21f5c3988cb381a21cba654c6490eaa485c4724c918d4231d2636c7db0faa31b263fc7db0fb21a343ea8ccb16fa317c6558675001a33ba636c69d0d4631ca0d0c7db0fb2198c32f846b0d0901360d0929b0faa1f6c65a87d71972013434f886318d9013663f8207009a1f6c3ec868698ff4a2494d81a11b261f643eb852918fe379c9378bd098ff4a6c6ea81a11b261f5462d8c7f05de154c6a34c5b88060ff42a983029873118c20d4bd1882a2dee93481e4961f1f6c3ec82310d0d221e3f5880290eb101c0d087d525361f5c65c87db196a0ff41438c6d0d3e3702026c1a125360134431c3fd080e09fa178d2af0ff901360d0929b0faa2a143ec8cb70fae32e43ed8cb5080e100c636869f1c0219bc3388ca918b6092c00c8b0f009a2f44023928a834306843ec87db0d0e1f643ea8cb70fb632d40d08c5b0ce20bc454288618d3219aa178cdd31b7a1f541fe83f51c0a0dd41b18c9083434a8c01881df0faa1f6465b87d719721f6c65a87cb034232a427a866f05e231b40f491ae85e3)) (q (ReplayFast.packedGroup 6 0x1b96228802286f3470c1fa83fd06f21b922e0c5c117c62f1c0a18b9e8b8317046198137193d1b9632c87d90fae1f5432886e510ea178c3f28a63104a1cba43ac7d70faa1a643c348258a3a000a372c6e50fae1f543c446e58cb20ff4204818f0faa198c20388250fca327c5318873013649045868c33026e340401980350dca21d414186b50cd521ce3ec87d70cc61964269847d09061a4c217872f082e12ca3f6c0a923591f963f287ed06ca0d9c6d748258fae1f545f38be3178e1dbc3f287ed9b8e0d846ed47eb8fd620e23f2cd6b1b020d8c6b946e58fae1f5463a8c0518e21b9463447e38ce20ccc346d1df0e01170609e8135188d146e0648ae100722c1a064c035006e2eaa03ac7d50fb601d45f2851b24a6370203bc6c718da346a03ac07501ba1f5c3ea87db199a0e4c2fc87d91996197c204840300ee04c42e08005019232f42c98b7d0256028c70045938b26073419a80b3022e4a5c0b940c98b8201dc3ed87d50192331c03a8e010bba178406e87db0faa2ad432f86590ca2102420180a323a604ac2aa8c4916fa038466085850cd6114423c841a8b8301dc3ed87d50192331c2f0851b156a198c204840707fa027c5888e0123a63124335869308f611e41418cbb00d2013463680531a6504ce32f8651085e1612064c7db0faa03243098cc100ea037432f86510c2a32ec1fa84090c3231240e384d30b0a14443eb8ccd0bf201dc098863d009e0184588806518f20ae409987ed11ae17043b185b30156058c0af83fd06e904ce03a80dd0fae1f543ed8ccd072617e40e6840708060ff41fa87f91046020c0b98005021647dc5be40c98fae1f543ed8ccd019232843b78132819303241fe83f506e904ce03b81310fae1f543ed8ccd072617e43e585bf11ae1fb44938798819316cc3eb87d5026501de03a80dd0fb61f5c3ea865108120fd40e18c4900ee331c09b80c91b0204ce34c878481931f5c3ea87db199a0ff41fa87630ede0ddc650407780ea03743eb87d50fb633341c985f9039a146c3e586630cbe19642048403019204cc5be812b015e05cc41588630fd224c403b879c82671f543ed87d91996166c06487d7199a0e4c2fc81cd026632f40598173104e35cc3f28725118e14ca099c7d50fb60fd4328807501ba10240e18c490fae33343ec8ccb0f9619642cd833501c2330428c85e30ec60e4c2fc8799240624a2064c7d50fb60fd4328807501ba10240e18133189101de34d84b3072617e43e586590ca246f496040758fae1f543ed8ccd072617e43e580750fc624a495f87db0faa2ad40648003039a1f5c3ea87db199a0e4c2fc80750fc620940bb80af0a3633f403b840307fa4b145be830318b63202064c0c90faa1f6c28d83fd080e01dc1438c7304c609a46c340c98faa1f6c03a87e312521f5c66683930bf21f2c3ce407780ea1f8c49487d70faa1f6c66683930bf21f2c95f80c900ea1f8c46287d70faa1f6c66685f90a362ad43ec8ccb0cc6196403b84b3081a105c65e85930d1a14d203bc0750fc6197c32c887300ee32ac7008cb510c6155265ac0a5015202ac69c81651a9932ae03b80750fc621cc41287d70faa1f6c66683930bf2073428d8ab50cbe196467e8177015e31fe2aa8c5f8152000a03bc07700ea1f8c49488250fae1f543ed8ccd072617e43ec8ccb0f961e6463f8cb516fa166c62f4c7f8ec61f5c3ea87db199a0e4c2fc81cd0a360ff41fa817502620ddc9698d0a98bf1f543ed87cb00ee00140e687d9199632d45be8335022a207c3f4891f0ea121ce02689290fae1f543ed8ccd072617e43ec8ccb0f9632f42c9879d10e6231441285f9039a4aac245853490e71f6c3ea8ab50d1b02cc62f40c980ea1f8c49488c50fae1f543ed8ccd072617e428d87d919961f2c33186591956165c0648cbd0f3a1a6c20e84b3009a103c63685350e6607a434640c98faa1f6c55a80c90d1a21cc64080b118bf2df40018409080602bc32f92c502551a3628d87db0faa2ad43ec8ccb196e1a346ad8d1702ca4a346bd487380ea1f8c49487d70faa1f6c66683930bf2146c55a87cb0cc619640f48c730f321e7434d8c6d10ea12cc00185410ec601d43f188250fae1f543ed8ccd072617e40e686590ca20ff41fa837519421dbc66385e30262029c0ba82631aa503263ea87db0fae333403a87e30fb2332c1c9887303be317c6408ab518fe4a3c0f48003196e03246a24c7f8fae1f543ed8ccd072601d43f189290bf21f2c3ce87d9199621cc0ef8c5f1902073441292ab156a101c20183fd07ea31cc1318003019234f262fc32f05e901de3ed87d500ea1f8c9058cbd0cc6101c204851b013e2c4449488250fae33341c985f90f96197c201879d0d363374057812f16fa02c46408c7f00ee11cc20b804d006a31b466d81e9000e317a63fc7d50fb61024201865f015e04bc5be80b11902198c203851b013e2c446558c7f24ae07a40198c7299bb1f543ed8663080e102428d809f16221f5c66685f9039a1964955803510ea12cc20b8cab0aa61f543ed8663080e102428d809f1622197c201812f19ba00245be520b8faa1f6c33184070812146c04f8b111252231441287d7199a0e4c2fc81cd0fb2332c3e586590b261e7434d920b255614d401a840d096621d2905c7db0faa197c2048403015e02cc90552578faa1f6c33184070812) (q (ReplayFast.packedGroup 6 0x7341c2813d02e5200e0d385bd251220e2400c58f01c2044a3f4c1cd071e00cc0bb47cb8f9e17c43ce4755814a47b2372c5a30255196600a80668ca3213c0fd4579a53a104a2acc3330441123e24f80448813200c178c89111610a1e48780c991d6200203bc2c709f20202026c0c90cda1b943eb87d50fb2333c3ed87cb081219641fe804d05e20a1c0c88be7091e2e0419a859b0eaa246448d87fd121201dc954868680ef0734002866d00ea1f5c3ea87cb080e0ff4589801d058e13e493e823b00ee0212247c7d70faa1b9432c84090192013417884630fb22aec32f8403091d0a1e064804d05e2118c37287d70faa1f6455d84090cbe196420182871702123e0958c7f0e5d0a1e018804d000a032433687d70faa1f6466780750f96073c19a859b0eaa246448d87fd050e4a0458942878fb2013406482f10fb60064343407780661a6c1438c74809b032433686e50fae1f543ec8ccf0f96102432f8403025e2e042ac80dd118a01343ea87d717022aec204865f0cb20ff4946818d17ce02cc63f8cbe809b1f5c3ea87d9199e102420186e50cbe04bc5c0859b066a032433687cb0eaa247c475881f039e156406e811505e2245c49588b30cc6196420383fd081a01dc20b8cb9091e064404f8be7162632440038035190631848fc804c891f01d427887d70faa2aec204865907fa00c4946818d17ce17dc24740778fae1f543e580c90cda102420186e50cbe04bc5c087d9199e156406e88c50cb20ff465f80b317ce01dc0c6455985e21f5c3ea87d90dca197c0648abb0cb215e422785590e5e49cc2aa457985e2197c331865108d646f42c285598fb21f543a042f18fb203243ed868481931b943eb87d50fb2333c55d80750812197c32c840307fa03240c682f1025e2e042ac8cad0cde3514677810b251a356a2acc7d70faa1f64667840908061b9432f82f1025e2e042cd833507fa196406481910062063455d80750f96198c239840d0006053c66487510e5e245c20b892b197222cc27885e9091d0bc61fe86e50cb21024064818d02621f5c3ea87d9199e2aec03a87cb0cbe194420180050006053405592d1029e029c6518c4b199204ac1d881cb0c322e0419a859b0ea21cbc48a8555126e1034417882b034e32b4070845110e503263ea87d70dca1f646678abb00ea1024331865f08061564064812f08e62e04656866f1a8a1fa4677810b18be356a064c5590faa1f5c5f381cd0fb2333c03a87cb0cc6197c0028579066a166c431866f0ce232b46308469003203245898031058e13e417848638fae1f543ec8ccf0af2166c19a80050ab22f9c0e686e515761f2c204865107ea35143f487550166247c65f88eb103e045406e8003015614740e18d7b199204dc6254579800a15643eb87d517ce073437287d9199e01d43e584090cc6197c2018b810256218c2348017003603245898c6100620b1c27c8671066602143f488010af223ac661891f2541218e20484030dca197c3ea87d7170204ac2ac87d9199e2aec03a8cad0cde317c3f4c7d70faa197c32c85550fd232fa2acc7d50fae4a9464186e50fb2333c03a87cb081a156465684f50cde165c4318005089222bc475891f0e99218e03a87d70faa1f64667866f0812198c32f8407080604bc6778b81001a00246308b13243a027c24f804a8ab310343ea87d7254a320c5f386e50fb2333c03a87cb0812198c32f84030ab204bc2388b8101920cd42cd803110c632e402584f10bee487463086710eaa245c568c92b1166123a431c7d90fae49522acc7d70faa1f64667855906660cd4630801b1701156600287d70faa1f6466780750f96218c5c0859b0ab219c4630801916261d4403a84f9058e1f5c3ea87d9199e166c0e68919123e246c47587fd103e021408b8035016632e420b8cbe8ab31f5c3ea87d9199e218c5c0859b08a200148de81cd0dca01d43e5865f0ca235146f987550166246448f8cbf123623ac20b88e5103e32e408a84f10bee03742ac88738b0a330a431c005039a1f5c3ea87d9199e01d43e5801700362c4c63082c709f219c43a789190e5e246c20b87fd197200d4042482b89ea19bc2cb92948fd335146f1852d1be51b963eb87d515761f6466a43798bf24aac412879c81931f643eb86e50192218c92e87e881930de40648077814e20aa026c7db0fae01dc026482b800604ce20183fd03b646ba064c6590dca0ff420481911056032493087e924de077433587d90faa1d043eb872f082e11dc09940c98812100c32f812b07fa19640c887db0fae1f543318407009a1b1c6368d471abe346c064887315c2027c678810b15a12b86228841a90e731b46fb8d470faa197c32c85551bce14b45ec803918dd20ae1bc865108120fd405585dd02b621cc0e347e98cc61964259869325451b963ea840908060de41fe840704fa24a432f81db0006029c095865903222c1c5708b31039a1f5c5c085f9072604c4141869b0f961e7449887e9105605d405586630dca0014335809f0d6a2b4401a804c960f0de41fe840704fa076c00180ab014e35543928d5895c304241fe840704fa0de449481db000602ac570810b0dcb1f643eb865f0cb21cc439791f90aaa1b94675872519d12b866a087251a8524a60ed92d4918b073c19a859b02264ad43aa48758bf20e4c3ce8173104b24c43f2c8eb1055) (ReplayFast.packedGroup 6 0x97c6e34cb999722382636d1bd18d94a5649a87b4a51f07341c7803925754a260f4827ea50b1f9c41a5281841e07e293ec22703d92c3e587872ea3731f8447b4133a37204cc3354c83890a104263cc3fd07ea320c63c8372a4db49b4208527b841e07ea93cc9e513d61b344e8527394421b2c50d526f83ba19aa930c0f90385497693a88e0a4b732d4143807698d7376c8da8c6aa4af24d48f252558fee22a2929c31d04094926485893ca487089c1004e058d22248a3b8cdf11bd610e4702404d8ed61dc402652418d26129423f523b87fa1f6c3eb86930d82101c35f84a5124609f291bc439246b10449418424a43b1a4c23f521992621e72908c18b031e0e7c06b520b8c0e0e640c7520387460a0a8fbc2cf0e3547b61e781c4a3bf006c1a2812ea3a716942ce842ca387177c0558524a35f0b3404f51ada4ea489a8d4c3c506e5399e29485229c03155c294851e9bef177c05585269be71bc427f922c999b095c6664de786e61e326f1c39506e534561ce82c90815344e68a8d130815373e26091d90dfd3706396878a9aab355416c841b1b5f14149164d878b5204aa6c0c2d50e3535ee7d0843b1c5d35ce21d8e6a9ad713fc2174d5f845208026add2070f6d356619f82489aab1c7c16c82d503d9354e37682db00d508e611c8d4d85ee07ba6a2cd45008913262648453085d351e02282c91a8b0e8c13f4d438a821072401c619100535061078e1e9a7b17142e886669a7320ec6774d338112010a68dc2f90e69345e1318efe9a1713fc38d4d01914e109a67ec6f50cf133c6225842e99df08340f14ceb906e0faa674d21712753376460864899b721f49134cd584be079a667c43f084d333610381ec9997110c7334cc9844e07aa663d28b044e0bf410082030792102a1b8c1ad00cd0dbe1b78370998b1a543c6878b0f821e8c2054cc385ee08940f74cc18a0e02721b8c371081532fe2d780d6997b18341d38b109977245c65cd2750f312f8e1118200895b12b420f493784be24da570c43b084d24de10c81e292570a9410049258f421e2a491c1db0cd5246e2a9841e9007072c40147e3858a1f8a489c1cd248505be0e6816e921b13dc5f14379839a0de2481c7cf24f123ee3e892b691e317b495e48eb867248622c9c5f30b2521d60e688749043165441048c58fa22312222c4ef088920060e78800905717bc41548df8f9e2b82469c7d124f522460e692aa8ea71f443a9474f8fa21d3a3a6c7d10e9905d60e6817482e707340b94171839a05c20bbc1cd02ed1ed63e687b48f6f1f343db47b18f9a1ec23d9c7cd0f6501f60e8807c80ff074403f47518fa21d423cbc7cf0f2d02160e880848103074404046fb8fa61bea37cc7d30df11c063e98700822f073c08b4111839e0442089c1cf022504560e781148f331f3c3cc479d8f9e1e723cac7cf0f291e6e3e7879a8dfb1f4c37e488191222202434c89110d120b6448882c915f23ac469488391d622ba41bc8eb106d205644188148fef220c3fb481391be204a405c8df10151fd646f87f49183243446048b7921a22da432c90d10c9233e48d88ce918f246c46348ab923622aa43cc91b10f1236649588d8916724ac459487d925621f246bc93711ad2026481880891df244c47d48e7924a23c23f8c9250fe1239649188ee8c93239c32448e391ca1922470c8e30c912236470864887d722341f5488b91160faa0d2c1cb0349069e0e581a68353072c0d441a38396068a041c1d1010506ae0e581aa98f31a6463c4bd989ea2f625d5c7d717552f1e0ec8bc696fb07645be46e583ae1b9265bc397246d1f2e1c687ca80ef074403b481f8bda207a65ac7d324f932b62d2923499570cfc924409f83b2027a04cc1d9013102760ec809c831b07540c6409b83b2026a0c5c1d5031506260ea8188831f07540c741c783a6071a0e1c1d303851c763ed871c8e371f6c38d47198fb61c6238bc7db0e2d329e3e991a8825f075c097412983ae04a2095c1d7025508060ee820084070774101420583ba08120f6c1db03d907ae0ed81ea83e3076c0f841c183a607020e2c1d303891f263ea87c88f571f5c3d5446f83b211ba439c1d710e53296300923a91db0e8c908485592362152447c3eb0c9223b44474885910a0faa651c3eb1122223a650c1ad00d1327e043804685630a6c14c90f6855b0ab41f882b0961f14a420941a1961e0682435c93710d53246942842499071f5c3ea878698f31f5c3ea8c7891a3230448688d09903084c0fd4c7f8bba120a63cc5e10f0901d63ed87d700ea33143b48c9898eb10a436b88a39202228a639d1c903f92406489890098e3211c44a4c6f8e461c846e74c6d9bb631ae3928dfe98d315543974c61814e06b40b047dd8fba240262fc01900d1316e0d6806e91ff249447f4c4ba39a07f2624c7651939301621c841097cf014c02a8c1097cb329c635869f194920860e680b30662045a178c2f110412f8e00482bf00664b225ecc7d3058a19cc38041918cc219541cf8190978f0b4c04d446f8a1a0b6c04e446d88da19742374bab874e1eaa5c0c5030bfa199a37fc7d30dfd2df6285809a962307540c84b0785a60a0a570c3930f3524666c9881690e703dc19d86e490c7167c31784fd0ccd20e634786f0905f19f433f80209057103c27784928fff19243ff81aa888b16442078444903f)))) (q (q (ReplayFast.packedGroup 6 0x1b240ec81d31b7e04d457b933b09da310436d8c3a9b7f1b240ec81d515be4cec2768bdd0db62f4a3c8c3670cb60fec3b187ab03a607549c68be10f2236fa9c6c1350bf231129c5c1d303aa075c5a18135165132a63e883350b3632a29c4c6c903b2074c0e481d503ae30ac5848c9d177e2dc464d87cf0bf20cd42cd8753123a247c485933b19321b6c649862309da23a29c3c665080a19fc9164c4983a6075462485c0a70b1f9c4454c498cb60fec3b187ab27064c746244ceb81be0c9c67581aaa707074c0ea87750ed204ca98ec1d303aa1d9c03ac0751861030e061812aa52f4cb41fe4dff880a0fec0ea81d9252d24962fe89249b4718046ff4ceda6ea4c725c6c1cd03a2072c56980171719338e6d18ced041e338a6d1c20d0432368a9c0c605074e0334588537f8c02063a9bec0fd0c66070a9bdc02301394de62a3854d07f94dde24e8480a6eb10c427e8432a6e70e741815371978e140428686eea6df0e94164827ca6db1a443c6536b890213ec24153698d221e7c3c5536791ce20f29b2c45108614d8e14089f6a6c302ac2ee8526a6bf127c23e51bf89f6218c29391bf0a494d5634b84829b8b3334693c629090134269aa8d2708ea342401480271b8934260ec81d5008a1c94684535b83b207540224d27a6b6349a69bc7bb0dd1349e9aa935f1a4e00bc69087210bc234da9afd355005600b46e2cd690bc21c846e24cf799ee00a40128d26a6b707640e98068a6b307640e9935789a601a28e7d1cf03c54a7e21d820d253d4d560ec81d303aa4d5c9aa935b005e00a49ac840107f610141f98d130bba33fa9aecd770876337a9add35726aa36e42ee8d69004e341c0ec81d503a64d66022847500d14d5e015802d1ad217746dc53559a5e349c2ee802f1a414d4e3ab8730a6a3206c444534f8c4a0efc0d4534d87261e629a5c8931076104c05a81e496f702cc0588b7a99ef33dc0168d06a6931d5c34553478676080a98bc501262d4d1619f833704054d0e13c81f098c306b463080a702b24d063008b10850b116c217428185020fe4142533f866e07ba99ec023003a167c28583fca38312e48e0533b858e13e437f52c7866a166c08a92c701054ce602883bb03554cde1d281f0a66b13cc2f788e2a6670ce416581ff04914cc619a8750a65f18e40e3532d8b4a1674218427184ee09c41be532b84de09d41be532989a611fa993d3091ad61c72992c42f0866167c23953238a1a0082990c69709b211fa98fc20307920cdc026531d88e610c298dc3d30c72071298cc5ff0f554c5e166806301354c5637486f126270b3c9165311885e10cc978c62725e14c3e31991eca61b182c588530b83e20cfc0f653098a121c72983c2a504094c168b4843b22bd4c0e30183fca60307b41ce81eea5ff18d43e452fd8fee227297dc43b08214be60858012a5ef1a0c12552f58c5218bc29352f38bb6149a978c59f0ee14bbe24d844d07f94bb61e580fd0c66071a975c6370c721bc2974c2d1072e0df2973c1d903ae089c00e52e5a55a1552971c37502b134e610681f91a72211291dc1d903ae007291cc4ff0dbe0b3c38e5233887219e421288a711e948c62848716a43b18cc0e0481581d610a440a88a8a37f16748dec62f07f946d63dd87409c13021c64f80451bff0e8c0c64df18dd2018c3754deb8d3212026edc69f1a79375e054857b0a45087642d8ca3061608726eac3ad0646489a6e9c5f924ea478c90a879b02ea0d9c1354dc78bf200e43518175104a1e6a6d3c0f30255366e19787509a7b0b0437e4171806a05c268ac1db0005333624e921c998f0e9435e87aa998b16bc1a4812e98f346e40fd4c6f8b3e16b40814c6d8b5e04aa635c5db09012f16257841a961f1c0c5878b8187a21ba2587c7030dd9218e2fe86030a491f6e34b84a308fd08be1178315040501360268d148fb3013466347d7809a33123eac04d1a790dbe026836e8ee301345c04667809a218a331c04d2461102e02692328807013491c43fd809a199a1bec04d08150dee1bd83ed06f90fd609092cc809b013434c8c788343121425a847e82674adc6224075826e2f12026c40324761f643eb87d507fa0fd402687230e82375463791b5237e04cc8de872f03421a5c28c83751ba6375c37a8074880731b46f584030fb21f543a085571bb61c946ff91b51be21dc42139283161d100e6368c6b1b8e37c43ed87d90d0a10d434382070806068441e8da71142211c33184b508492dee5bd84128cc71f6c3ea81f9052a0a24704465f8cf2333435444038fb61f64331865f0d0e1a14103846b0476366c20181e2961f1f643eb8b0ea5c30c7410152df8b0610ca96ec9e913ca1a7c4e752db8c4a0efc91e52d9877e1eda96bc9350f6d323e5e68c37026a323a969c0ab0bbe056a968cb85180204f45fb52cf8cd21e140ab8786a59b021c00f4ba78d3a2e9a965c17500ee4b163f38828a587485c3a852c1872617e40ba87e512621e6295fc3350b364af63a992b98dfe242c48e52b7993a04d45f052ab8256007a204c409088d4aa690b88e2a54f23a448f8750a54b05e405180d8a54723bc3544c8d985230740718b3a99171d9c6194c879916321c3658c8ca543127c23f529d80124b2294bc27f008538362ab84269c131bbc7064d998b0610c2203c3bf0f69100e91d840708060ff41fa8e091b32) (q (ReplayFast.packedGroup 6 0x1b8c335416783a607540ae807b1afe1ddc0ec8bb90ede1da457b89c5188e059c5d98c3a9773074c0ea815d00f635fc3bb81d918562bb44dc876702ce30cc6128bb38dc219aa3bbc1d303aa057403d8d7f0cb60fec3d58c450eee30c20b3c28903b2074c25a816690431a643c6416780da059a1a8c6990f15059e02a8d20828b49d43cd407b82ce051403d416780f6074c0ea816702762e2a0cfc6950f1905ae19a859b0ea5059e0a0807b83a607541a88c2b02ce326403d83bf077617045d98c7680f707541a88bbf03a630ac52d8665080a059c64c871b02d64adc1c985f90d92075c5b888211936166c19a8bb903b22c2403d81c9033e170431287b7127e25044748ca309da0ae464986df18ed067e33284050e36076458481d3185607245d986db18ee324c15c862309da223a0cec62525b1066e65d875282d70fec32d91e70f55059e0eb835116e2208464d859b066a2ee40ea8bbf03b22c240e98c2b03920fec32d8405058e13e40cd92b70f5606740cc838b071e059c0b58c7b18ce4b24003928918a1067652d81d3185607541df85b50b8106660cc84f9058e223c1f5816902da03249598077032a044a0ccc2c7033e06740cc83eb01924acc621482197720d440eb8b7103aa076458481d3185601ec5ed882106620c9c1968c51190a31ec9c3873b1932170427c862503ae2dc40ea8bbf03a630ac0e4872b0e52325495b85f30b2a32e25dcc35114b6074c615807b03aa1f343e78cd70b8216d495b482186a22f7c5ed8bb903ae2dc40ea8bbf03b22c240e98c2b00f607241f59227256649d45e08c51000e20845de8c9497830d445ef8bdb17720764584807b270e2f0427c8c9897bf074c61581d5077e0edc2e0873b19092f6e0ea8351177e074c615838b072631ec39492b69783075c5b881d5177e074c61581c907d6489c9599275177a32542f985950166223c0cc811297434acc064859917412ef639392b70bf21e625dcc1d916120b0c1638c51270e32625dbc1d3065a1cac60d4baf83a624cc3938bae975b074c0ea83ad0766307c39d85c086ab0cc4161800707d62eb406483549767199420286dd0e352ebe3cc8c449743002427b811706ab0594042435182724e2c20081d903a607240ea840503ae2e5c56f83b106aa2f841a887290e4e2ecc06d8bd507020cb405a859519a62eb45d0938717ba0b1c444881b23e6045c17a80050012077c97b8bc8975b001c1619351022d0d460ea835517c2074c5cb83b1271619942028bdf066a166c5d6922d17ba2ebc1c1838106a22e945d98bb7174219c46e84bb787f610149444baf83aa076456f82c70b360cd43e881c9194624849984bad83aa2f7c3e8865b07f61eac0e98b970762076456f89a503921994202866d23ce1d4c38d892117ba0b1c651838307022e945d992890d0d16d63bc866a86ab074c0ea8b9707624e2c1c3835517be0cd42cd85b490ef328c49085b78b364cc22dac7cf03aa076456f807b03a6072433285b50cda1d4c48a8921126a328c15f82b9058e2e945d78bdd1b021b7436487b30b8116d63e781d503b22b7c0e48665080a48b46548bdc86ab0e1c3e7878f03a607545cb83b103b22b7c9c5807b0392199420283550f12170470385b5245a380c5ee86f5058e1ecc49c894124ea328c3cc832d0be22ecc3958bd48b6b01ec0ea81d915be16d46798009000e2f243418ba08b6b07640eb85b50d0600722dac1d903ae007a1aac3870f9e074c0ea8b970762076456f938b00f60724332840503ae1cec39c8bb7020a037c1938d610f761c6c5ee8d51058e0d844428877062101ee0e981d503ae31241aa873b0e72041403d85b506ce4e2c2db813517b62edc0728d508b6f074c0eb8105183e30fc0718d508b6b074c0eb865b07f61d8c3d581d903920754332840518562c2464e8bbf16e2325c64287cf0bf20e4c2c7861f064e0edc3ab922d19320b1c27c888e80f71d8c32983f30f92196c1fd87ab03a607240eb85b50b7216dc5dc879100ea1f3c03d8137175a3234614858f11ab238c3c9c8cf0ac501ee3e781d303ae04140ec81c903aa2e2c56c8bb5177a037c19383b70b1e158c6ae88d511961e4c9328885111a01ec08a4bb983a607545e043559892196c1fd87630f56074c0ea835517722f060a1813d0ede2e725dcc7630ca60fcc3e481d903aa2f0c6df8bad026e2b6427c84ed17821b6c5dc4dbf8f22166c19a865b07f61d8c3d580750f9e16dc2da81c9254d30b60ec81d315da0b1c6164bc383a607546178137178501d60e981d500e92eb60ec81d315da13e42768c2d0db630923c8c1d303aa075c58f813716750d563b1865b07f61eac0ec81d30392199420281d70f2248b49c4835518562c2464e8b71193632643e7819b87260cd42cd82c7175a221c9328ca30336065c621c07702ca044a1aac1d903a607241aa835f271604d46218c4515ee36fc620538983b207240ea81d7177e2f845ef8adf16522f741aa835f1b7f1f3c19a859b19530b1c9584bad92421d423c8c7630ca60fcc62487c90cb60fec3d581d303aa19b49c4836506aa0d7c3c88bad17a72f7c09a8c42975b4e2c0ec81c903aa1f4419a859b0ea6245448e892110ee242c6518dbf19524e3c09a86230c3e066456f8bd317b60c4415c86e70e7e2eb29c7c6c903b2074c57b933b0572310436e8c109b7f) (ReplayFast.packedGroup 6 0x2bdc1c2807b0d360f9458584f904d64b4435e8c37006a17dc25d890f1172124225dc1d903a62bdc27c840507e61c0444386710d922fcc249c1ff055509ae27c803304d6219c90a80c9120e02143808005000e19b49998bf287cb074c0ec8af703aa1adc35c8c37009200d4683435583b2074c0b38199026a2bdc03d81d50fa61f3c5858c450d6e1ae461b8049006a33420b6c1d903a6059c0cc813515ee0b1c585807b03aa0afc96886af138a19aa0b4c1d302ce066409a8385271607240ea81690c82163c2ca859b187e30f457f8739176e17046518baf0e4e4e0a0b4c1d302ce066409a938b00f61a6c0ea8169064e0cd41968c1f15fe306c39d85c10e5204cc9c6938311be249c49a87b50c3a1cf461f416983b2074c0b38199026a2bdc1c2938b00f61a6c33081c903aa19944458ca3244e0fac43288b7121624cc8f192b3174230d41f2835502da124c447938d0bee05a42f98c8f022e30f435b8005082e2c2c239866d0d19124e0b38199026a074c5f98c3503b22bdc1c2807b0d361994202863b09761bf458586810e3a124c099879b0dc61b6c36e8be71875124e0ec81d302ce066409a8af7070a4e2c03d869b03aa1ae435b92d1186e00cc13687e916f6124a25dc04f03a6059c0cc8135138a01ec32981d50cca0fcc36484bb1876138c2158c3f0c3a17048f887c882db07240cc8385244e0f9465189331116242c3f381d903a6059c09a8af700f61a6c32981d507e605b4040863b006600d49688c8f0d7a1aec0998b0b0f36221c3b186e30d921f221f2c1d903a6059c0cc813515ee0e1403d869b03aa13cc27c8c8f16161adc35d813325a200cc6e9419982ce01ec0ec81d303920754332840503ae296c6158b7116121acc1f2879115fe1f442cd9369160217041df8199193223243368b0282db222c44787e702da0202464c7d10d36240c3a98c9d12421ae465182bf18cd1e460b38bdf07ca1acc0ec8b0903ae2dc40e98c2b14b601ec34d81c903aa4da458085c10f9a1e4464c82c70332328c3208595126632543ce872719391e4603d8a5b16090f9635981d91612075c5b881d31856059c03d869b039207541f28327066a0cb457e8aff18f61cec2e086250e521cac0998c950bf21654059879d06f224c4019803511d2319c64784f90d763262359c38f07263274633807b0d66296c335468d858e13e4346407983a607540b3807b26d22c341a8813713722c042e086170f9a076457685ed0f2207240eb87270e52036c6138c130b2a02cc196807886a3059c586879100f64da434d81d903a607240ea81d713322b645c58b010c3217043e68b130e4e1ca406d8bbb1762179c2ca832d016a01e66a585b90a661a4c1a888c9241a33e493288e100f2045a589c1d303aa2e2c1df861900ea4c742f58b130f292c3603d936902ce1a6c0e981d5027a050c4c68b010b821dd430b83b3161a2e741c3879716274a544934b0d83a6075c0ea8b150e4e1ca406d8b93171202d46a54b0b83a607545ee813518812c1633284050eae2c0e416871c9603194c1f9882d0f912bfe0b38aff193504ce0b381d303aa04ca57fc1d303aa2f4a57ec16703a607546428c1d026e2ed2440c8811265059e03d936902cd2b562bb8526924713649aa4887858e1bf242ec82502e920b6347866a8a371a4c1a8c4a50901059e0e981d502ba0d446bf407b83aa20b40ec807b04ae010a03dc3fb080a059c13f851b00f6074c0ea815d03b2196c42e87ab1afe221c4918ad50ede1d9c5864ad596161dd458949238ca60fcc3e488dd83b6484a443c07b03a607540ae8d7f0a3635a40ec8b0906c635ba42ec16707f6101413f87798d32248a0b3c82d0062146c03d81d303aa05740b381d915fe2c0c56a86190ef217b41c281750ec6208c46b85be833f1eec0cf482d83a607540ae807b0a3610141fd82831afa35a467f826303b22bfc58187790ec62b541c285ed02ce18640eb8ac30d3216fc46e882d02e602c40598afd1b822c023bcc1d907f6196c3d58d7f0ede2c1228dc07b03a607540ae8779090a0fec32d83f3090211f434c86970f5635fc97f935b1ad235f40ec81d507f6101467f8283006a098c28d8ba50ece2ea23bcc1d303aa057403d8d7d1ad207643bc825704c6010c67f477983a607540ae807b1afa35a40b381d907f610143bc82830062123c6ba8c2519be2f2430c8bc1009e2ef49ac8d7725f6225c42e88ef04aa1aac3548bb900ee221c46e4bc980f6074c0ea815d184a337c6be81d9080a0fec3bc8283091e35d40188d690cc219940168d2126b235dc9ae846b25f62f2444b88ef0d561aa42fc92cb070a3222612c1d303aa057403d8d69080a0fec3bc828304fe2f040ea81d9091e198433281d726b24b3400e823b08d12f8696280848ef3074c0ea815d00f635a43bc8bdb83b207540214bc1805a34825dec1d903a60a240334bb98bd61dbc2df4bb3847607b23bcc02919fd1dde3ab86848b6b1d5c34343518e4635ba0b3c07b03a607540ae81670eee0d443bc83fb1afa074c20285b51246359413f8d6904be26c21a8c35102cd208619a859b248d1dde410816780f6074c0ea815d0ca60fcc6bf877702ce1f24371c6e30ede1da462346e3991630aa0b3c1d303aa057403d8d7f0eee059c5d98c2b137230243b386e318652ece0e9876f0ed227146088c470dc7))) (q (ReplayFast.packedGroup 6 0x20ec0f252ef804e422a972d0070146427a96dcef1250302ac7964f2980523ca28e7c20f239e4a0296cc02f1de14b4600e8b7d00454b1616a922ca4cb499449952b7994e4ab610f885b12214a9e2458c04a54716942d492cc994b3294241529591be42228e0c4b92382228c912528f8bc2120a0f2c2ef03c94a2639191a0a5071d643a0527b841a49ac0f25247805e41ea91ec723005e420291dd0c90e46435291bc2ef1ff948d60169128a43f00ac016908aa3bf00b489651bfa1b21c8c87451bda2ba1c8c8c3518da2e21c8c8ce4d37890a34da7abc29918eb12e463a4eb3805e426a703c02b2155380e89e90ab06c2459266ac2ef19a9375619b87469ba70c3493d4dd1810e00726e3c087008537162b891b49b8310e46dfc7251d49369e21d92349aff10e473c4d7d8e4646326bbc7231d6535be3918e8c9acb3a946b0c7231d9135763ac85b09aa3436c10990be9a971dec3a04d479ed600bc7c84d37890612d491b4ceb812a33ac05f80449a433e9467cc7231f8533ce39087251f5933ae04a84fd003d337e0a7804499af10ec646c52d19191abe04386ae99a710ec2124cd187da0fc4663c27f18d91abe96686af004133060438d47193d32ee642801c99734a8c44b4ca988763242652c087192618b40344c9d859a0df264dc10b08861acc97e80129933451401790b0992f00bc8174c95887e086497c4c93810e46dc0348c8f879e070a646c4132506322e2af8426991314b42af8439250d3216093812b0b5a008263dc59d0aa931de32586550b0931b602180470c160632258c4b107f931ae0bc80d498cf0b5416d804698a3120c23f86270bfa178a624c0431982012a623c45b004531161ce827e8d57079c35588ef107d310e652804a988302540234c3f830a012a61ec151186530ee1e88742986f0f041be4bab89322eaa2b9c4cf0ae610ca61ac455003d30ce1cc818c985f120c9b591bc985b0f3c3784c299ebe3d741b08f56984b0cec0954c1f808a0e8c0234c1d879e071a60dc2cd0139304623a851e80930e5c0244be787a21f225efc7eb12412f7613d827306f92f4e3dd8742979313445e1c483262211fa5e0c2951f2d2efe22b856f08612ef62fd860309011fde3fb88f69777131424c847e976f0a240fc4bb58bb6237c8df84829763116c2184baf860a1d1a5d6c75d0e812eae25183fc974b178c03a4ba1a5e2120a10ec32504392e2e0e78cea8d1b07443464821839e20825c4c1cb25b52dee2fb928e8fc71f443f1426b875a09aa589c1d126692c3e1c08dd48897112c9774b0d83b64b923ebc0750fad24362cc890c86f30e4c1bc48fb839e23ea25dc4fb09750d7e163835e83af0aec0eb4b0b86724cfa584c49d1b892c160ed936282e317dc0b84b038722371a43ac7cf10e9221e27c8886960317e49a640c38b52030a57fc69326ed091e2a9841c848b091c1ff824495fb1a5469b49078676369a347c68f161d237e34c8c6a919317e446f48918bf22242447c3cb26f9219e1e9932e90cb0d24636482d8c12331a40cc5ad23bd1e463068baa8dc7076c95646b38886104a357c34502551986280809a8c830e9430287aa8b831c0c34344bb89fa106a1f2c4b90536312a1eac3f107fe0c7a1afc4f901020a1c443435b8b2e19bc3a9435585920aa21a8c2bb0dfd09ae1c083231115075e36786fe83330b2c1e481ff055105b61ff83f90605059e24a841b026713f423f407b8c561f2203cc3350ea501d60e981d502ce01d42e0813300f2050c09e807b131a47c4580407580ea059c0998079027a074c0eb81d502862c5419a859b03b22b4c3e8807b0d3607243ba8617076605b45ce85eb070e1e6c498893311d2328c27984f9057e2e3c5cc86bb25a105b603c83b30266185c3ba807502ce04f40e981d703aa050c58a833503b22b4c3e8807b039205b42f48b8f0d6e1af45cc92d1058e0e0c90f416d80f6059c0998079027a050c0b683b30c2e1dd403a81d303ae075458a859b0fa2072491e416d83aa07640e98ad309e613e45c786b7173101e60998167027601e20a0c1170a6a483440c407982ce04cc0e981d502822e2a03ac1990266059c0b6813703a604f461789b90bda01ec34d81d50cca10149b48b0100f2170403a8617263a0e4c3ce8927126a09ac1eb8c2d0f6e19fc364871c84d705b40b38133027a04dc0e98c2f00f201d41c985ed00f61a6c3ce8927126a07549b489b91602170498e861704d60f543da426b82da059c099813d026e074c617807900ea0e4c2f6807b0d361e7449981d526d226e458085c10f9a06640e48ca304d60ee457e426b8f9a074c4dc81c9080a0fcc65183bd181207fc41682aa833304cc0b3816d026e074c09e8c2f03ae2cec4dc81d915da01ec0ea8beb000e4da458080790b824c7491d8cf282db04cc0b3835103a607545e18143173504ce0ea8133177e059c0e9813f172d05a693a87968267059c03d869b03b2074c0cc938b026a2bdc0b6835502d20f541af8bad15fe166c1358133271a237c496892f10361f9c1ad811702ca00ac03e435b82ce066409a81d303b22bdc9c5816d06aa05a41ea807b0d360d7c135938d0266237c4988ba1186a24bc48583af18220eb460f8005000e2fcc999866d0d0232d4585426b82ce06649c5813502da0d540b48bad15fe074c0ea83af18220eb460f835b03b2) (q (ReplayFast.packedGroup 6 0x3c46234dd98e4a000443084411bb2490e349866a9f87155439b4dd98e46467a66fc7231d8533063918fdc9793166c47d4ba586ca455a461c8cb0ac922765e490b68cb700048f8437787e6196c1fd837717491b4e2d385548ccb0cdc3984441a786110228bc2d318891106000866b0d323304369802f0882199412f802d1982000433586990d2e145c390917527720a542699359275e473c014842f08664b6c2cf8bab08fa227485985e30eae17fc2fd872e913b4364229932e91331c848964665800219ac34c8cc10cca1b4a36ac02b1f3d1b4e66f912c8ccb00bc66080010cd61a6434b840d1f86037428b872125ca440436980af005a22749dc93cf0daa199228bccc1005a00043358699201e45dc6ec90a71f5a14b49e784d3275e226421784331186167c2ab8517005216cc7998bab08f93f0e000866b0d324efc9404cc1800219ac34c8cc101564ea2660c725000219ac34c9393005e000433586990e4a1c8c2209393005a3f0c85b8fdd279e49a466a41e5a4d60792421c6310f911b5618e80ac8da71104896802d2772134c219856d275e4d6412f840d0d36077c369884303c600a410392db04022eac14f8cc1213e490c36a53cfa6b2134c9d7842f086610d42cf8411090a11f42e5815507fa142c9ab53cd8eae409439886050aa94f0645785649fbb4f0405280ab1fb94f2e3af8684a72b4e543a053c98eae1ddc34582d91a154e7680680a321491996102820309a64ebc151842f03861f249ab874300321a0c3324e7f86c639fa369c6970da54c9634c848297871d5c3a14665885e4c9432b864f0cca140c5e1847d0d32178a973c72122111f7632b864f0a06178c23e46d5a64a126436a465fa5ce1f7222dc6f50cbd1106220845b27394f1e8f281ab0fd71fac4a0539d80024e743358699278b1c949dfc721277b418405390a6a73b00043358699263f00bc97ec72519bf1c8489a445b8882116c66f50258eae1cd266fc0010e4a1c843358699226a00bc807445b800219ac34c87210e4a144422d91351bb200b40148cf31e66134c9d7842f0866167c86c8bab0116337c23e500fa01e028c8534dfb8886084c35992fd25f1116e06e80af0159110622093c3000237ec97287230cd61a649e040c18476116c0609025188d030611d81ef0182311a220d3c3088237ec940d00700021c8c3358699216e029c8374dfba78600043358699179300bc9c944578d2e2f22220c441278602bc22b931e9b9b1d5c0f886418e6a1904398445781ba02b4000866b0d32115c9c9802d005237ec3918dcd1f4a4e749404dfb88ae37ec7a38fc3273b134c9d7842f08a643629c9d14d0e4644b298fc00110c246323d0c7350e621e842aa52438eae1a2c2da84530e3543665d583fd0b9611f2812c8650d15357e391902492031c8c7e548ff8e4640ba370c6e110931d5c3a0481386c64222114cd5f045207bc98f81ec809b4d1402647d9879a0c7a36bc7470e824e4c219447b86c20d9486a4441800219ac34c93c3088211ec9c38677805e44b223dc723229a00bc9e0444188f61104000866b0d2e45d423d844121b21bd40578487026244b46e6802d00524ee479684d3275e4efc21993bd0ada121423e814f0b96011404583fc890f44b4017909e88f71104000866b0d2e11ec89985770866134c9ce447b800219ac37a8577086210cc21a84b508f6147c2948413112a239c47f867688834f0c39180010cd61a5c34c90e9234245346fd86f5005e42dc053906f08824ef421a8443085e3b0c25a86d724851106000866b0d321c8c34b91a1229a1bd401790b7014e41bc6fe8dfb0cda1034242848b090e12247a38441223e330c3ec86d509a600b47e146d588fa10bc992814f0a160112220c723061a0a5436b81fd096a213442484331026226c480855701d611045c486d4a78702ac000866b0d324ea61bd8577086210cc9ba84cf08f6147c03a85a527514f0681180a3216d4efe80380dd086a110c218856d0d5e3a8a921d11f0fbb330c3ec46d7852a0c343ee86d68fb349f492182c90fb14ef62088895112e239c477865ea7770f4437392fea7733e940558f6aa5271d4c9498446896312a4258538384ae4e0a677d17304be33ba05ec10b01794ede22192f8a6cf4d9c67e4bc9979213449dacd0909054ece39190faa763137426583fca75f15f49d6c4dd08654eae01690f8a75314fc1fe4441888214bc20953a787e209fa26dc57d09b610ca9d2c5e109013b360148ecca7471c848b74ceb89f633aa9d0c02f22654e7e899939d805a3eaa9cdd09d005e44aa9ccc08700894e5e3e48742a6530f241544ba1a652134c9ac8ba09bff0d948a246d389a22f2423f865b0cca37fc25946778cee1b4c3a587ad0e814e563a39393879a4bfa22bc457272315b42184ba1885e2e84219538f842607e29c6c2db05b200829c5d05b015245c29c4c3c503854cbe85080ab22e1401e99780ab015240a27e7d007015202947e75387a5ca02ac0528fd2a707121464f537d8156029c8325377a0a647ac828502ba15202a48155363889222ac45a535d839a073c05c534d82d64cfe95a8114a66b485c0b55333918e14ca96cc02925b13f467e880271db9401e82c80a1200d4cc601792daa65f4164053909ea63b1c8c8374ee99e5a02a477453118c6e070a97bc0272119374e6e9820f108a) (ReplayFast.packedGroup 6 0x100c0c7927d0c162bc2a43c1cb03a22ba45728ae303d607840178d62a8e307440e58947168a521c0e881cb29122bc43058ddb15ca2d1419d82e518da30cc1f683f915da09345738199055251c49fa54899bb61214023527d83a2072c5798485003608ac5778419081e34ac1498da09beb1b1c2898df49bb72d1419d82e503a2072c1d18ddb128e49f4a448655030a522ea34812aa91307440e58947031a521e05f8002a4fb07440e5818926fe063c05780cb15ee18345748afb177247bc5764bb98c860f8c1f0863f0ede1e64493892d11ae47cc179836117712d160e781d103962afc5a28ddb874600eca3d8657031d2d160e881cb039e2afc172864707ce0f8c1ec863f0392001459a8dbd1676093459b819907920b3415782a916661b240f9927d06fa0e9c1cf8b471672078410d88551992358c49d890906ce1edc6ed8b490dba2d1293ec1cb039e2cd4172833724fa2ce4a42c1e11ac60d846c4548387320dcaa3dc03b178d21a617281cf039621a4a26c24d166d482e0c4920b01ad34f601e944c90d30b9469e81d10396073c55f82cd262e00c401e8869167d34f60e881cb039e2afc28083ed07f20e8c1cc83a7073e026c59a8b3b168e2ce401e824d167e2cdc3518199055e1b7c59981eb0d8e51ea434c64707ce0f840e781c9039606641e482af05521b7c599837d0d924d145a28b390d4234f40f0891110d209b293bc08724ed52061e5814b0c5a51940e1547f803a0ce4437547d88464a4a93bc3cb28ca06fa469c8d324ee1d4aa3dc1e11b2151e63c88736a8ef080418f54458a1a5112a3ac1d10396182c3008af115ee51ce20785131bbd51c60778c84a8df02ac291546d90e60cec0c586550c0204ac0778520a8d70e84397546981de000aa32c0f9000521be1d1837d05a221ba901c2d124054d660a48dbd873247ba437c2d300390b961728db710971c946d442e5860a36a443782e528ca353c4258d3b0a8a4d646de484b85de361494581ef1b3a081c42593dca8cb0b946d480a928ca34ec1778d151b095196054886f0232151406b42e5860a36a41728d3b0e46370c2ed875485cb073c0e582e490df36a40e781cb060a0b9ca328d3b05cb0b946a7935d101f203c40342e5839e0734a348d67017202a4405886f05ca0d946e1857b25e551a63918dc30af637daa32c5451b5251948e194678e46370aa32c0a5039a07446b394650196009c01580031a0a34940438944a8cb0294a32854501a9519605280d128ca223c2915465839e072c4b58002901f203c0735463873e2c4229fc53f0a49516e19d945aa8c3073c0e68b29165e1d9c59852af86764aba61fcbdb07fa2eac61f545f877606a261bc337186d4ede14a81f897c70a7c5f151cb9902084c8e593b6a8bb034c06b8607031d516e2d192aea8b317ec31583fca3a308348e840cf819e04aa94bd29709c5515e2ba8526a8832ef4a205087a10e065482254558d763602988c067262201aaa25c3812895514e286871ca8a318340c7544f8c0e0632a26c60b031d512e1958884a893032c0c654478c6e01840e0544585b6026a009c7ef041a4d2c009544387920b3c1be54418b3a30baa1fc5fb0b3a50f631383fca877140421754398e5e0e841815427a84e1072a0dca83160a1a7c53f53b3997e1cd26cfc1dd21e64ecc0ee80011b3e2ed4a0d90f8a86f19a42405435830a183aa19c68b0d0a0b6490d5431a6d6492c24152998e621cbc3a3839f066e4a62a17c37b06ea0f140ad542d8e4a43e2a15d2f10936199c24154298c621e32a13c41f25e21492a12c3390481508e19f83430d1550865138a2b084628ba981c41d08361674981541f84d227d2a0ec1590c5a057aa0dc1dd0e4a43caa0cc49f083544ee89d829b21e9505e14982992239505650d89ed0d3e287aa09c25f1e495046149829b2265503e1b18e6ca6fb0c040f74b8b876e2e2a3eec4fd0fb91a363e9868c97131f345c4502ba6fa40aa5dac69917690de63e78378a81b077492641d789d6075a584c69316112eee34b8bbaa817021c010540982f20562a03c5d709055016017802b1f31500e1cb8372a8031e7c3c24f81805e00ac7c044d189a210ca9ffc5091b014ff60ee8860a7f708c410153f9847607ba9fbc02f1f3d4fd60ee8002a7e7134c21951fb8f3e47ea381c7030d094fc623383f4a44b0cfc39a48a3a44a228c21253ef804e3c62369c6990da54fb63cf86c0a7d71a649f353a58d324e92947c699251d310e9f3869918854c7e3df8786a557433432f8e9298874c7c3908c430e4a4ef2646c87b06d9310e9f3931f0e421c9480790a70146310c8b780dd1912335c8bd8eab191a10d43ab87770d160b6411f92ab27854fa621c820f0ca102ee0e681cf01754f9e000866aa7cb1a4c89853e38b3a1d1a9f0c1ef03e2089499542a386320a8c10253df990a37429eec1cb039e039a9edc75708fa4f663bb868b0a0a4f4a9ebc77727ab1a2c9e9c2d90e354f463ab872ea79f1d7434553c38d261a5c38d52ab8cba14349554c438a22310a9dfc79f0d7d4ea601790ba9887376439084410002310c33553598e7a1cd2621c6930d3245f213cc51b094a09e46219342a5cb0b5c04e52818a1611ca369c79f0da549ae1498fc08da71cdc3988bbd0da549a6011801f188f0b5c1214bb18f3e1cda078c10b01d103060608bb10476))))) (q (q (q (ReplayFast.packedGroup 6 0x31417281eb029a2cec290944c83d7095c13882e5161607440e581cf02fa2afc4b580c5039207ac1cf8187166e09340a68b3a84e3072c0e7817d12d603141728271067a2cd45a2842d07320e9c1cf8b3b168e2ce41268b370a422ccc0f08d9115da2b945774521a51a23aa216c0c502fa072c0e7896b029a0b94062817d0396073c138833d166a074455f896b03922cec1268b37030e0cdc19c8b3916660784576924d02c2363c0518c4316224c346078607083d0cf61d1827c84e307440e581cf02fa2afc17282d3059a2cd459b824d167603140e581cf02fa25ac0a6418385a209f20bec17d030602fc574417d8306033406580c502f605f40bc80bf067a072419d8187002a049408c82e51842141c1fe85d702c20f04a3b4187879232720c1c187197a1f5c00a8187085a09c429081ef0305148619d81cb0b52181c0958b1101de0e8ca43418384e210b43eb8017030e031420e88730396060c58883a3073226c45ff8c0317fa2fdc576851f18021dac289876f0a0e12cc3698df8830721cc19d86550c1618040c1812b01de14843b58ae785a609f23b5c1cb17fe2fe45fd8c0128e62ff2138c7d7002a061c19d80c5073e518c0c8865702560c0c0e481ed160e51ec13883c118c110b63eb80150676095c216839f03da0c0a216c2570fae005c00a818710e6031417281cb03d62bc41cc876b182a3064609824d180e4c5c60b842d15cd2bc63eb818706760b94588930d0caa181c09580ef18411dae12b81eb168a072c1cc876b13962fd46188aed03c236446c4836315df4da46cb476b8732095c0f58b4503962bbc4dc8beb15da07846158d9126d21dac6cb4aef8732095c0f58b45049a2b9457781e11b22365c34887310e761e1a577c1cb17da2fa45f89317085a2fbc573c4231a1e09746c64ae584ae07ac0e583630ede36240f089af15da2fca3ebc18710e60cec06281d103961f5c5738ae5074e0e7c39b85a90256072c0e8894725192bb60a7800295cb0f240e581d115ea0724588930d2682510c1be86070c1a2bc457b8af905922bcc28f8afb0d3a37d23ebc18710e60cec17281d103962b945888655025603bc5768aef00361f5a576cb110c0e4c3421a841917712b961d1839915ca09345764bb98396074457a8b112682181c579852128e91f5e19d8c8501de2ba20c3c0c5067621cc0c387d705ca07440e58bb9128e4a340a68c8515da23ac1268ae69773031419d8873030e1f5c0bf81c9010e005400b8093007a100c1be83c903960b946058c0906762ee460685a9025603bc9469471049a26ca5dcc1cb0a52103c20c8d2b184626cc9268bb898470a4c1008da09773377c3928dc88faf07440e58ae513622ffc00b803d251a49340018bf917f6053c0618c0117fa1064a394187818a21cc19d81d10396010401d8af1128e2bd4946812b0b5a16a4577841928de2bcc2078d571bbe157c2188ddc818b07440e587d7030e031419e8bb9010e019c572828905920e8ca344bb9830e031419e833b039606240c583a30caa26c4a45433d839602fc065948715d20e8c169803b002a07bc13e40c5830e1f5c17281cf03a2072c55f8b35007602341d1818926fe063c13e80af168618345858d15168e100c0628b3b17722ce20c3c7d7039e07440e58257030e0e7c19e896b157e021c8dd8188867b0e7c06594490312182c64f418784ae1f5c0e781d10396061c0438c9f157e2ba4305833b01de02fc0618865031a0e9c3994187867a0cec0c3818b031e02fc08c93f507da0c7a574c1d10396308a0c3c33d05ca181c3058c27017e061c6108ae8984f182c3038655067a0cec17281d1039604ac0778c211847251c0014c2184ae072c00a801703d610646078b3f1842103c4de8002984327040014b3f9376000a19ec7d705ca073c0e881cb157e2ce40468dbd1676093459b83c9262e0cf461186070c162d046108b3e98471f5c0e881cb039e2afc04682e51b7a2cec1268b3707920cf41fb8b3912d6095c0c591c5063e23ac6649485166530860e581cf074e2d1c4b586450c861a8c3e5892d118e30840c58003015e14cc621853498431214300847c867b07240c7837d0c0e183419e8732981730841268c0a981f343412e8d8a981b309c1268c0e981330341268c22968b097c1318d0285eb24b48f982f495d3191432183e307c207440e58189031e02bc06580cd0c1618345748af315e22bec35187cb125a47cc46382f50a6a07842078ae300362bba3ebc1cb1bb62d143eb8c09017e521c00a80cb03d6046419d82e500064fd44da89af07aa07842018d631b120d84a384c09968a1f5c6ed833b05ca072c93e809308063024a3683ed031a195409580ef28e20934a43c9b1000551c64dc8002a8db0cec0e4837d074e0e7c127833b039626c4a364c098fae49f40498b451bb60cec0e59469074e0e7c60489b1000603bc061873698131f5c93e8b45012651a41d383ed0676100c17281cb28e209446045469867607240e5818d06fa19541e4812b136651a2a38c33b05520774a36c7370b52522a93ec18903160fe432b809a8faf376c5a2833b05ca07440e58ae528e249f4439818903162bd41f683f907320e9c303860115da2bec579946d15ee0934289876f15ce37e43eb82aea4fb51c40e881cb1bb62b945a2833b05ca032c066948703322b9c1268aed0732) (q (ReplayFast.packedGroup 6 0xf6431f86730312087c14a86ff120a242449a9217052a1bbc39d835b17350626339898d10aa24240eb8ca717221b243668b9f079a18d443087c8829b031c06282e50c8e0f9c0e681d1039600140a6818915a62e3400a944517062e6433982711722198498b82d3170e2e1411088551212329c380829904c633d2110c3e707c6087c110829304ba33d2138c67303a2072c0e68ad30c8e19141388b9f079a14840eb8ca7170e1b2416682ae8a43243c441844708461cfc5ca42718ce6191c1f383d90c7e1b2c37f9257120906fe32383e707b218fc36586ff24921eda0a6c0c7029a06fc1e580f30c6e071a0dfc14d018e03140e681d103962b4c5c6898d002a02540498b83037e19b43398b990393072438e41bf839a03140e580c703a22b4c00a8093012a005c4c68b8d029a0b9400281bf03e64ca45c38293052a34c469a868903931b6433541bf839a072c5c1898d0c8e191432183e707c618fc10f885110b2215449a88d7110624242248447084206fc271862900062e5c621802f0b7506fe0e681cb17060f6431f86c9194e2e6436d86ee829b031c06281cd03a2072c1388521029a005c5c6842f04e206fc0e681cb018a031c0e88521029a2e445ca85a310e600545c18093012a0b941f383e307b218fc00287d7039207cc100821f07921e2415747d78cea1cf45cd47898d92214442a89351212329c5cc86dd0ddf47945cf41c9839607344c692d5172a4ca45c381c9005e347a0e4c1c909720a4c6d287db287a4d52290cad325da2b72138c5570866031c06281cd039606245c68b91084606fe696802d05c90626063814d86760f2c079842d038e06fc32692d5120d031e06282e5039e07340e881cb162a2af41e580c7029a071c433864f0c5a18dc0c48271163200fc23e4271839e03140e681cb162a031c1e5814d037e0b949768b2710ce071c32786370312074455e80930c5a2ca40988b310c9a190c1f383e307b218fc12b804b04e22c6c15482af03e610cc9fa86c902a62c7c3ba87b7127224ec46c88550b7a144c5928199000a2c5c011821f0cda499a138c1cf039a25a40e58b15049a2c7c0a98002831307340e78b231662074455e944501362f1c59582d7059a2c6436586ef1a3a09740f68d94829b03140e681cf03962c544b49464818f07340e780c512d2072c58a9465018d05163cf8730818f07340e780c5018e2c640e88abd03962c5402f8b1b049e0b92063c1cd039e07440628abd010e031c1fb87d6818f07340e780c503962c541e581d1157a02340e4837d073a2c741cb8b1f074a2cbc02f808712d2191432183e107b218fc18f9477044e0a04001869b018e070c0aa8b290ede1e6c493892d126a485c3da8d9b16621cec59640c7839a073c0e58b1503a22af40308b2300be2c6c316863926da2cc4a3088390da2382a062c1cf018a0f2c0a68271028a000407c81472902070c44781bf0c9618e431b818f03160fdc1d18399074e02940638789063e14840c48b5716a22d545a98b590a261dd46fc4521803a07fc035418985ca05340628145028e0f2c07c81c30c96063c1cf83a307ee0c7c66485210c6e223c2198001290218e41cc83a70f120fe432781bf04e2073c02f9477107208c400c871d031209345b18b5d16be2d945b084230ede37ba0c4c789039e2d6c5b88b6f16ea2dcc5bb86cf0ece382a0a2c0c5079605141cf81c9066e0df40c4818705a60b949ac827115c9062617280c526b20f2c1cf81c9066e0df413881cf03a221bc00e82cb12510516138814d018a0b9432183e707c60f840e781d1000a21a40c481f303ba33245778399074e2bc455f8ac715862b2c5608acf168a0784a40821b159a214c3b78144957f2afc577839915d12bc65778399031221a413882e5039e07fc5624abf95de0e641fc886904e20b940e78abf03322b1255fc271029a4b420c4c271029a03141e58abf15e22bcc0c481ad063d2bce5788271039e07441cc8ae91286000a574c86904e2031457482e495e321a413882e5039e2bbc1fc839926522b12577c0c5157e21a4138814d07960b940e781c915de0df40be81eb059a0b2c00e4abf90d209c40a680c505ca0ffc1fb833925a22bbc55f4189a8ba0622577c14924152afe55f8ae980be2b960e78ac582fa07ae0f58002957f073c0e88ac304a22b2a494cac515860934565486984e2053406283cb03920e8c43787d787fe2c2c13e476b843e1b4e42d892084e303141e5833b01e609c49fa831e8a432d146c8825d1a310c4e02f9476829b03141e5814d067603cc189842d83ba0c7a189c0c5029a000c138c0f3079602fc0a389070c9a070a0a6c0c50796073c0e8814d010e00744a1800301f2051c0e1863711d646da0a6c0c5079607240a68093007a09c41be817f038a18b431b847c84e30b94062814d26b200ec0e78271028e05f400191ab03d509c604983cb05ca073c0df80f906264ca40be927703d725bc126897082fb25dc001414d818a0f2c17281cf03920744a3f801d15860664562824d26b22b2a062c1cf02fa072c0e88abf03d600f401d8b35010e03144b58aed029a2cec434847c83d707440e581cf02fa2afc4b580c5039209c458581eb166a0e8c58382d306fa100c1e68b3b16922bb49268b4312521dd4588930d0c0e107c9b48b411bd237e42968d4883d7072c0e7817d12d6) (ReplayFast.packedGroup 6 0x2c563928f1896171d8c1ba4afb8cd22ef257cc25d22ad2bde0ed816c95eb1c94798481f903e05cc4f9813115e30f146f14aef8ada4cb40ee81db086216ac22c8245139e1cd43a384310b5a25bc2d58a03066a1164219932d0b0e193432e8001066e2bbc06e810107962bc44a5800715e70454959891f0b6d2bc600081db00c2071404e809907f231ac1814aef83ba0c7c1e6874095d319b40ee81db011a338c6c1821319c12b9619986710ea52b7e2b684e295bb0b1c0414adb8682049a2a1c0a50a8601d256cc43326ea18a40ea4ad7835a0402569c15b07320dd2567c30d159b07f48eb80ea845b028408c8100845708ac11681d2959718341d3818c88bb117420d4ac78c5e106c27d88be9587150403a45518c6e01842809447038a0fc41e5809d0aa2496255ed0b706c6427a2a8c501013a026c2a885010136028404e811909c61a5c560885701aa15c420541eb83d605f44628a5e83d72b0c0f5824d118a280a2a8c11901422af40c2855101a92b0e4b888c514392b064378481007a035255fca4100052af608c856f03aa24ae22a943b186924a634c8ba080eb01d42914919a39a07e2482c4fd0a122bf246bca650cd501d603a9426809b01d4026418780ea061a45fc0752605152603a854884e301d4138488380ea510a437c075288121a603a943090b701d4617485980ea516242bc075287d214e03a8c3690a301d4a15484f80ea4a5a224c07508911f6603a93e0896301d4258422980ea08a23eac07521b11dc603a93b08dff01d45da466780ea2eaa331c07517b9198603a9378891f01d4995447780ea4cf2225c07525e1101603a92e8880301d422543fd80ea1f521b7c07506dd0fee03a877087e701d4333437d80ea198a0ecc0752495075603a83fc83a701d41be415d82020cec09740758802074c0ea83fb07e634240ae80751bd60dd203ac07503a60764033806908ee136420283f324de0aaa03ac075093e33da200c07503b20754200848f0dfd100603a81d903aa123c42743778a3a107a03ac07506ee100203ac66b0cc201d2200c7d908021bfe67f80291ad1100603a84010dfd1f6637f87d9109f00bc0138d068dff213c6f086ff1aea00bc6d9484f8e4a372a03ac0750d323424240407587f60fcc1ba80748fb70a4c4f6437780020dda3ecc40126b50dde0e981d506ee056a200c40117b51bfe05585dd0dfd1f5e48c81a283f7083492881fa8f13213c0fe47838a8212ca1bbc5dd0bc20dda37fc1d303aa056a377c49d0835194e3c1866a86ef0ddc0e981d507f60fcc97143778ca60dda35acba7175101d668480748c8f0a4c8e7440183a607541fd83f30c8e1ad423a807508021b660ad8372880310041fd840507e6310c36c80ab1a2600a46dc46d980ea0fec1f983728d6b0fec202864705061ad49da46478c8e1b6433081d303aa0fec1f986ef1a1201d437f92d306e51bfe03a83fb07e60dd2377c1db0dde000c6218d2f005a36e2377c6ef09b24ed2377c1d903a610141f982ab00cd1b66937866187f60fcc23c869906ea01d2323c3fb080a129413f4645823a153e2a580d48a9315242a783fc8c871834588463f868e181616882488b770d1437245218b4e32fa224c409040a0f3c1be44478b4e148a204c203059608121f3c22b053e08021f1c5a30b52148a067c5a9019d0f8620f84688627167c8d242f385ae027a172c367055f0d8c83d42718b3a18141fe425387de0fb4181421f8796040c0e041c98c421f3416386cb2411062608181c282a70d04065812a829b0c8c16f82f281df106c2aa40c7819a1b92062c597001619d42048082818723642df408d818e0cec04683cb01e60c7c063808d01e60f2c0a6833b0186005418940c3818e0234079833b03a2073406283cb085a000c06182e515b603bc64280a3014a223c0e18add0c5a2b7c289802f1af103be06280c7011a03cc19d81d1039a0f2c216814d00060b940ff8ad700d618dc0e1815304a62b62046c14d018e03140e681d1039600145698b8d131a005400b8087011a023c0c493171722000c0e481f3125607340e58b830c8e19141f383e301de2e6438e866d0d16087c39e8859172a220c110c423088d03be0e681cb01de0cec0618b930c8a0f9c1f1867304e2087c4848857194e24743658753173e1cec5cd41c981de0f2419d831e8313073406281cb018e0744569801517060534047808d171a013c17286470c7e00140c48b99044222fc157866d0fae072438e8b9517221b241ecc42309810abe110892d1276072c0e680c5000a0b94063814d171a07445698087011e00545c1818917322e1c4c6833b0c8e191432183e707c60f841ec863f000603bc0618b93055e11242068c43081e2e3c2908c250caa12cc34d86b70f3a2e72290c0a500523442157c0ef067622c442d821f03e60a548f287d9173d08860e581cd018a001417280c7029a2e340e88ad3011e00545c181891732023432283e3242e0abc5c88221173e1cec5cd86750ea50abe0e681cb131a0cec00180ef01862e4c13881c9931a19b40e44271918e22ac90b81cd0396191c322864307c611243a98c431736219405785328443485c06281cd03962e1c06381d115a600545c1814d171a013c323864507c60f6431f86d123ca24f446084c108462e543eb873d0ea62e6a0c4c1cd03962e1c32383e707c6))) (q (ReplayFast.packedGroup 6 0x99c2fe851502be2c7c57d872f0686192c2f281db15ee0c0c1f681c301ba16cc2518391000207740ed860f104e1f94088881b126200143ce82410d360d64305817d13ae02cc2ca83310225183e000817502ee182c059817c82230e4400088270fca206c498879d0d360d64305817d0166165408845b38c96000430082670bfa14540af81db163e2bec397834306060fb40e181c5053a0e440c286550bca04bc07a8dc70b6605d41ac87e50d3648622d9c1db163e2bec397834306060fb457b813b053a0e443e780010c02099c2fe851502be182c52d8a590ece16242d98a628c1711cc900413b853a0e44000860104ce17f428a815f163e2bec3978343030a195432585e503b62c0449887e502ea05dc05780b306060fb409d8a5b130604d409789c5038a371c2e5c5c51e4d0a7613385fd0002218c3008b1f030a2bec50289fb0b960a7228ac0010a29172e0c28b1f140a18044c8839304ce17f44ff8afb0e5e0d0c2f280010cd2076c3b189250f0a2c041ca83c712620c0c1b987e5015e207c0ad429d80020a744f98515872a50ba14ec9ff132200041a6813d0ede057c28a90b684cf180458f818515f6195c334860f00961b1458c826713ee28144c889f3053a00d44a585cb0d3a280416d8b270e35172e2e4860b2262455c1b285cb2129182e305917d06ce172c851460b86c60d842e590ba853b061458f8267140a18044c88393163227cc57d89fb13ee19a4362804b0c1e1cbc1a186570caa179414e87630f0e2c04496893111561f940ba8177026a2d0405780b313621a7457b896f140248b438d8865025e03d433e86db000a27f44fa89f90b9b108c222429d853a172c2e2c4731e660d8477d447386ce0d8c778429d96563c9a133cb190cd2061458f86c50c02012c57d860f04ce26ac5418a6100720a742e585c906b22ca41b38b2a86b3076c3d38eea853b2c945a085cd1645099e58c8669030a2c7c362860100962cec529829d04ce1db457c4267853a2c6459d8601133a179457d8b1f030a012c33486c50eca0e443e7872f0cae1a7c53f82670626255c16d8b3284cf294c0ed8b29165a294c5948359133a07340ed8d9f1dfa3c64133836502ea1f941f5873b060e28fa14ecb191676294c300899d0bca2bec58f8185009619a4362860f0eca0e4439786570caa1d8c2e285cd1602249c498886b0fca2d1c34f8a7f0c1605d40bb8135015e11cc4de8af7120e4c6c916871b147e013c33f86c90dba0eb44ed8a11057a093414e4b47964604d44de931b16820c4c4ab805f142209345a2d14916871c948984b419e620d847914b3b963e180457d860f0b921a8c57d8b1f0c02061402586690d8a183c58c8b411676266401c87231e612cee2e58b2306ca0d9c89847658cd21e1c59d86a316821d944d68a6300722c925a0caf91e9a00e44cc4b3b83b6294c542876915f22ca4134826321a92be60ed8b2515f243c259ccf31166f1c8c7a64b19963e180457d860f1632172c1bd4b358d4621d2599c75724592c6658f8afb0c021724307460b83b62c62300c60b0c0250da598c1cd015e195c32585e503ba027c08c8015063e070c4f18a47138a0af41d68325026a2cbe1f587e502e52cb612f83631dfd2cae78c83650b963bba1acc35d06b23c62594c1db1e16097c7934b2793ee00d44a5932101352c967a68f3106c63c8a591c1db0f4e41fa55ecabd212123c60ed90bb2102097c84c45b38cd216cc24186570c961f2426c86db0136071452e8953137213e401988f0963f17fc3348b1d8c121202463c98f132e07d44c948b59342103c4ce482981e603d43a347a78f4e09a412e90948f4f3bdc12f8eee8c1b006c90d447394f202cc4bd4313806600d44fb418583b60614304860d0f4e2c7a0c2c39d15f6076c3978343060606142d98313286a2242189c39d0caa192c0ed8313188a12c413e4313905211cc57d81db073a1cbc1a18303030a02bc59284a305a20b2416981cd0bca076c140869b09560de454d8ab312ca27a43e984f911c62a9445a831314e60084344800b0ce6387a189c6570b6a0c4a45aca1f12ca2acc33486ed151e01ac02a86cf1db520a6250860b08e6269c4d587cf15f626840ed839d0e5e0d0c181800101aa06142d980af0caa17941408c45095a00fc1f882c905a2251458e8993131e074427c88e3134614d44cd85b51326251432b81dd0cd20c4c39e8739133e01ac4cb878500aa07d47c74535931e25144d381dd086a002c33980210d123a1c95781f5132d11ce0ed82d50d7631120c2c829030a182c2fe89a4830b076c1ce8afb0e5e0d0c18180af164a17940008669083e22440c28517008a03544d0899d0d361afc2398535133520a60ed839d15f61cbc1a18303015e2c942f280010cd2058c06a8829155a2a6c2fe922b1506224428b80450d361afc2398a730a6b1644207882b0a6a231c45a44738cae195400b867d08e5224633481db16460a02414c163164a0e74325800103b60de4448869b10521f941408c450fce24c428b83f105a60b2416a8b010bfa257c50c8aa90ec601dc1ba804f00a2057c0e289c4964b0e7433481db00620a0413e82d50f4e128435f48e38c26144c2c4933311c52c8e35f82d504f92c7e28b8280963b1d8c3b7837513312c6e0ee86df0555145e0ed80450a2e012a58cc26304d22c5e86787252191) (q (ReplayFast.packedGroup 6 0x2c760ee81db0d02091258cc4f30bea02043cd92750ff5079e8ed81e6962b076c0ee8245022200541a281210486075416884fb008d2bee12289d295eb02dc05a8968955b19a424c847f152b14040224a4783b60d04a1c49b98002296c09b9470934b140c2828684925b076c2368903125a39d473b8439124924b60ee81db1206084c8608443124b29c43388a6e920727944f3866f13b1234e00f81db130e25e44b686751cf2002c4a148c785a2486a435c1dd10d632ac398486b8d16076c4b28ab714e627a400586751cf1218e0ed8c4504fe20961d2873090472a342118a70843f087c0e2481f800206d40ad806f02b217641e1879d87360dd23baca630da2283214ec1db05390b960ed82e48ecf3fa41318edc85cb0b943b2c1db21be11ec840465783b60a041cb86568e2320940b946b98db64bfa2e4c5c90901195e02282d304fd183e91b91308c1700e479146018b2a0cd448145ff83b60e5c13e45e5868a012c02282d1002a486a2e5c6bb050112ae05a811686f30cbc46941118cd204442ff8b1c86b30e940ed86b9053b0b5413f42678cd21b140258f3084cb139c25f418583ba04ee16482aa822304443348bbd0e6d044632a864b0002077433481db15f6061458f872f0686180413388630bfa0a7408889250f0a0e541e3830306e6074c0578131027609941ac825f06f21b04258871105b20e442558f110e4a3c3a255c20f1e821c94797437984ca0a741ac825f0276180400082670bfa19a40888925072a2c7c3c283c715f61cbc1a181d310c606141bc8af50946099a1c8c9e910ea263a1bcc1dd22363d0c0218089059a0b5c0498fbf1d7e0a4c10689d086b3099409d82670cd204444928395163e2bec39783430bfa1e141e381d3053a00044318601030a19543258d9f06f23c7c258804322920b6c16b809306b2083474a43798cd22c7c0c2837907221b045a143918276099c3348111124a0e5458f8afb0e5e0d0c2fe8785078e074c300818505b6010c58a437982762c546cf826515f6180458f872f0686099c3348111124a0e542fe8785078e074c14e818500860b6c16b809306b208343928e8e86b327a434f89e484cb099c000886303b62c5c09d82670cd204444928395163e2bec39783430bfa1e141e381d30002218c30081850caa192c0ed826506f23c0c25880430112439c16d82cd06b23de21bcc72504ca04ec1338669022224941ca8b1f15f61cbc1a185fd0f0a0f1c0e98601030a195432581db1dfe12c4021808921ba0b6c1668f7706b30a4ca0a426584ce000443181dd03b60d6209dcafb0c0200040ed8b1f0e5e0d0c1338669022224941ca83030bfa1e141e381d306e60a74431818503ba0994131825d02760d668618725217d04ee09880af03b604ec86e872521cd0996057872f03b62c5c6cf813104d22d1409dc6690f0a1b0416d82cf05b21cec463803310ea2592088c29d04ce17f43008b1f15f61cbc1a1864b000219a40ed851502be0444018813b0f9e0e44132837906b2172c3b789a50066257c255836506ce059409a90c91fe6271413480d526360f4c030805f22621f2459887070dd912ae13385fd15f604ec1ac85cb0ede2a5430089a50222000428a815f053a218c0ed8abd0bca1a6c25588750a5a423412e907c8bcb00c40ed85e48b97180413385fd053a1454088813b04ca0de4018800102be076c4cc803312a6172c25085e596461e9c13190788b97296c0008669026e172a1acc60104ce17f414e8515022204ec13283790002057c334817506b2296c4cc8033026e254c2e5d471263601842414359853a000430082670bfa14540af811102ea218c1ac91350b671c948a643798002057c4d68aaf14c604f43b7817484cb04ec30082670bfa145413287690ece296a132c29d02760e443e781110002180413385fd0a2a057c58f8afb0e5e0d0c0c285e503b61e644938933126a05d41328a5b133200cc0b2813712a651c41bc826304ba128487843798cd240042a8848284cb00c439781dd0cd2076c1d983591b3e370c86a826504d20de46518af9134a082c360803313c6257c33f8c4686f30ecc30b87b486b3076c12e836121bd05d60ed817482770444000860104ce17f428a815f053a2c7c0ed89ab14c22ab409e813b15761dd40bad09904ba420209dcb1f15f62a6c13385fd155a0004300851502be218c53089ab027a2af42898aa50e721cba088c0010c02099c2fe851502be218c58f8afb0e5e04444d58a9b14c22ab409e8abd0276144c3ba8aa50e722aea088c60104ce17f428a8afb02ea044452b8a95027a1dbc09d41758002180413385fd0a2a057c4cc89a50ede128c2e5413b8002180413385fd0a2a057c14e86550c9623c42588efa82230a741c882670bfa2c7c57d872f0bca04ec08883590ede1da44e28aaf076204d40ba87390e76208c54f8a471b26187c07281a686b32c7c57d872f0276044414e83910c02099c2fe85150bca296c4dc87670c3204dc531817510461ce439d88cb14b228ec28980e50b12158a088c13b0002180413385fd0a2a057c14e8b1f15f61cbc1a186570c96044405782ff06f21a6c34f85b30ede1da45548359155d16ce000860104ce17f428a815f163e2bec39783430cae192c52d8a5d0ece298c1acd31b07a64f440e987c926260b6c36d806a822304ec14e80010c02) (ReplayFast.packedGroup 6 0x341469280872362000c4a3894308fe120c31683e30ccd20166d48805109636dc37f9466900b20146ce808d109636dc0e781d10396000405280ab01523c046b38d4f1b523414015830d1a4a2054043855715922bac4328c470e8920160468f031b62212c6db93fb1b7610e4212889f100a4fd40528d3b1b524d7417382ef251636126dcc84b1b7236da60dc43b18353c0e7858d051e063d040008f009e83212c03a8db69e17471c781c84b0a8236da780c84b1b6e009c00180ab1acd3bfe2e994569837073c0e8842724aa003a403c1cf03a24d7400787f1100d1b4e2808c1a8d2b1a5457e86f1059e4ca22acc6750b2e341c369855888130a8c20481d29dfb38cc3928e2e9def12e44514ef1859209fc920827c9dd718b48f64edd8aee149c2918e7f88664dd431485fb265a075273bc38105be2c3c43e836a9ccf0af41c483ea9ca702049428cbe9c170afc2fc8be090a70e544294df98c5213ec0ea42f58f9602dc17a4df58c5e22fa215c757272a10ac9e44def8b4e4f8a6f5c43f25f137a620b8e089bc71a6433084170baa120261cc4af1871346e1f683f905511d863b0854b1a35378629285230b86377e2b481d49bbb18cc9b04c1b80c6306a6edc51b248218a425286ef0976107c2d2922b03a9373e165824107de0aa26e5c345049137263ad83170e8d35ce20d841d09f61522665cccb087235ca665cccb215d370e232801e9b7b122c13486aa993b056c64e815e9b73399c2094db3891609a493641a1914e226c21281a10821365e21c8d969b4312d49474d9788863ad26cac08b008936462a291c29b1f484406a4d8d8b4603526c5c08f00d13626219937503b1311e1e98c469b0720041d8861f01c2205c6c981a69aff03cc0e34d7985b20ce40e94d75838e4a340e24be18fd200cc5f04d698506381413e4d638f761a5437545c98d3217226abd2751601354627b8bd487b313a41ec476b8ce21dac5724d4997b2002c33992ac9a63189402e86d1278d2ff60eb805d07762ff2674c4eb1b9d130627586cf03ae476426046178c2e0ee43da8ce90ea534be1db8623035534b600483270b320452239ceef08e63bea695c53d083d347e35f936f0d8534769a7925f267534663908725214d0abe15790789a2713dc2cc8009065a02c49644d11a6760a1c56e44f18f9a1b34278923e9a1f07342fc925d119134362c8840f241d34261d38d3c9a0f0cbc3a94d03a4261f2267fc61d247d33de8ad918306c644da67ac3f907da1f243d2871a99c31d7c0ea4cc9a75a11aa65fc3b1035132be2118564994f18b40e247a78f4e3bac83c826320fd2f5602882b901052f366538bd51796179c5e64bd58bd217bc5ea4ca78be617dc2f68cae96f7037c193811491ab144c30988d4962704d430f8b7a86930d242d7855c888b2c4c4558444993b0f140e34c6581e6311e31c81c2986f180c61ac50303a930c664f83a3008901261cc8048985f13c437e43d98c360f6256ec4f915b930ae6178c2b228609a478e4c2fa1ca3c0413190cc9857097c12e8f3a89570cb42554c278b460752612c4f7065a4a72363c4850d46103c36384191e6d09b60f09227242a09b2611c4fb081530867c4941721f123ce14d82951f3d1aa637a8cfd0d5223bc479404d8402080c0f781ed0792013257fcccd15fe0df43774c198a6e075249bc21926ce24da60bc5ab09fa07525cfcb8d173e250a60ac98b12de25ac3e683b90f720e2415e81cb240d304e33487c30dd1303e16282bd140130365098a8b0d9a2a42562c0011589302e00080ff0c66040a604ca4103ea284a5a8cb5112e9301e0ee866907fe0fbc0358069055618e43744c038afa10ca600c93f106e4d3a5ffc6dd05552ff692f81aa97f70074285802297f31c243444bf792fa00345334bf5a24608648634bf38cd21c243764bf18cd21c243744bef929200744ee896d13aa000407f89af00d2037c0298e2697db10ec21f906697d7140427e8be992922f7600489d897b7276c4f289490cd2011c4e786c3006e1a847104bc785de39e25dcc1dd03b6397c729820f1ca92ed610c90429757146439b4ba994ce142c4ac4ba79aa2083410c9102973f002c4bc4b9d9fbe084c7f34b9b890a19a40ed825703c200dc35180470d8a3c1a5b2c1db16c92e6674f84391d412e5e1078e8308723a125cac20f1c812e4e73b8d7f1ce92d965b28e7297230d941b08e9c971f27744ec842313c12e36003800d12a92e1e318878496df2dbc5b98b64970b0e040a64b838b2a16645344b7583ba367c1b18e8c96cb07745b24b73a60a2dc621f844322b52dbe0ed8e7321ae10fc86d4b659d02083c7524b6383b639c473f8e7296c327440f089ec96bf27540068a3c96bb27e421189fc96af2d5c52280df13852d6600080ff085e106c4ba897912f625fc4c0897d12d6103c21180e520c52d5e07080e3136d2d56831906b088639725a9c99b1346108c4cf40b5816a02c44d04b5192da07d44b84b4993da00ec4c94b47870a0e3c1c58c6486af0d5c312836106c61fae0d387eb0f692d163e982c511092d0e30f8625154d2cee0ed80cb06052c9e0008b2696671514291453b800214ec2914b31822210c42b7877084a72bdc0ee81db04a60aaa596c5390a452cae522842314792ca616582a8964f16942cf8522964b0004591c5230c4e149258fc6830489)))) (q (q (ReplayFast.packedGroup 6 0x12746668b090a9142be28294548a93107c20d84fd0a91033e1a080cea1030ff428f427983b609e4001507f8e4a40f283ec30101b141ee33992b698cf193c34b8c66a0cf021c9885043887233f27f8c30d2395124e16583c909253fa61a281269fcf1d5c4248f798e8e1efc18f45d78bae4d7a7bbc17900853d362c187469e871c947cb4f418e423cb269bc8df0d32176c69b4c8f80d2323c0354f0b841a08647f84cb19276233c2b24105820a040c05381c4891b17bc2464bd789ee238225ec42309d212f25e7c42316a91f2e1028242895712ac93287ca979713dc67f448d89de12322f8cbd7179617c42f98bce97972f5c5e585f919612f5e2f785f50bee2f5a246c40f09193c0e02f930e9d5b041c18d83749a63074447448698e4a3ab2356c219172d14868b7872122cd102e3e6923e84db1ca4356875b022200040ee821b0a421c9c0ea80d701b221a413686330e9203cc1e5831e84db1d6c00085210e4e0364205826c98cf135498a440b8222075443484d508151ec649c88310f622734510933912cd102e3348f010d6e11fa136c11103aa000406c8869074e18440ed81dd10aa0d6438e871707e20acc16782db0d361adc3cf841f18ce0dd4a2881610816189c219874907c20c7c06e8d2304da27ac4ee89af182a2742691ca39145626d460a8a0884db008421981dd0cd2076c1958c7d18c627d453a8a6912aa235c50787cd077a09b263ecb6103c226c450389f9182b0eec6984869874e044400087bd0f8618ac31c87c70f220dd438e86b702c2319c0c7421b8d5a086c08886690eb20754315886897d30784631421b8d5a086c3ac8be90e9204240ee875b0222000433481d5182a3c2c1ea4c15822207543a486690e3a3d341e484d50de12fbe0ee81db171a2e525f4c1110cd21684585c1d51463189c42d4907816202cc516488982122fa45f7421b8d5a044444485af10ca07542c0821a91131ab40ed81dd0eb621541ac897312de25b40f08907059e0b6c444801d12da04440ee81db0e922d443ac8e6f03aa488c5cf49078d5a25cc0ed81dd0eb621544b6832b06b2044438e86c9120e28c43a489750eb207543178633182a25f2518c98b0e7a3c0c30e8980920f1ab44448111181622be3ac81d491131cf410d485585b2090a10dc74906b21d6c08887590e4e07543088f0301ba0c6c7a682db059e086c4a78a2f145a28e44b98a090b12241c1de89b5267234c44198a2b119e18a42b185131461086e7a682cf05b20b6c15980dd02220754308835903b6086c50389eb1442259c4c5838903c20cac0e8890700ce27341dd933900a2364c691888484371f347a682d905b60fe415980dd02220754308830506b231f45b089ed142e274450a894d12e20e242c4832b03a2241c09789b3000a00841df843507d6222458588af10aa06ac2b2821b00a631ca63ec7cd1e9a0b6c1fc82b301ba04440ea861106b2076c1de8f41120e04bc002808d00ce3d0c1958b0b1eee0e240f08c7d194621544a0821b23ca0a5414d8f749eef26c499c894a96170cac3e68d93106e512c49f8e670f6a2c2c4f94f4385b20b6c1fc82b3139e3d0c4a489af106a01443f3808300fa13cc018803313b64c344c74f4da45a1ea40e94f4385b60b644a49339135d3d06000811103aa19a4785c1010c6e18b42414f038eb607740ed8865085a0f544b9898b12de0eac1e483cb0e3a090c3e6838912e225ac364896d056a072c8f2832b240d3c0633493150e2d39d627487cd0c4236ea631ce3f1726110c21d90e28b2b0af415b8c62895716542554e3f9cea438410990c0972b39345ca8e3e9bc7103c2f781409ab7385470f820f24de385a686c4ef0bde343263ec7cd077a22225a6c7cd1ab522de2c88599169912461a381f1048509b60e885ef09e600dc6dd84910b1231f41c4826c892300dc27981d10c9222dc2484dbb8bde164432488b7105536e621c8e5a9b6f08341078e969b6b0a5414d8f5c9b6331745fa8e8a98bb08341078ec68d5b19ac35692130e2d31663e683b325ae512a62bcc570bd217bc62e4c5798b2179c62b4cff8f9a33fa358c6090d621eaa6d4c77f2631368e23f85d5182d36762cf85a10e053616327865d0b09359e28281d49a9f12540ea4d3b8e4a3a52692c699254250648e384fd1bc53416749840d1ce2367c0ee8e97048a11b41078ce58872276260dc6290c5a01ba5f0c69128012eae7478aeb8e463a7231fc3010dc64df431f873490871d1c3a183c710852b260bc80d2909f0afc5f0484b89361254267840127220752404c0451b46011a403c77f175520160b68852828316540a047f387de0fdc1ba47ed89fa142c0344573883a1ddc282866089a3131c23f44098fe6212c6db80a90a4610246da884b1b6e1fcc9ba924f0fda13449f985730b86213a3f9c4091b6a212c2bb8db688133c0c6d8880519ca02ec2ab8c1a817702ec0e7880519ca07447818db10876003c3f888951b7102ee0e7880519ca07447818db10876003c3f991d51012212c6db81cb014a02ac0548d3b1ace353c6d48807017600ac07382e705de14a46928305061a1cd439b875b1b0a367499b8408900b212c6db8805096a2b2400080ab01523c046b38da91a0a00ac6928c930b9e120c34c94669593201425a884b1b6e2b246b391b118fd2b264258db7039e07440e580270056) (q (ReplayFast.packedGroup 6 0x221e33486c502220e541cc8737009615541168ced08da27d4539899b00721a8c7a54653937a2d0c32947ff9362272c581898c887b19a4685847e886f1d0421e8757086d1e562c8858b15251b1e08881dd1ac62bf41548629097b13340ea443d8e821d6c33487870f0a1d241e08489000210b408080dd109210f2244d403072e054444886630cad10f621a8431083619a43c287870ec647ec2448b430ca612f42c58aa513fa1a8c8c0843d2311194e5428a83077e067449c893f24ea20dc58081a7133a04c4a4144bd8222194c2f785f50a562a6c0668c3c891310d420d89b11396270c4e689bd0d46162c30e8de50f2910de3a087490eb619a43c383c1086a10c40ee81db0ec612240e982430806214c1bf839723f6012c25e852b086e194c4d8898d139630ac01c86a308723d22329c4ef03962d0c5c48a0715761a8c3ca4437886a10c40ed84370b1630ac4fe452b8bea17dc4d544bd937a2a144ed8a2913ee072c5a183bf06560af45a644898e9219a43c383c107f24e941b9440b827a1eec20591b50eb6194c218841f06861d8c3d187290ffe14ac6b182cb004212f43bf86c70d22122453c89bd12ae2a1453e859109ee179c5c446c793b6277c5718c5713c227ac2778886897b46d42958d6305960acc3dd841f0ec61b1c25e869109de277c57189e113d617bc443c59119fd1ffe3dd866903a60f246f98d628d8f1eec8da8763056614ac6b18489059612f2295c70d04d912f64de8a7b150a294c4ed8a290396187c62c413d8ca610c420f80010a4604440ed83430ec61b1c25e87bd0f7e1cec39a872f066e352c3d1877d085a0c0c080822d015e047459d81d5179a139409e8a6912aa29ac5388a6d03a21f44471413d8002058466588b5137204f409a89c4897b10c420587ff0a562a4c4e08a79153a187c2038489127a1c5c27f88c1097a2a1a295c40f0b2214ac4de8a7b12ae2a140e58bca8fff466c21c9190891313bc2078a9312b6270454b8a9d0b16074430f840719fe24f4244890b110d1b1e8c2872522c5102e5328a6912aa26ec5358a750bde0744279861f0b12102a329c4310002148c08881dd03b60d0c3b1810723d61d243a387bd0f7e1d640ea84e50ca61b1c5328a6912aa28f44dd8a6b14de17bc0e880e50c3e16243e9937720e641c4822903b0ffe1a8432346538eb6000408381dd03b6215427f80210692194a363c4e50eb6107c0ed83430a1e3b3c3638281008a0e8c0e982d100423ac475c8dc11d811b1e3ad841f000207740ed80470d8e393c00f802102a6090c39b83f90ef61df40b094509c9f07740ed8e4e9d9f07740ed8005048a0d245cf8beb12d91b1e20f81dd03b61b1c0578865003e393e1228b931b622f6a363c75b03ba076c72783490d8e008415982429c9f000400f80d51c9d1b1e023875b000207740ed876310ca0d2406c80210e520bfc12185f105964e941b98ecf1296256c4b28957128a00e43634ecf9a4e3b3c4c88ba31326269c4d5898d0d3e00dc0288b189d9f213c18989f3136204d477c4d27950627dc705899c97632584337896296b31f4c3e88ab08d23076c0ee8c630d220864106910c8d2307740ed91f31d5d196e3348d2709c5194e0108001020e2d644448b5723490d0e3cf8bb10d221cbc1a1865b073a3b3c16a81d324120f1c5f086530c5213fc7be4b3f822222ba329cecf1762196c16a879f0e5e0d0c1ce81d32412214c1e28b3f0ca60f1c348920110724f44a294b3f9762196c1ce879f0e5e0d0c76782d503a648241e38691240219f441c93088ca71e7c3488bb10cb60e7439783431d9e0b540e99201167e194c90483c70d761a6c937926315c639d63358e751ad1194e5d8865b073a1e7c39783431d9e0b540e99209078e2f8435d869b0cfe194c6b48ae31ceb276c4ee89df13b227ac0188e74a4131a443cf931ea4030f441e18786967f01b4103879f0e5e2ec41a1865b073a3b3c35d91f1112210bc010804516762e7c00080ff03ba076c32d8ecf0d7610643cf93d117723c2c8f98b3f147a037c4bc51f3972e2e4a5fec62317f9476e31683c502ae07128ecc6cf00aa475c6888f8d060208347bf51d78d9e01547aa4ae783b600fc57351cd8f1618ac3c344c188461302571c1cb03a22b8a8e5c00d0ce636fe6df8ebca3770f4c03741659c3e059473551b19c5638d41078e28a34b2e7c5dc4ecf8f3e1a4435f872f0eb23b3a86ac2c721a93b3e24b84a103aa17547674f0b9d2e3a160168e34973b38ac74584b91d092e565ca8f0b1739450e4d38b531336264c4cf86cf0ce6465a88dc0511f8d43c62f388e2a1cf064c2ab8b5701ca25d2872c9ad132630544cf50d985aa1c7286bc7cd11c3189468647958f9e13bc2fa88e124ea1e525ebc1d10b162f5a86ac32503ea3522860c5fd0c4e0752741c5ab08d1196e3cf93d10cb5381639290548cb747ec86a8be10bfa2ec43cf86910f0e0e5436085050e5e0d0c32d8e0521823a0a86ac79f0e5e47ec348879f0d8214143de8f7d8eb23df2867c7bd115d43062ec815103aa16bc06a4e838a0a0dcc23a8e83078620e2687c61b09d21f3c6874e059c0a0c0a7bec1d5022219aa741ce830e393b3e3de8be09d070fc41b94ccd801a2c2671f8eaf041e3a0a0b5c16b0b36044e95a811286330c6418a81d284c73b3c1318f7c8ddf127491786ee8a93) (ReplayFast.packedGroup 6 0x90c336867f03ae271a03ec6690de21d6c0ee81db168601f490d8243000a19b4341867f0d8e06fc203893b127a24fc455890b106e08245098a67151613d41a842098412285c507858b09d20882104c41703ae29720dfcb43154e2a445108a75156a0174260407d9686072c33486f10e5206fc5538a63152228e44f58a2107020cac15b805d0412512c65183eb1b2622c40648cbf035604c409a80e1135a262c565937f069203340188005153a01f44b380171a1229d42e68a8484130b8469441bf839607740ed87cd080e24fc49a8837037e13b402e86d1082e3dfc7c68fab144a275c175820905d22212276ca0913a217dc16282bd14360d644f6441780ba1b4465f8f9d06c23eaa0dfca551456277450982b72895058e17a877f0e821ca43ad874903ba1d8c21680dd02c606fc0e58b43082e13b43e683bf080e24fc49a88370356013c34a82ad21ca348c1d381d3056617dc60a8a55289627722fbca0d28962742276c1db14c62a4451c89ad13d60ec41c083a7065613b41ac8883140e28840378c7d00ba09347ba44ed9522072c0ee8afd156a2d146c981ab009e01741568a20882f06fc17a87410eb61d243b184ed14c62a444d683a703a635e416882cb15fa1b1c5038a2100de017420b44ed96861d243ad842d01ba07740ed8437077e101c098893f106e06ac027819921ca2b2c11684898eae09120dfc74105ea1ca43ad874900021d8ca3889c3139a26344df89b5076618741d387b503a624d40df89af1af20b4416582d715fa26c403786c71366251c02a8417849a3e720dfc2b30f9a0ecca2581d115d206fc4a382db138d0ff60ee81db163d058e00087490e821d6c216810101ba0bd43bf87290ec6058c1fe8417091218742fb863b28e20ecc3da893d0fce13b431ec72701b118ee0ee8763077e101c09a893f14aa20dc60a81ab141a013c34a82ac8bef1d8c06e84890c3a0ff4000810108661d043a4843728e20e141d987b5127224f48f187e709da02bc11681730bee17cc4de8cad138113b64df81dd198a20640028017135e251c03484ed05861a54156808300aa26ca20bc2f50e822a9c4e684170c4316242ecc7271539105e3bf8a63026a0ec43b183850e921d043ad842d01ba2a9c30f81a7106221f41b58833119e1c942b143fd87fa2a9c4e68a63152229d430f83b1026a108c2c581a70aca233c41943fd8bb212241fe8a51082e26ea244c9c314b2105e09a843687fb00042c583fd28e226fc1d9842319621ed21fec58b086e101c09a893b14aa233c65742f58e821d6c3a48111000219a43b187870f0a0f0421680dd020216bc1fe8df905ea177c20b85d90c4212245398aa513962a3c2c584231962101a310c98d134617645a9899b080e162c65845df82a2520a2ecc63b0bb1122617a81110cd21e143a080010e921d6c3c383c1085a04042d783fd1bf21d8c2fc84170912176631e861d0c42177c53544898e8219a43c387850e920f04000875b085a04042d783fd022237e420b85f9039a0bd43e680dd0ec612242038d57127112264e189bf087a26ea20bc5d507f50bd608886690f0a1d0400087490eb61e1c1e0842d020216bc1fe8df90866037455389cd15762a4430f81cb0f9e12241b9940307f20dfc1ca8399140e28e44d685f9087a29d4281860d13d60cac0f085d905ea2a7420b88491d05176634d869f156a19f46d7443d8b16108c274843c89131f3c0888df9152217640a883fb03aa26b453a84e50bf2162c211843d918622321fec7490e821d6c3348787078210b406e87850ec612241fe83f906e604c40a8843d0ffe10dc50389ad16062aea21ec9bd150a10de5a183bf0fd50ff61fe86c90cd21d043ad87870f0a1d241e084890d8a000421681010b5e04440ee8853055610f4363862903aa305c9ba85010eae10da351c6a10d462aca21bc41b03ba076c1218021110e17443668a85086e28e22e8c5d11421221e0ee81db13ca29bc5008be914651ec628080208d8f3034329d2730da21b3c55a45df951226fc548858b171110de4f58a0715762e6c4b343fd8cd21d043ad87870f0a1d241e084890d8a10b406e8763086e194c3d885df06e60e6402583fc8ba3274450489ed129a2e6c50f43fd8cd21e1c3a483c10f0a177c1b983f90ba21d04000875b085a04042d783fd1bae037408881dd03b621242a08b330486331436382ab110e00840338c171372238c4d9894d00a6284a471c8e300a201544df49b99f923b6c2458fb091c7251c4b38c151751221e03885010a162ea44dd8a75182a283a363c90526461b1a3d8c7630e8219a43c3874907821d6c21680dd0f0a122421b86530d8a000408085af03ba1ec4424888711c60dcc1fc86c7245a13fc28680690d29238e08881310bb205440ea890526ea106c47180ee910f00041e0842d0202076c20f8737072a201459d8373045a04c467688e28f63221c20f841b0ec61d0433487870e920f043ad842d01ba1e1424486530d8a000408085af0222077442485532462331461e845f002e14ac0ea86110c5217640348373055a0dfc3d892750f3226ac5028ab312ca2a3c50f80390d4201541af48878ec61d0433487870e920f043ad842d01ba1e1424484370ca6000408085af0222076c424888706e604c42ec815103aa4dd447188051f85238e057822d08da27d45398b351335))) (q (ReplayFast.packedGroup 6 0xf743de87bf0f7610b4522874704b6037c4c085af0692075417181dd0522367c88383090556285c14c8f8309e3023c033430983ba441c6cf80970982019c50b82991f050a464e180df13020ec40e5830909e20a4404b84c100ce285c1b4d4111f210a468998dad03ba2044155837f142e0da41488cda89e3077427882ab142e07d4149829513c219647d544f1812e130450b8067052613b614a8faa8983025c0ee82ad05961fb4010425b87ba01f43df842d148a1eec4e181a714b20ec40ee81db0982412481a903d20be0a5450b82ab030a0b2c16682cf13fa27844ae8aa104be096c192820f0d1913060d38a5907ba01f43df842d05c6291221bc1db073e32cc18143dd8eb60f746ea8a2e882f077415b82c5142e2ffc55043dd87ba26043ad8aa30fa20ffc1f789c3034e29641d8807d03ba0e0420583390f7627841558a17056e208433686710cea2a849848a6a88171d6c3a343dd8eb60af619d8746834f0f740d389c300fa0f1c3c08a9f062218643be8aa50bd61d8c15e8aa30eb610b45228b57076e26042058a2f071a0c8c146440b80020e5459d86d8857b0f740d389c300fa0f1c3c08a9f062218643be8aa50bd61d8c20b8a4516ae0edc1948981057a0a341bf838d072628bc59d89a2851b1f3c0e581dd0f32249c4998d93194606a4159804f051a102a15ec7cf039607741a08345145e27841c68799124e24cc6c98ca303520adc15e804f142e0d544fe44178efa2a943e783c7039607741ea831f06721eec42982ab06420cec4f08a2f142e26041c683bb056e21da1eec1a7138601f41e38781153e0c443be81dd07ba2ebc52283d5082d0f766cf80010eb610b45228b57061a260484585af10ca056c0a9828b819a1cda0d3c07d0f02000429381a7209a1c9482441a7938601f41e38781153e0c443be8aa5086e291414581a6862304c409b83730732268a0d3c3b70c3217ac3b181a7106220cc93a88790f320f7418844378efa07741ea873b082f214c398428b8f022a7c0008527078e1df40ee8763076e1c9482083070c322a942f5828b145e0e541b981310e4a200a145caa50f9e072c0ee82e7071a1cc43cc875b124e24cc6c98ca303560acc145804f0817074c68d8a16880f3234442435194be093450e41a5886216ac0d2432b8002040408e82f58b5216bc174ca470e69082628686e8834b044456c413d86b21baa03ec0010ec61d243a0875b05ea01f409e89c3139a18743e681a513821624104877f28e20ecc3da893f0eb218a40888df903aa26f427285010bde34c44a342098b12273430e86690ec61e344e2839b07820dcc2f38513085a04c42de80dd0f26236a0d2c2f50e4e1d0209ec07d0e821d6c3a48111000204f41e4842d020216bc0d287490e821d6c17a807d027a00041e4842d020216bc174820901ba19a43b1878d07360dcc09884370bb10ba61e4842d01ba0444334876309ca0754314878d07360dcc0c38883026210dc55a84f912cd08263a487410eb604f41e4842d01ba072c17a86690ec608243c6839b06e6220c0988437154e2abc55a82e18b12179c3e988d4841300043a087490eb604f41e4842d020216bc03e8111034b18a40ea816383ba131426382ac827b0bd43d18b4305ea1d043ad874900021d8c09e81630efe0f041b9842d03a604c40ad80dd02020acc21b8aaf144227ac1dd8d7905ae069c55a8967106220d402884f911b21f9c04085bf0062179c9c08a9c82c704f43a082f500fa0444334878d0c52305c3ac81d51bf213fc2f08727034a1d5c03e86690f1a18a408881d509fe13946fc8741182e0bd43ad874900021d8c3cf816301ba040418d81d305a22c54a288209154e298c55a8a07150a2a744d685890fa62c4a104c4370412295c09a89a0841308245c485890f2a29aa104c5f30bde26720d2cb430396275c4f589e113a227644ef89e513b60ec42c585ef09e1058e28084ff0eb607740ed83d51d9e090c13f802117b504f603e82f50e821d6c3a4811103ba19a40d280dd063e0f043c68629027a13fc670826c827b01f43a081110cd21d240ee875b034a037418f83c10f1a18a460b843107560f5410382f502c62d0c0e581db0e521d8c344820909f61404393841b00421e7c09e82e104fe1f342038887126a1b3427642098e820444334878d0c5222ba0d2c74105ea01f40b187290eb61d2408886690ec60ba4104804f00ce1404424875904da07540d286290f1906965a181cb07820dcc0e9813105a610dc0d28a3914422ad4503883706560eec3e98e6682c7058c6b142e9968601f417a87410e9204443348763084210c460b86290f1a0f041b98131086e2a9c51083bb034e20cc46786210ac908263a082f500fa058c1038b4303961ca408886690ec60824240865b0efe368c280868900421c9c17087cd077e101c205893f126a20dc27693390d9a2582170c41b150a29d454e840f0d2108265a181cb00fa076c3a082f50e521d2400086690ec611d43c683c106e604c40ad84371472288455a832b07761f4c0d388371cce281c0dfc6bd00820a020b1c4ff01771d5c136407d8cd2120c219874105ea1ca43a4800103ba19a43b1877f02c60eac1f683f106360f24378806f00fa51c44e189cd137e26d44d9861d0f6a1b4449e890b037e26bc15b8c591bda02ec69a82931b4906fe3ad81dd03b6) (q (ReplayFast.packedGroup 6 0xda602e80531299096e3288297052203149ba807d0f761cec15887bf104a20bc5fd8865015e096c278875b03ba19a40ed850b0a0e140404b80950d121a540e987a305fe1afc39b8281019a0ea432c8781039a21dc1b48879284221f42118b5d18120784818487d8cd229b453988d713ea04dc59a487983ba076c81f9037041e41aa43bc9d913ca27744ed87d30a5610f2417c349105e142c28385010d12106c17589d9179e2772417c6690fd61a248d2896d12922764401800909f6397c72e841b1b712096334882189fe2066282847e900722244b642b98eb607740ed82b88c9314343ad81dd03b6163c4178854856301f414b873b0f761efc3ad865105224dd406281dd03b60ba41a4800504b613c4401801b002a0ac415cc67f10a90ac632489b31376251c4e3858b056226fc367842300aa3ee2158c7d305720744272800103ba19a43b184fb137a4dac3bd8781139651c42fa869d070e1e6c49789310fce242c4748083185e1584158464989ca19a40e5861f01ca282c5248a3d12a21f4c2c580511aa21fe43f388bb0c92206452084fb147e4dac2fa877b1499206636783d8900713c400284e51006163c1b480e5141629244088021147a14042c586731482088494881d6902319a43f543698cd226dc4d981f506d21fae27e87bd8a0611fa1b4c9c71b3e07744dd86890ce60da47c5458f8a1a142401042978ca20a449ba80c500fa07743de87eb0f7e1eec3a382ad085a0ce4190833706760e342768bfb102203842c789af052e13fc2868509137e2e7c4a389bb08460154718481197f60e340ee896d130e163414b84ff0a0a1434284897d08362e7c469897908462e5c75b47eb8ca20a443f5807c9007275407289ae8f7b1944148807d0f7a1fae3ff83d110051ef60ee87eb0f7a194414880c500fa1efc3dd8747085a0ce4190833706760e345fd82eb135e25b44eb89d313a220446cf8db520a120460ed828d06c2360c177802d1eb1200e8da81dd05560f543a347ff80ce140403747eba36a0ab23dec2910cd201f43dac78126d5194614886510cd24daa3cac0370f27002c6ad477f8bda17a44ce47158e4a3f02389c58d0b1629c232cd143131d194603e8001020e040439d82910ef6194432c872e8d2b187c30d89be8cb74a640ac4659a4fe059e32e81110cd2059c2aa465180024bca31dc66909f613fc35f462180a230a22fbc2cd055117ae21d89d88bb31cd40928a468b9b077415582ad059a01a2260c1110f7a33843a3429180fa0444867829088b307740ed926885230a443a3432b822211646c442eb83ba2ee4175832a85d3439c5ab896a8523031403e8111000207741e6829107fe0c843ad8339066e0cec08087bd0f76075415582e906221a2a174c5870e3a0ba414b831100450a5e0ee81db098236c414b8bb905d708345da429783ba338c5ac84ed056e16f46cf82970b9a03844e489b5138e19c488182eb104117365ac81dd12e6261c4c2867115ca440c49082eb194516f614a8db689db26cc0708970898307740ed832b09da03844e489b30982271a276c1dd03b6261c4c28971098319c486890ed052a4312195c1dd03b62ee4818821320710ba60ee81db135e25b44e880e105d240cc81d829520610ba64b689d313ce0ba448183118b4a1cd2174d05b05de05aa148c07d079a044400081dd063e04043de873b034f07540d1c11d0b520ba2062c07d0222069c3de80c506560752062c07d0002069c08383cd02020cec39d8aa30f76068c0628291082e0e34188921a882f367c0ee81db048a2784184cdb71ce2084c868429193860f340ee873b1546031450b83bb09ca1f440e581db0612074c120837f13c20ccc20b888b19461f9c490838d09822a84148835b07ba1fb453544c1a8a64c244ae8a6b00162f521c6c68b0a121a1a184ca1706120c444f0838d07ba1c5434343dd83ba076c1a7829305322fd21a7c1dd03b60d3c10982191ee50e36048806686d30a4c14c9122869f07740ed8f7b041a3e2a188c3f9142e270c0ee866903b635e416b82d1048a2a844ae806713fa26940288a7b0d86011c35080371db10c261fc8a1726ea0c144e181dd03b60c241038d7905ae09144ae80670d0a014421a8e2b0ca238c2184ca1726ea270c0ee81db13c20a4438a8713246213fc2828a6b151201bc20d91f300ba38d2148c9e11546077455086870ce23b1c14a8e86818b139418281dd05120ab424982ab059a0b3c02787ed00d22784159895d154229ac25a8333018a165c0058c4b0ed50a3614681dd0521068e03e81dd0002069c08383cd0f76096c50b81a309e208b4146829189da3e0a146c1dd05260a64883422d86d2367a0d1c07d0002069c08383cd02020cec3dd825b142e08b439d8aa301ba270c0ed8763051a0a4452c81a3026204d44d1828f95964a620d1cd9f0776076c0d18a2f06060e7c1bf83a113460db455288811601068e1dd87d103960cbc1c0836d10fe21ec41b8885051e068a148c1db0efa2014398428d938601f400081a7020e0f34080833b0f76096c50b83bb045a1cec55181db0ec60a4452c877d0f0220145528a9f145e17ac1c6861906220cbc1464291800a139455187d11386072c0ed83b1069e09344fe9373145e0cbc41281d30566025c445895d0fce2f5212dc1dd09820aaa0d3c9c300fa04443b181a714b2) (ReplayFast.packedGroup 6 0x1d9e3b3825d04be3b9a082c669020a1dec9b5479592a20b7c4a941bf83b606fa34ac43b041a4452295c7251d7904163a3875b0f7601f41e9810506264c6c34a86690a561ad6283850108fd14ae08881dd0d6a011c0c783f9055614aa35ac11103ba13ec03582ab07f212640c7469580fa0c4c98d87bb07a606141d181d305a614ae263806a862719a40a5887c84b7465421d8ec4820b1d1c3ad88250f7601f41e993750002076c3b1825b040e041434a8313030a0a0401880450a16140404586892286219c0e680dd0f322a945598a83151e29cc3e9852b0d690c4e3b1807d0f7620943a3825b0d2a0414103804b0f6a13f428086890f2a1e4c18987e98072255a3c9c20700421a2433481db0fca1a8c5f2879312ad1a8e35188768fcb07740ed8f151e0e08347104795840e0084025866903b625144c8899d0f2a266a3dac76300fa1eec412874704b61a544934039862600e44a547998bf20e4c3cc89310fca0f4c32e864f258205dc09880af26360624047812e8d2b0414103875b26ea197427284fb0a06141c0108695181e010c438895d0d3a1f3c2fc8b01125e24c493a87e70fca1e6c01987e9010a02bc0978b9e8f3727f44b389f88d2b081c34483d303b60614140806b228600c498d813125820e045598a8f14e6293450f86cf0d290416103875b07a64dd432e864f0cd21a6c31d86bf0d82140c28381850d12008403591432636219c0828131025e02bc43a8ab312ca29cc52690d5143d096e33487b504b51ad630d843c8d3b076c1408947151d182e189860b14022814163869d07262c62305c1dd057e1a8c1c78f4b1e463c5458c8295143d096e3a381110cd21e2c12d85031b45096e334878b104a01f40ed876304b613ec280863b008a0a043cd804f00ca1ad4305895714fe2a0c529899d14222c1434f8313049a3c8a305c1db008a0a0430589a313222e8c4d58037109d268e0ed82810626268c5028a610d462d043d349a383b60a04189852b0726213c50089f3145e1a745a0484f857e1a8c58c460b83b60a044b0894d12ca254c4a2894b049a1a7430546b580fa096c334878b0f36013c31d81db0a0213ec02282810e8e20941e984e50ec604c40d689a31396001400f8865015e273435a8965128a2c0c4a546b58a5600143ad84e503ba076c35a82430566020c3fd927523c605c45d1879913551ad629580050cda08f40e9837f0d6a28bc01b884f24b6269a517ca011452264235ac52b0d461ad45008a2986264b2a4e6cd2712ad272e0ed87470eb607747f382449387252c004896e9347140427d868900423b3c5ed479b8bc24c6a12dc7470eb6209403e83d30c9e19a412d85070d7e1e6c433810501ba26344f289e113b627744ec898f0fa6186c29581cd087926360ee81db05ae0054120479ba6ea076c048808f0116486c14088da84b74dd403e83d30f762094244806b263604c403e937507a61eec412848900d6219c32781050e8e1d6c0ee81db0ec6096c01081190f361fae3ab82428f3700849ba866905660b4457b86c100861fac0e8879b128e1f3c4ae92c10bf22c04019927513fa259e4fa861b17ad25760ed899116a630aa244c1dd0cd20aac1568185059634cc36088da84b71d1c3ad807d07a6197432781dd03b61d8c0358867020a04bc057848904b5251e0ed8aa5140a20bc539425b931e27a41c9825a927319a44fa88d713362c0c53949338a0a249e334847e91d307740ed867518c6238e762825f1d2d236e0ed89e1139e277441789d8919f077416782aa91870f4c0ee83ff062e0aac458c06b10cd22ae018835e911b00dc350835e90f707740ed887a910327741ec89d890fb05243c5487b868a21e600f824490ef280434e8a0486d714341b5487183b625744a5895912aa20be2118c2a8fd719a4360895d12a225844b2895912a625544a5894f08461a7c16f916a870325149608964829b0e040a647cb8e121a1c34282cb09fa2fca1b5c6690a021c4402f86ec829b0eb40a682df10e221ec1b5479b94822a2c52a8a2b0fa61e061d68e768d2b0b1c0fa83250d291c460ee86690a0217dc3764695801641ea328c8c1097d18861859384870f09942f48cdc85e3001468842b1899a19a4035850d0dd90a5e26682a1012201aa148c70903ba076c343868508ca090212dcb010bf21c42062c1dd03b60b2c1208d8b055101f614b875b0ca20a449ba80c500fa07743df87bb0e760ac4412825b05e20e1c2c5c2cb05550e1e28084fd09f6139400086690ec61ffc9b593a50ef61e0435f8387138e26f44e594710d3a41748168361209d0e1e3cd8621070e283402883a8870f187c0e58c2900a2283c5088a1f0b160e1c34a462194ba188450d479b8c3e072c4ab895512ca254c2c5838712c21a562fa87d30d3a49743cd43a983ba1a52178c1dd0b9a1ffc17889bf14262a2c3e982bb0752256402886959eba3d6c14a8f648753290450983b50396076c03882d7175248840e9858b000a00541bf897d16f60c9c9a842f18b9a1ffc27281db07520da428582d724421f2c0e98005002a19b41bf869500ba282c50789710b1608841788b7a8d2b26dc4d989c712d60ed415d86cf039e0c9c8f0436986d226cc02a8946875307743348f611eb63d942118db50f7a283a12dc29126ea194414b807d0e760ac441280c50cd220bc12d87eb0041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c4a48bdd12d9102e51a8973146e28b4300899485830a4c4e841d78eb6075c2058337028908864c792c113d1075e3ad83ff0122075c8da871a83af26ac1fb83ef00fa00040eb8339044223a48d489a1031108863ad833f0e6a000419c810307ee024403e811103ba076c31c886703aa1d842d28b110d0a4b3412241d78eb637543ad86871356076c1fb83ff04fe1cc439a89250866196401182c1020a303c3ad83210ab2208c0eb8753154229bc5458985123a003427488ad0441208e2c6859714d515662198aa314e2261c411800d1d6d075e0eb8a67145627e45fb81e10ab1075e1908753123a242c45683ff07de077427581d7257a1b241558a0f142e25c4006822085831d6c190896d13ba273c4f389e5120613ac160859b125a4af232cc09100fa04442d2846903aa154c31c8658925b0ffc1f781dd0d921b3c15589d0924b1d6c39a86871356076c1fb83ff04fe024403e81110c6e075433085870ec214e499685a51622008c4f78031110e24944b689cf13a6240c4ec8949058200246128b9305de3a92492c0230d0e2e7c5b2852b0d0e07744968b97124928164c2896f0d3e26224f7c06126f50e061c089da93570fdc1f7807d135646a44d08dc903852686334862d0c721e320cdc75b0642268454d8a990bf2066a05acaf5016a25fa4e5c04313de26544e98a33146e253c019869f0fc926ae20583370eb61d043da873092630ce43a348db803e4dd40ee81db071a236c5cf88d39c2e350470a4091904a0242461c4ff08fd21ae394863c81231ad4048482f905e25f23b5cdb1067a431c10990ec81230244469465991d22b2a048c07d01221dac3ad89310cda26ac3a483cb085a03cc4619375000207740ed84fb0a06116412289cb0e521c9c3d1841d01ae074c50282c9037e01ac32c886b120e25e44a1896d001647ca502c00101ae10740ee866d03b6091444382dd055a06b46368acb11b625745ca8673120e25e24e5c1dd0cd21e1c3c2815723b646a403583f9055526ae33489ab125d24c603e80910cd2234c49889aba7da268e33486bd0f0e1e141e28157280524c646984991261259e334840505a21e1c1d281d292cb076c1f693a69263234c28184fb00fa02443b588c30eb64dd40ed828110e225944b383cf02d61a2401088db0e9224c4216895d01e600cc5cf8a07140227e43658ec692cf01f49ba80911186234c27d850312ca076c14088710c9e0444035896700662574474818f07da07124b3c6c7140e27f450089f913ea27b430e82c716ba0154674496583b60a044b2816b0d8e3cf43cc87e892cb076c14081dd0d12008446d8f051c3e0834789479983b61e62469c09111a61d223cccf091e4a097c7a540398f3200e44fb494783b61d9c7704931822219a4474818f0f460e643c3492f8cd24efa474c669029605243c648d38cd211fc03e83cb0c9e131c9d281c48e27077438948c38cd21314374487989fa140401088e912d91dae04887408e27019415645bd94ea29bc2c5c6cd141d0cc6177942085ff07740ed8db103b624b4876416b83ba0f3c2c54105820a2ac43398a70820b19c433a8a6e812301f408881dd07a61eec41281050e760bfc4978c472636319406e8dc902d6024425a833100d60aac0c283f9031e1264023433d83ba076c73e8c5d1d150cc6088808b031e0e7c1d3873082d707740ed849302d6142c16b91f482d707740ed806b09fa1a1443c40918ed6013c9ba84e50d0e2fec048816b00d60cc44f3894913ca2fac16392c682d704440ee82ab00ca0fe40b580af03190cc6027937509ca07740ed806b09f613f420d8b8d0662258c4b0895517620b1463185bd257d02460ed808b01220cf446145bd809e13940ee806b09fa2e341988955129a2ec42de8e8686630cc41618083258e1ff4551881b0e2604523b5c1dd03b626044c3898512fa163427e850100ca1a1400f894312e20914163896d11a62e7c1998db10b7a1daa497c2ff00fa19a40a5936a91d313ec5f58bda91871a1c33480710a16141c2808ba908361b0c54689dd13f221f600688e890ef19c495f482f83b626044bc882f12dd05ae546897d15162774199867102d521ae0ee82ad03b62e544a489e513a2475c4ee41eb800207aa17fc1050e76209433482ff134a04cc342484f805a3c8a3dac0010f690bfe17f8489892a12223f4cb5d13e91ed63bd877d02bd122620d84fd124d0e464c889ef016225ba1c0c9e50d42273a17fc81105fd00e63cc803913210bfe00092f3020a1cec03e83d30cba000417f87310f421dec3be80d302be319217fc3810d6a2094082873b16b21eec03e83d326ea1974272800103ba19a40ed8763066e10b4079801f048a0e4417f81d306060b7405780d5055a019439686c1091221c44ae869d173e382c2fc8b0124ea1e6a17fc1110f460bfc634439183ba076c35a810500fa0f4c19b842d01e6007c12283810e7620943dd9375030a0a049b9869b0f3e02bc31d806b0cb24c6c098839110ea2e7c4358a8f143e2e742de8db087031ad4082873b104a1eec03e83d326ea1974327800103ba076c3b18031008601140c284fb0a062694253806b11864c6c6bf81311bee007c122865925821ed49b980af01aa1cb41c08ab3156e2a3c50f89e90ce247623dac00115921e8235ac6690d691e663cc80330fd11e664a280371339) (ReplayFast.packedGroup 6 0x26762cc8bd9121e03249598add022a0a4c567491783ba007c0ed8685048a27544ec896d1292240c4f28009196a3a1c752890f061a4acc696490583ba007c0ed8685048a0a0448289d912da273c4a48903131e00240198e1e920b1a1400f8b9f11a6041446ac0291d2d234e0ee81db11a523361cd873091970af43a1487f8b3618541c3484f85760b1c4a6480593f228043658a068fc71ce403e47db83b60a040ee8edb1e4a1e643ed8f168f2f1ce43c3474d8e5a0352300c84f1db102d605a8601132919660ee81db172a251c4e7461380fa18cc088859f03aa140c1f989268b2b26749608a828ac7262496089688a67033409443f583ba0f3c15542bd80fa18cc08881dd01fa4bb41e583d5057a0fcc2cf81d5120a142c155806a857b01f407e81dd07960c7c19b863302221cf49768001012207540eb86ff0b090a3e0ee81db05d62e7c5ca8b651c3e385c6e98e1483af132c21740918b3a1cd203ec11101220af40ea8759236a01f20cfc669188e30b40e1416980022cb203ec09102220af40ea8001165a01f415e8091022207540cf800102d210c42d68929043d05a615e80910222075432c816903ae152c147436d80020dcc1cc839501a50cbe0578111074e03440e9818f146a0acc0448031184a258a147c0af00fa067c15e8091022207541b680010e2603742c3872f0ef6044c11ecaab1532179c55186130a2608f2089c335022616da0ebc0af00fa0f4c0cf82bd012204440ea836d00021c4c3a38c6501ba161c4c081d70b4a25fc397877b1306184c28985e7047b158c299920d1199075e1e98c65022207542a585b082d301f432c83d3033e075c15e80910222075400087130e8e319498d858703ba076c0b4823d1302261c197828f0b6225e41fa854f0d1625b45ca86750b2a2e9c177866118c516560ed8bc716c90fd64bc8005003e1164030866d12fa13a4a3e428f85ce0c4211ec2e700fa067c3b181d7057a024408881d506da00043898735065a0f4c08881d500021c4c3a38c65263603742c385a5051e153c002801f07ea116411e811500c2062c336868503a64acc38d8cf5123e1a6c3a989aa8a9f07740ed921b048a0b64342428f83ba076c011868b0a9e27645ca80b1051e266a2a7c2e703ba076c2ca800d172a153c0588731159626a22cac9e713c2153c004894900c22774211861b0aca232c48a8d9a8a9f0cb4579416980fa19641e9819f03ae0af4048811103aa0db400087130e8e319406e858703ba076c2a7887f0b4a05a451a8973144e0cd41d781152566247c3a9866d0cea116457d43af800a003400489d3129e0b5c90d41698122044415e81d50b4a01f41e9819f0ec6075c1b680010e261d1c632931b01ba161c0ed93730606201457b825306fe0e7c1d0816900461a2c46a8b590e9a0ebc53889e723962ac21d7c1cf0b6e0cd448b891f124249d495981150f2e4b74a0a800d0b2a29441d78ca28f2f1e5c5398ab3239627a23a6c98712e225e44b4896d130a25dc50281cd09ea0ebc3f1416983ba076c121921b0cda1a14002801f0e36018434d89ab0e9a236448b8169131126ae5518a8d14e226a46878ab691b31d3419a933e90ff101c516454f80fa19640cf81d7057a024408881d500021c4c294854e8e270f4c2d7873b0311093621f89d884370d6449741bf9482282c3688a4e833f01f40cf821b062606fc9d2421b833e024408882bd03aa075c00081db043609342d585a501aa4dcc39a424d8122044415e81d508621c4c2d3824d251e0af4048807d035a46d427147138436024408882bd1aba075210dc19f0122044415e81d503ae076c2d7821b26e60474126421b8122044415e81d50b52000406c821a8b7f16a42d78734833f0af403e836d035a0244947819f09c604440ea87592369067e0cf809102220af40ea81d7000210c499685ad0b5603542a7c735080f076c18187a30e5d0db60488111057a07543ac824c865725a44b7803312850bd6000854e849b075c0ee8f790e81086e0488111057a0bd40ea419f8122044415e81d503ae01f4517819f0b5e16a459d8734833f01f447483d303ae28bc0e982b30292052c94781310122044415e81d50b0e07740ed8763043616ac2d289ab10ce067c06e8421177e0cac57782450f761c4c20388d90b7e0e0c12683af14660db420b8aab10fe184c9e045bf94b2295c2df8a5a94670e0c1d78a3291b3285c50c8a150b7f184c2f385650b7e23644664a33866a1f440e782b30b0e4ac2203c98712e225dc4b68ac50fa20ebc1c183330812101a4d5c09102220af40ea821b0b5601f447483d303ae07744d544c183a228da10dc07d11d20f4c0eb8a2f062605240a5928f0122044415e81d503ba10c40cf81ad063e37bc2d8872903ba01f41e981d7063e024408882bd03aa00042d880d716224b3451984c1043528ce0ee807d07a6075c0e9809102220af40ea81db14661d7c1224a37839e250a0cfc2bd0122067c2714a3380c2019416e4a2f874e0c4a4f7c2d3059201aa4d5c1ad13430c7c3a3492d856a2cba492c6690542354a483cab7258226a246ac09102220af40ea871d0e2e2bdc2a58342915b0a6c14c8d9e9047179c46a46598122044415e928303a9180605a890712e50af60eb807d03ba19a4316863913421e141e2839b06e606c418f874883af1d6c15e81d68ab3)) (q (ReplayFast.packedGroup 6 0xd2c345820b173e2d94196897512ee0b7c4b9432d959602bc5e48a710b320cba105c96d076a279a0b2c04300fa19a418987310f2e034e08883c506da30ca021c07d0c6600040b280450416034c021873700fa0444334859d03aa129c63d87310a320cb2021c20b02ca010c02280310c260af403e863303b60d641d286bd04fe0acc16883af0b3a199a1d7c6890002034c00f81dd03b602d45ca896d13aa27944ec8949116e0c9c27a929c8417059402180450002082c39486bd10c61d3457b420b806201f4319811103b61d8c1d78131067a4b3c397859d03aa12c41058c4510ce2bdc06e80af0ac6241c1dac59b02250ebe03e8633022219a457887870f164c6c10581d510ae0cae2d0872e8417076c25484fb13de31120b7c25d1cf1059e467806a82cb05bc0b38613003e0cac0b2825700fa18cc0008669071e082c394872d120a1a2c06a8af71b5e230c916420b80fa18cc0b28257071e05bc0b38af10c2619a43c3878b04161ce4397882110ad082e39c890482cf059400081db01a6059c05a8343128e1d9c7fe82691fc1059e03e8633022216740ea820b0002034c0b282570c2619a41c789050e4e1ce43c38785100e059a105c07d0c660444334820b0b3a20840ea43ad8af6311a196c7390f09082e00080d302ca095c03e8633022202d41a18735128e16846b3803882cb05bc03e863303b60594140832d07e20b540e289ef04160e762ce8342841704440ea84fb125d0596105816f0c26007c15e807d0c66044400089f113ea252c4c889c3064e166427b838f073a0cac4e782c302ca02bc6c792c90b3a00e40ea85050e5624120b2c9cf13ea0eb405989fb0e561a2c501867502c90eb671e802f1c850e7600080d3072238f40138e10871f01f408886690f3e0d0c8fd86c10b3a359a196c16f0cd2076c140832d1ad217fc3d2878700fa1ce40a2420b82de184c00f84c1057a01f431981dd03b61d8c4ba8979128625a4105896f05021a6c196897306460e2c1c78d690bfe0fdc3d28977048226241d6896d0f9e232416191ac871f0acc16882c905aa25b45a88d4913090cb60ed828100fa18cc088839d235209f41f882c915ee0b540e2834326d224bc035854b1bf1082e4bc894309ee25a400f84c10066082c195896d173e0c94196432b822200040ee81db067e153c1208af70e56363a105c94312d200cc15f825712f213dc00f84c10002034c4b98597173e25b4105921b07de0fdc3ad81c52352261c02789770fa202043f3826a84170fe416591a9158a25dc16f8f1882df184c00f82bd000207740ed813104161d6c19e80d3065625d44a1896912e60c8c1c5838f04ae0afc0198597173e25b415c8241048a0b2c4c2866d12e21f4c1da816f0d1a02d43938a04871f0cac10581db12de1f8c140879f259d0cae000861304160cf4069807d003e0af419587e3259e1c9c05a81dd03b61e7c3ab8281048a2fbc4e7433d80fa1ca439c92ce865718cc08885a103aa13943ad801f09820cac5138a23132a253c1d7832700660cb666c838e86571d6c098801f06560cb44cd803312a90cb631981110b42075412b803909f614141c4832d0002034c27284c1121a166419e800900662314469899f134e0c2c39c81c913590cf61c48131128a25844ac80b10fa6268c3ca815712be17b430a8dab02e50cae1c4832d0002034c00f81dd03b60cf44868597001a00244a48945048202c4159832a8b2f076c4628e1505de384219ec389065a077451e899b12aa02c415f832b99f6268c76f830b02dd082e0988613003e0af400081dd03b61d8c105833d0b96153c12282d907ee0cfc3368d6901a61aec1958a7112f228f44cd8955144e00cc05889a30c423b7a195c2bd0c261d8c098820b067a172c00f854f067e07740ed82450cda0b641fb8d690d760cac4c389631352267451a82bf1a250cae15e8613003e1d8c098820b067a172c2a78321067e07740ed82450cda0b641fb8d690d76243400080d309821f442cb88d71356250c1958973057e1e044bb81571306185c4c587b50ac526ae0ee81db001225144a780b1134618846cf8edf04ba3f7a4d1c1db1dc63f8c12e8ff2921b25d44a88997144602c448648d791a623142cb87d1098221744a1896909ee0e3a469c1dd03b6367c737825d1c2d23160ed8e731d1e097470d485d861a4d3235dc00101a6007c0ee89f1140627d41c8896f138639047228621861a23122e5c01f0982076c4f389d513b225b44a4898f0fa20cd400484f7071e273c2e58280871f07741c782bf0066021470b86211c35172e34d83590d7627a44ed85f50726232401a885c867b082c309801f0cd2076c1038b9f0d16234c19e899d0cea266c4aa80350066235c2e589f4933b076c4b189a9006a00cc54085cb14050cf6309801f040e1a2c5cf88d304161bcc15e81db1d2e39e412e833d12a2265c4f880350b9628fa19ec613003e081c3458b9f03ba3a1c5b282bd00fa155c18681f50e861eec8d2833d1e9a06b475b8c751c69082e309801f057a01f40c9855703ba076c34293a5120a1a6c48b8b9f020a2d944698e871d2e39e4105825d140e268c5ec899d1212261c90b835a9347077474382bd147a27d40fa89a30f7626ac507499d8b322f644ce890f12a24acc1868114940f077474382bd149228040fa89a30f76286c4d5c3d30309) (q (ReplayFast.packedGroup 6 0x283c50e867513a108862cf85a3003e193432e88bf0b42161c0ed822d02ca08843458559096a3a442178d04845b007c0ee81db045a0b4412288c7195619b434283ef06b242bc38d88cf143e1a6c5088a09143a17d41bc422d803e076c34585591d2e39c4748820f1a0a240c16a93268443167c2d1801f0b42076c0b2868b0ab23a5c0c68db71ce106364ee89d10dbe240a0b2c59f0b4207740ed8245118e367434283f70539050e7ba82951ee504f6146822c8083010411083a506b2076c09e827f05a216d209ec79f0441010611083a503b601041688532808308842cb85cb028608841d28359073a010c03e80010cd2061422282bd0042007409e81650082112c0ad8de682cb172c0c2822106b2050c2228926827b01f408880010c621dec09e81d50a0601140c68165019a1492222c04300ce01f408883f30c5e00840ea81d709f6177c222834f115a25340058a0e888b106c03381dd03b617dc08287270b16271c4b08a7f14de2ad454b862523e61f342c884210889162e339858b14e917de0e285ed805a3a5a2efc11100fa19a43bd885a8b9708841ac8043022207742e584bd06aa358a25ec06909c212f22e5c2210b2f1e7c4b2414384420e941ac839d0062076c4a48143059214ce3cf827e8287279427c82c7008626bc3b189d100a202043fc89351b2614cc3be877b13ae278c30c814328bd14ce93c819d13d512a60ee8f8b1f8e0a547cc42bd83ba01a415681db03ae0af41a781c51c52083c7154221844204442b184a8844304442b181d5073a00c4021807d03ba19a43b1859712ca172c020853309f601a41aa86ed0bbe1d6c39c878712ce1b1ca0180210d1204c40eb82208bbf13ec33486ed03ba076c4d2845505a221ec12145cb873a158c2cb896500fa076c02283a304fe0ffc2e587390ba310dc39845cb8cd21e142ef87868b2f19a425886be8a6701f42cf853288ab11540b3452b89f614aa2cac56d03a91156010868700ce0af42b789d113ca1b3c4ee439d83b60a0422a86bd0ac60e722b7c1050389158e03e86690c4e2e1a1cec39d08aa076c14081110aa3125c0ea453380fa0444334850308962e1c0ea439d83b60a041ce807c88ab076c140807d0cd211541ac82d5112217fc1f6878b0f0e1544299850d10ae0d0a2a8c6dd030914ce3348787239a010c03e811100ce11fc31d86db0a572b7c0ea445583b624bc140433d86d226fc4ac805114250af61b488ad1425075e0ee81db0ed507161a78e3482cf1a2401081dd03b6059c0828db121d9059e3448067135e25244e889032235059632e811908aa161209ec04300021df43bd8160808704f4021807d0c660444334816703ae0af403e85a10ae2059209ec1d7067a476c021807d0c660444334850103aa0f14295921d1e06071498d85510ade0fb43c3818d08ea138c09e804a8a57178419ec1d7008601f43198111000214ac28081d50b3a16842d1853301aa0cf404e853595ee1cd2299c11100fa18cc02181d70a5614041e28669007a120219ec11100fa18cc02181d70a5614041e2809303aa168c23b85a10b3a0cf4000815f244a0dba12dc25b03a90f160ea85a3078914ae3348482878b026c04c82d708ed0ed60ee85f6867b075c03e86330cd2071498d83c50f190cbe1b6873486570be40e9425b8b3a0caa0ebc07d03ae16842ce825b0e5d0cb674780291c35096e02180610cd2096c189c77b0905096e03e81d70b42232a0ebc04300c201f431981110cd2059e0ea80d38a0e11fa067c685020a096c3484043857a01f431981110c26010c07a85a303aa034c189804f03ae16143a187bb07a6311c8e18167065a01ac27d80cf1b2216ea067c0cf026201f42d186690ec600842ae853307fe0fdc02287b51ad21b142e88039127214d42ca87930c162522196c3f502d60ffc010855c82cf13fc0b3431381a601f402180f5057a0596433874281a701f4319804301ea184c0ee81db0eb60d2401080d303860fc43f5407f80fe496c3fd8a6f152e29fc459882a81a701f402180f50e72034c3948865000223a431e40d3a59e01f43198669188e4e243c3404380fa19a402180d30626059419e872915e21e5a189c39f022203440c6872d0625059615e874300020594292877b0e5d0596309841d03ba007c0ed80d306da09142ac807d0c660444334832f03aa0cb4410811103aa05941da44a9904a0752196c41d00fa18cc08881d5076a07740ed8245057a19a44ec88b710420cb21dac1dd03b609145b28ea513b2240c6b58b98865f184c20e81dd003e076c069836d048a156417383430e5e1e3c1978ea71d3e2d947478e7304be27644ef83af881e1aaa1b6d42328650cbe2c3865d0086034c1cf82e70c26007c15e81db065e0c0c1a5836d0f761c5a1b6c10506590d2e0ed8e971cf23abc7628dbd005e387c0bc8e6a865b07740ed824512da27544f38903066a0cb2197c1dd003e076c12285870cba0ffc190922d02ca25b44ea89e712060cb642e8e8682cb041429540d3808601f406988e902ca1ce439a42df8d0a21ea0b2c07d0cd2010c069814b10dd034e0218165074e01f431980011596514406b827101a612643cf8965008d034e03e863302ca00040218acb01ae184c0e281c301ba034c00f82bd03ba076c3cf87270e861eec16f824502d64f2403542df80022b2c06b80af003e) (ReplayFast.packedGroup 6 0x102c3ed81e1012a024c42940c380fa04443348a3104ca0a240618043022200040ee81d50ffe04f437f860b0e2a3d0c14a87251f11182e00086ff027a0774456860b0e4a452a305c725282d111645681dd03b611122b1c25d04d23e6a1b9c43b08723442179c2890ffe0444334847f07e6140427f841b008e271c500896114fe014401b85df1371099601f804300fa0444000866904ca1bfc42d85d503aa0e3c179882114350bce08881d50ffe19a442d89ed05e6284c6fc85011422253402386a1006e1802179c6f3022207544d981dd0cd2076c25a847f0a06141c217894d067a16143bb80dd048a001400f811915ba21cc3fc8a0b1b2634ba132c0c3008604440ee866903b60ab416584ab05560fbc1e192010486086c3cf81d50fda023c9e480688187010c03e811103ba19a40ed87bb018618bc0ea820909fe1bac16591ab04860fcc3bb40c38f761b24021807d022219a43b186f10dd20b2c15c863d03aa1844313821b0ac6182c5f0861307860dcc0e99315009e12f4098823f01860bcc01e82648c7b19a437486f1022207740ed820917e246ac42a46218396073c4b5461982322c42309c1dd0c25082626682090979184e1e18b288c1701f4334862f0ac6184c30545e98b3a36321edc7cf0fa22ada1c3c77d13ad09964de8a8518020672061c0c3070e06a441a8837118224fc3db82651521030e4df89c50bd2099406188bc870f072c1ed83bf076e2a4455c8aaf149e139c1c3833b0b36262a1c4c9ed0712282230bc0210b1e023c388460b808601f400086270c15184e1e186f08ac7158c1cd821a8c171b6410d45f78c4a06aa2fac00d1b7d17c60ee80630559177e0ee88ad1da20a5476944ab83ba076c165824107de0aaa222d0d30526431a205c26904ba45521cec9b100a2252a14ec9ed129a00dc508428d804211dc2808c26844308847d8414383ba076c0a18f7e84f70e7ca24425b8b3e142c0ea421b80fa19a4313942882cb16843a14095941228ac02e89b480833ffc0168f54807f01f40888669073a010401f803b012a167c285825a828b26dc520805d141502561ce804100760b4c0ed8165012a086c13d828d08b2008c1fb833f028a09fa146c39d008200ec0b28095043609ec021807d0222000433485a303aa189c31885630f1a056c1d291ef0e8509ee03e811100021d6c2d0845903aa16042b1886b0dc9086e1ce804102ca025401f803b00fa0444334821b0d0a168412dc1d50c4e18c42b1878d0f3e195a10dc39d0082059404a807d02220d642b1825a82cb07740ed816504360914463836907de0fdc3ad88cf0e060a7210dc39d00820594369821b011601f4088827b0d121a2c1ac85a10ac6075213dc1650cd209ec0c289650f3e480213dc39d00820594369821b011600fc20d803b00fa04440008669051a263c4ec89db04f637c431881d50b3a16842d180d513be14cc4b680b3081e405213dc39d008200ec0b2828d131e0734369821b011600fc169807d0cd20d6491686dd0d3609ec3c288571ce90a3602086d304360a9c1ce808b05a601f4334828d06b248b436e86630f0a1d6c1bcc8570e5d0a361ce8041011600ec01f807d022200040ee866903b637c431881d50b3a168c06a8b95016a24bc28b421b83ba0a341564165873a01040b28444833722b40eb817793ba01744d74165873a010401d803f05a600c4021807d022200040ee81db0ec61ffc037862f03aa16742d085a301aa12ac0b2868b02ee2e5405a872f0436145a0bbc00101aa106c4c789df12da27644ed80b3081e4054723819b087e137c80841658002168c2ce80d50b42161c20d81dd03b609144638cab02ca0da433680b506b21c6c2f8869b0816066c0bb8a7106f229ca0cdc1dd0b2e3fb20bbc5f1116a0e2c0bb819b104e103c90b8d071501165e80c82951fe912ae01d800101aa00fc20d825703ba076c5a48a11141e285450e8971081e02cc7f28fed1c8e400c00689d1239e231c31083391415111601d82d3155a02721b4c1dd03b60914463875b0d09059e21781dd05aa059c0c6843b1f0a088614a8f92831b07747c382951f29059e53786cf14cd0106021807d008219742ce85a10b46167c00f818d04420cbc0b342d583ba38b414a8e2a82cf0a2403381dd03b6091486c81670a6622b4254422180860634144806700fa01042cf85a3003e16842ce81650d16156416a8369044214ca1b4ce97052638d216ac07d0082168c2cf801f02ca15642d0868b03ba3a1c299807d008216842ce822186b21cba0c6c07d0082167c2d1801f0b42167432e804303ba08841b4816505aa1a2c2ac818d1d0d0da600f81dd06d21a2c2ac85971d0d0da600f81dd03b612aa110c07d0082167c2d1801f0cba16842ce804303ba076c110844506d212ae1688245118e32ac34283ef06b21c6c4678a1f0d3625345078a1512e2282400484aa86d3165c1b481850b970f2461d45978d1608b4164871d0a670414481444580fa01042cf85a3003e1684021816505aa11140c6c18d045a041436f80690519111603e80410b46167c00f81650b4208840218369088a13640344445859201f402085a103ba0a3499486e70e850da63458559003e019c74242d580fa01042cf85a10b46007c0b2868b008612d4034828d13a20da411681c4851b0774334835524021f041ac86e8845b)))) (q (q (ReplayFast.packedGroup 6 0xad62fe8df884cb169461b42618eae1cbc1d0902484a71d1c3188742833b029c080418785020b446a241418a16006497240cfa4a207e203ec41b0ae61ddc3ab864f27a901e63a4874318ee361431985a103a9010e77280291ff500fe0aa935e806f01f401b859d0b421cd40c38043007e094c20386e7066e1d0a01fc043030e01f401b85a10b3a1cbc3c78735007e19341c7859f0cba22fc2d180010ec217a406786d30a9e156403c40cf803e11642f886df0d0901e6173836d0a9e4c4c299834a8087061c03e80370b42167439787a30e6a00fc326838f0b3e197445f85a30b0e0444000866903b6010c4f68a1d12e2283c19a8079142212cc23a8031019e0c0c0578ac1129a13dc15f929c819f283c4b8811103b60cfca11847713a208b4006826080f301f401b859f0086283c2d189710b3a28542d087350c9a197445f811103ba076c2078079080e0cfca118477199a274203cc07d006e16740218a150bde167c507840f0b4625c42d08a1d066a02bc3b08141000a00342a789d08087061c03e80370b42167439787a30086168c3108735007e19341c7859f0cba22fc2c381110002076c3b180cf067e0c0c2a780af0bd2001400f845905ae19b43428d0b03a61b2436d83ab05b20bcc13283c100f227dc4de8a81150a294c15a819d0fa20d3a03cc07914ea2ae417f8a9c80f31f3403c89bb13ea29c4528819d056a0d3e19a8383240d01e603c89c913820bfe19a8de280f31f34312819d1a1a24ec54c921700f10bce310896b12f225fc5bf898b11c225ea16cc03d096509961318117102e4acc49a891f0f661d4c55c4263864e0cd452540cf80fa00dc2b680ce84c3238c73c42598a6627644f389e5066a13d495e40cf80fa00dc2d0859f0d1600fc326838f0cba033c6b1922d17a601f401b85a103ba37141ea40cf80fa00dc2d0859f0d16010c2d186210b3a1cbc01f864d071e161c32e871716b214cc06789af139e27644f3896d13ca0eec15a83350ea613d449092bd194649e41c18386819f000401b865d0c9a1bfc03e85a10b3e1a2c01f838f0e2e14cc2d1811108ee22fc17f80cf13ea17d44b740cf856e01f401b85a10b3e14cc2d1864d022211dc345803f071e197445f81dd03b60964067869118c607d412f8d0484b301f401b85a116b2010c2d186210b3a1cbc2cf8587137629bc538897907761b3419a875314ea24843be8ca3070629420fac1dd03b61a4434a8c62830f01f401b85a10b3a1cbc3d1878f0e6a00fc326838f0b3e197445f85a300860444334842f03ea0964027818704c21a2c23b846f04c61bb40cd42638d1627b450e8971141e21f44e84261830e01f4021803f006e19341c785a10b3a1cd4397878f0f4607d42cf865d03ba19a40ed833f05ae090c0e9868527a61f04378418780fa00dc021803f0c9a0e3c2d0859d0e6a1cbc3c787a303ea096402781dd055a46ac1da81870f82059212cc07d008600fc01b864d071e16842ce87350e5e1e3c3d181f50b3e19742d1866904b21a14345942305b24f4c0e987c10de2220c0b2425985ce22fc2ab811104b211dc19f845884b310bc0ee81db048a098c037828926262d6429982591d8a44848e890ea84b307740ed8245085e09644e789f513f61a441d78c6284b3076c21781dd04ca438c73c90c521a243841308259087626ec53389790f12188c5c5426584be367c8e88e9684c707740ed824508de02542998f991f8a097c7bd41f58b3e10bc326865d117e168c2d081dd03b601a400f836d048a15640fa833d012a38dc716825f1c5107d60ee81db0b3e16841b6824505ce193432e88bf00024c4c8d5853306060d2c2f440378cd200dc0fa847e843729dc4de805312ad07d610d807d022219a40fa421b80fa04443348b0b006e193c57e82f2818704bc59d8093819a1cd201bc21b009e024c061803f00fa04440ee83f30c5e07541c7850109fe13ec0238021098a0ab44e889ed1422286c4a686a1006e1f9210dc093018601f4088821b07e618bc0ea84c5038b13fc34485010042077426382ad13a2286c50786730389086e049803f008601f4131826505e6189c318821b17c20d3c03783c30b990d3e0ee81db055a27b43638f7f1f92097c7ce42f38126030c021811103ba075449385030a0e00843448069057a0ab44e84265822219a4132881903a9099603e81110cd228c2131c07d022219a44938afd03eb14140f0d0c110b50516131856304be3b6204ac1dd03b6273c4fa81c5069e47ca049c669051202548f4807d022219a458580430512025403780930286030c01f864f071e249c28285030a0e1a2401082bd139e27744f285630d9e199c76d409581260a24061803f008601f4088800107e618bc0ea838f0ffe13fc27d868903c204f425485330dfe0bcc39c87150b1649e2049c289008601f40888669012602540ea814503c313fc6b141779a0a3a420a2c6690dda143419e40958c5e18c4378409380fa04443348a3101260a4c22288ad007e010c08881dd03aa0e3c892825f13620e7402e850113f1024e22288ad009e0a24061803f0086044404981d5071e025428084fb008e0e7420587da812b367c22288ad05120cf40bb850b0a1a083c34491508127367c22288ad051200fc021807d0c5e189c318821b17c205dc0fa820d028a3a6c04989b100ba27e2049c33d009e) (q (ReplayFast.packedGroup 6 0x19dc05d81110c4e178c28c80010d76283205dc03706f601d450686770222000405d81a50c52058c2f1844703a9069601b837b00ea0994531867701760694334847f14aa1b7c28188b51d0619f452e86e90d964e8485248b583b6127c24e8773850227cc3b490c91a2e43723b4c769226209a478c476984be097479846df80ea00dc1bd8a5514b219dc05d81a514a2108c9cd42658cee02ec0d2803706f601d452c8a0d0222000433481db0c564eec2f1847f14aa148c13285a714a21544333842318561b6614089f2817700dc1bd807514b2283433b8111000219a452f87410c564eec5f386dd0bc611fc2198a5514ba148c1328a510d0a108c337916880eb1b6403a86df0ee61d04334847f120619343278433116a22f4167871f017610cc01b837b0ed2232238fc67d08d2127438f4769806e1e9446b876911962a9246bcaa7084629d245ec6770cd211fc481862d0dd21dee2e683c90e911dce36c88b50ee6288236fc0750db219dc45a80370222000431485e30a461b7c5108769143e1c9c03a86d90e811b7e01b86770c52000408885e30a46058c329c53903a901d633b88b5006e044400086270bc6146403a877b0ca611d41f989050d77058c43145f18d0a1a2c36f84ab0be2007a329c8b50cee044401b86270bc6000428c80750ef61b6445e866908fe112c21787a5120e1bc45098a21141e1da421c8a1f11ae20b44f689210b4207542a886670a0a21e432986ba92431a1435b93d8920f00dc33b866908fe112c45e88b50222189c2f180010a3201d43bd86d910c600dc21787a50cd211fc0ee81db0cba126424b85050a0e23b41ef828110f21ba421c843b04d228044a582ad100a013c68846d9917a19dc45a803702220004334862b0bc61b6428c80750ef6241c23f844b085e1e9443185690e7223b44d2843911ad241e08880370c56178c28c847527760fcc482ca11142a103c50746d98cee044401b862b0bc622d400086690a4639fc3d2890308fe4eec47186d90836283c482877b08720d9c850890707c624360ea84ff0eed241e50b800109da040481446d98cd213f436c4905a11600dc33486770c56240c23f93bb11c604fc4d94903806e19dc08885e30002148c73f87a5117a076c23a826502d2154433388ed10f20f7c140826916b923b601b81db0aa2199c43c83df0502507a474ca13142e108c50748e387a64c6c45bc4d925fd22663ac93948cef238445a803706f622dc33b8a5b06ce226233bc5b90ced2386000866910dd235e45a912f06ce4282465c03706f6298453984230f49232652a8a910ed22a3a462c67d0e81230e088841d083e167c61a48bd806e076c17290c8916f346484f48b5806e44d401790a6916700041f1856b043e0402437c52510de149a454c0ab014a02a4357940b259a195432685bb0b5238246088c9290fb10fc8e4938e90f321e443e8ba5212921f61b18361217521e6898917d06ce428a439cc43088237648b9486b836207522a3c547238d218e5918de090bb0f1c3e44613898e184a42cc41b083e197c11485a508e121463648c2105362f02413c50d00d5208e34b847f090213142e1415d82ba041a410c27f183e0a0228ec51d0839201e3018c188f831cd43e0872e8fd707542d084468fc7017c8f647958dea1e523ecc5370b851f2e41687ab074207c23d2c7a5225637fc84747a58f961e941b3916e8f9742741b190b08f830e843d547bb8c72340a3dbc5410a3d1ed6030801e8f67140c23447a586ca0d848a2479f87e6506229ec53d0a491e5e0ed81dd048912b629e84ac8f2b4e3c2cad1b90ecd15f62be859488bf117c0ea44a1a36621446a144198936353a0f0c6930942125c0f04133826610623c9c86700f11dae5848e3f0ed60864886478b9e8e1c8c7964787a33e1c8c8b94781997210422e1c5cf0b85154625085508efb380c3bdc77b06ce0d8c84d477ba3fa42323b5c20d1c7d1d9e10986788ac73a3c71782931d0105160a28ed30ac63dd22bfc42f086615fc61a4763844608943ec876185fa074a388c08718611c2e011809e8def129c02346e58596469a2fed321124613642fe8c5b00de06ec2f146d9977a16940ea46d3805e3bea362c0ab0dfd03ae2af80ea8d7f00dc8f346bb84d2504a355c63301ea070a350c5a321811a5628390c08d1b27440014645885e361200ac01501fd188631181a88b130ce42c444298b3e161202dc3f10c410166252932080af015c566805b1029015e02b88a900b210a202bc7e100ae07f2309c4d703a9159e29c85690a3d1006309842f180610040ea922b08f911362268567086118f630581268c430b5c9884613889a4e42305c345268d17de33d86790fa21d4437b92448533061c01040db81ae036c05188ec84430a641108f84853344ec1498299221d170e2e181d480f71d5c4248747079a01ea2fac637043d1716385868688e7169442c43e9879649821efc5c508e63c641b28f2681df146407741cd839a0fa41ef92ba8b17142433e826c8b130b2c0ff8240859b0b241668c6c8ae71d5c2da868b0a1211aa228d36508a212ec6fa842e897712ec67844a98c9e3322203c589104507260e881c8875f152c9d9439d89fe21e21c7cb7117310a463e58290814302843224387877e17da1a7c3cb1afd0d2e1e58c6485ff0b3c58d42d9814e2b5a15fc39b1b51) (ReplayFast.packedGroup 6 0x13b20b1c033006e04440ee82ad2776058c26a855183aa168c289c5af0e8109ee0168035006601d401b837b022207747b88f6706c6283414a8f6f09aa131413d81d511c2296c2d185a91eda29642898a5689db1c8c84c446986c60a4c7b8435780ea00dc0ee88131b3d00d6017803500ea00dc1ab83650b650d5e0198035016209ec6cf803706f604440ee8a5b06ae075426a82ad141a11a42dc88f322b111a60ee885122950d5e01a803706f6168c2d48a5914ae144c9c9427b8c521962058c037022219a432785e326d500d60198075006e0dec088800103ba076c1f1805d03aa13f427d841b02c613141348a5114a6283401a8221081e295c05884451ee902c61778723016100d601984c502c613ec280803706f604444a98a53144a283413d8999155a00d42ef8f2484d301d401b83650da902c601b85452001017600092f480a707740ed8d1b23560c0a019c053016201d401b866903b611fc241803300ba196424c849705020f7c43c89f904d211ec3d3405d806619a4241805300ea00dc0ee85cf0c5618b43138a91137e10cc54487a50e9215ac3788a1307f62144456855f06ae13b47cf40338cd2120c23f8053016200dc01986a10cb210cc326862b0f4a1d242b586f107f61b1c02e88c508d22bfc918405d91ae1b4447440338cd2120c23f8053016200dc08881dd03b6193c32e84990a0a141c24b85030bc60a041ef842f0f4a01741568d1b23563bac374818f07a2031430b855d0af621c45a980330fd1017602e81db0502014c33486ed13da0fec25c814480bb076c14080530cd20a2437683fb09721b3c0a28a0080a702c401b837b0cd2076c52a847f0906014c506865300ba196424c84970aa21b6202ec03706f62954334848300a6283403a80010b9e18ac31686f10eea51c402e87148cb300dc08880010bc60f8c0ea455184ae10cc334847f03b6126428384970a061544438465383b61a842d181e10932141c140895313e6154602a814480a719a4241847f006e0dec52a80b103ba076c1568d1b1de227cc02986e90ca614143504053800200dc1bd8eeb28e204440ed862b07a2178c1da83e312a6199c2a880530289194e2b587488bd31cfc07f43fb80ea00dc1fd836106c642f22b5c1dd0cd20ab468d91ab11061ba20c5c1dd031514ee03a80370a760d841b290528a7701d401b902706c640ba276c3651ed10fee03a8037212e0d948ac41c189da285a0c5c3d5265102c601b81110cd2120c05885e318a218ac3a4818b006e19a40588c510002120c08885e30c5a0404219862b0c9a193c23f807503ba0f543a093290e3e1bc43638715067a026c24f807b1d05062e01b86690162314424181110bc618ac0c581c107f61ba43a48037067201ec22c444b806e0774893872122390fee334847f0382007c2418111006e02c42f1864f03160b5c04d84a518a218ac780867f0e8109965ab830d05d22daa0e0c18b006e19a405884830222178c316862b0c9e11fc03a81dd03b61e5c6e786f125ca0cf438a86c70cfe0db44908730831700dc33480b118a2000424181110bc618b4080862b0c9e07740c5937b07aa1d220c5c023006e19a40588c51090604442f1862d0c5615640c5868b0d121d6c0ee8efd067a346c44187488317156401180370cd202c462884830222178c21981db03162bfc0e08d05005a3bf20e0c86900e9062e33484830c5a18ac32781dd18ce1c5c15681698d8e0cf471c40b18cd2120c23f803706f604440ee81db0b9e05a40ea841907f6154433385050a0e10bc00f8265031602c428c81c10d12156429d844b0efa1dac4eb453b806e0dec52888ed16c5112e0ed8d05005e332a223c1dd03b62e547268e4919ca391a0e0c01f006e07740ed87971b9e1a145f9875b24360fc457b8ca70f9202d419e86c71ea902c6088818b03aa141c00f81db050210bc28280010a4620bc4ae81c10e4e1cac05887570f2d02c600f81110316076c14086890ab2272c0588659004a3892132c669090611fc2e781690222199c00085451b1d07060ed82810a0e10bc438801f0a0a07744d2824511b6156429980330fd23ada0b4c1690ad214ea0b4c6690906173c45981c1164e197423f80370002076c29c85230b421cd43978af707424c6418192410d6e0cfc8d5809b0dda115205dcb2b148101d601b8111000219a433b8075051202ec0b4813d04ca11fc37686f10a0a18ac0ea8b2d0bc5099603a8169027a02ec33b80370222000431484750bc62cb44114169817619dc088803700ea0a2460d85e304ca05a430942658176000433b8111006e01d41448c1b0bc6148c334847f00d6141c32940bb80ea0a2433b8037022200040ee866903b6189c2f18519017611d4223806f00d60eb428386950de21a842b581c307da0fbc69e85e906060992223c677017611d403a8111006e189c2f1851905120004334813d0dda141443140bb8cee044401b86270bc6146400080750176218a132c0b51fe63fac14a900c834b1a140ee81db003e091429985591d4902ee334847f09a2131409e40758cee00dc1bd866903b601d405d8627034a11fc13285a103c2199c3b9426580ea00dc1bd8677017619a40d2847f0896294431381db14be09940f090c10cce14144d2828114ba27cc337876921b5099633b80bb022200dc31385690bc5069601b837b00ea))) (q (ReplayFast.packedGroup 6 0x5f452a86e90f720ae44eb84c1064e25041618ca2841300dc1bd8a63016228340d387430e92168401a8033022219a425e820900c607542ba8c50834f00d43648033009e00dc1bd800103ba069c1eb826914be0adc39f888f14c651c40588625141a4794153827a84d300dc1bd873b04d2298a15bc1a7006a00dc1bd874b0e820adc9dd86db141a0aec52e42b7806a1d2c3a087c5034e00cc01b837b03ba0adc084831f00de0ce436e89d7058a297215bc03706f6295401a874b0e821f0c52c858d034e1b24019804f0222000406e831705da294415b81cb02021fb42d681d4856f0acc0ee866903b6283437682b713ae1a0412141cb806a00cc01b837b0dba017c52e82c712a5069e01a86c9006e0dec00081db070e298c39f873b14b2297c0d3834b188e05f418b81cb0dce1b7452a8a5d09d64afc33686710dca275a0e5cc4701ba163401a87c30d9200cc027803706f6044415881d5039629541768a51164e17f2176c61b08460f644688564839700d426c8032834f00dc1bd838714c61cec52f873f14b2163401980350f8a1f0c0888001039610b408082ed0562069a176c0350d9200cc01b837b0dce1b7452a806914ba263427589d715ca19c495c41cb800200dc1bd9471070e298c39d8a5f0fa21cfc52c80350d9200cc027807506420cec19b833902fa038451289d703960eec50686e70dba295452e84eb10ed072e30f81cb035620cc6c9881b110a0bb44004387806a1b24019804f006e0dec00081dd0f5a02c450682a704d2297c3a0888f28e218941df91e504f724ec49f9217106e0e1c06e831f067616dc0be4269806a00cc01b837b0162283415386c9009e00043ad873d085a296406e861d04d206eca3883bf278d09a63d6803500660444000866904d2149c29185a70c2611fc2e185050dd109a60198035006e04442f1892281631eb401a80330cd20a2426c86f0806b02c401a803304d209ec3a486390f8e1734037427b806602cc0dd810884d300dc1bd80b114aa00d4019804f000207740ed81b914c61d243a080b307960424079817d04d21f8c24988cf12a6275c00e8a5d000e1b2c7458e7d041e3442134c03706f600cc05881b914c600d452c8a550c36013c0888a0d00d61dd41de91e5127a23041ec8a510a1616ac0ea41b9806e1f245f391ba826f19dc0ea411d8b520474523410983ba311c1e587410eb60c7a059c06f07921732058c035000202c429180370066044430985a7272902c60198035006e02cc33481110bc602c4241889903a902ce33484d7090618b4315877b183500d60888669006a19345184035806e0dec01a8a0d006604445f38a63016607540848a55026e1434285808f14ba12ac36589d70d12075a09bc03706f6042452a8035141a2f9c5318033009e04440008c8f00d2254c0dc816b01ea233c23b89d702fa297400386cb1a2219b40eb4109822202cc3098032816700dc1bd8035141a2f9c0b2803706f600d450683c9021100d601a80330512223c037805702120fbc1f6803706f600042d1817d0b42297c19a859d14ae51c40e5862f0e7e298c1de87cd00ce044433481db0ad2178c2408a5b1a7a2b9c2f380d5133227cc181813701662d1c49641098b4207742b8831f066e024201ac289006600dc1bd8111006a25dc2d180570c6609a40ea4057822201bc3ff862f03a900d614480330222042401a8c0b0ae201740ea4035806e0dec51d8111000200d406f94710c66015c6ef8269851200cc02ec66909a2131c283806a80af311c0198669174201e201ac075006e077401a8723208d00d603a8037006a0a543919052806b01d401b872320ed00ce01b837b0002077401a85b900ba487402b817d28e209a451d80df00660ab450683a9115a13b48434033806e0dec02b805d04d200cc088862f098a07542d0827b141a4eec3a1427b806e0dec02b805d022200cc31784c503aa16841f98035000205f41348a5114be1b243a186db14ba0aec27a4269806a00dc1bd800100ae05f4019811100ba0fcc52885990b724874a38873f03161cf45318a0d14be0ef4312833504d21b248f292c3127509a602b803706f616e40c58a0d03ba00cc088805d07e6294431786690a56120420d8a530bc61464110821f881e295a02bc05d0aae16e401984b500ea00dc088853b00ae0d8413d8357061a312c10f40578b7214ec02e8557006601d401b81111b3e0c34134805707f60f9410fc7a5098615f202bc2690b7214ec03a8d9f061a01742ab803708ae015c3d2405d8b7200d401981dd043e18dc26a82ad00ba14ec32981c104f609a61348f6880bb0774019821f09aa0ab402e86370b7200d401b837b01c228341d488ad089613b61499050843f00d401b837b0002087c27680e10d2a00dc2dc8075005e23fa34ac5b91eba00ac81344ed800200dc01a821f0b7201d429d82e90316070413d84ed04d209ee03a803706c209ea33fc7250cdf01d401b8abd06c20d948a640e1800203840be44f589ea19bc95f46778eb21d1a174cb5705d2260232ccc170dad194e0ee82ad0b7200d429d83fb115a07022dcc035006600042dc86530af602c2329c0330c5e04442fac57103a9177e0c587488b7317d408040e194b20384a3845b3866e1cd22b5c55908d314cc785427b88d20d5a0b1c5331d7a1c847644035806a01d401b816304f6) (q (ReplayFast.packedGroup 6 0x10c00b8100831301dc14481cb006a00dc06e842d03ee136c3e1875b109a1e940dc87408213072c01a803300ea06ec319853b02120c344ea416b802a01dc01a83fb0b9a233c31c81aa826b277400a8077039600d4019804f00ea0fc415383c9037a0f441fd89d5135e06ac18683071a5e4c24419866d0cfa485c3a789e6802b0054334818f08fd00560e5816b016205d4107801500ee00cc09a82a7006a00dc21789d90f4a10e421f8b8f0efa0624021418f806a01d4088850304f607520c4c617117d05d601a8075006e076c23d82af0ec902c601a8075006e02c41b083632171010e01a8075006e2e44a078e62802b05ac03b8033026a0a9c15081cb006a01d400081dd03b6090c19c8345002a06240818174802b044410481d503ba01dc0198135054205ac0ed8243068a0cfc19c83f70f2e072c01a8075006e00042ab859f117e1674217887b259a1df406b87a51e0600540c7853b016a0c3402193e91fa108260ee8077006604d4150816b03b6090c1a283390f2e081c1538289039600d401b80011256023c3d28069003e07e40c48435109a06e62ab8d0082d701dc09a8289039600d401b811102d6081c0dc81d509921e940fc884d114e1d5c38482910d0a0ce421a8e0d0e8d06e60b58077026a06e49e586dd0572070e3a087430ae223aa0dcc1db0b56119c2cf85890e8d05ae09a8077022205ac3ad8687071a1a2c36e81d50b3e1d020b5c077006604d415382a1006a00dc088866903b6074c0b5805f037207543848bf90a06307c1ef8d1f050221e41c08029043906e603b93cf0b56167c34386dd0e8105ae03b8033026a0a9c088800103ba01a40dc81d502d60c7c2b8875d020216b434541b98a162fe20b5c75d02d505d6132853a82d701dc08886870d161b740ba413580ee00cc08881b902d60b3c46783f507da0fbc1e480690a1a514c0ea875d026a1a2c0bac25b0e9104d603b81cb006a00cc03a8111000212ac4c6800501fe021c29d818f061a0ba44cb8975149626dc2ce8385026a164c521416b80ee00d40198111000207740ed816b0166173403483ef07e205d42558243131a03fc04780190a76075434285a105d105d60ba8033037200d41fd821d035505d603b816b0b9a0fc41f78033037200d41fd81cb00ea00dc0ee81db06c20d8c1728175048642e410781aa82eb00dc01a807702d600cc03481750956021c01483de82eb00cc08886870d121d74104416b806606e401a83fb00ee072c03a80370cd20f3c0b58185038620140d5821d06c20d8c172817511e2083c10683df0d8642e473693f1096108760e5803500ea00dc088821d041e083405886870d1216ac0ea84651722398a0d5c9e513d61b2c4ee40b1806a01d401b909306ca454a03bc035006619a403b81ab00de1bb405883fb03721b1a0d5c075006a06ac33f421d806a01d401b81db057506ae01984c70002218c0198111033f14e4309417d8cd22e8203bc035006600dc088866901ca01dc0be81d5033e14ec10e806f035609a4378874706960adc2d885390bf90aee23d9078856f00cc01a817d022203940ea807504f72c9c33f4269843a06ac019817d00ee06e43a0421d8066136403b81ab006e4e520d5c0350066067c29d811101ca05f42fa419f806605f401a80370cd2067c25a81ab17421e920cfc1cb00ea0c3406e8035006601bc0cf8c4703860fec1e581be8357072c03a830d01ba00cc00081ab0aae08740378109157d08760198077006e13649ca41ab839601d41868111006603940be81d500ee20540c9806f035615a40d341cb806a01d46cf836106ad06ae01a867f00e9069e01b87410db64e520bec077006600dc32680b100de015c2709394816300cc60d866902f901de019866900ee02c460d817d8c6e120a058c0350066039403a8111000202c2072c4ff104d01de03b8033022201bc03382db28a61d743094077857200d4019807502220004158807700de1384058c7eb0cfd01de01982b1006a01d401b8111000219a497581d50b4e16842d785ab0a46008c33780770de201842ac8b910e4239b203bc5a100021c4a01ac033006e0dec0888001006a069c05887c300ee0ac40ea80e514ba1b6c0378c470ae21c4c3a340e5806a00cc03b86690de613643764077806a02c43e1803706f6069c3648033009e044400086690dce1b741508a5d02fa1d1c3ad80e50e26017c0ea895304d2275c03b86730f7a294203bc075006e0dec0d38a3b006a00cc15080b10f8a1f0c0be87470eb6074c1bf81ab0dba29743e980e50396017c4a981d1009e1b2413489d7064a222c1858d9f0222000438981d50cd2076c99d8d11121e244400580c9043a294403b85030062097468f86d884d307740ed8243243619b417841ab806e0dec0198035016205f43738a5514b2186c36e8a5d09d61b24027865081cb00dc1bd803501621b9c52a817d14b2186c3e181a70e8e28ec3648033009e04440009471076e03940d5883511820f6452885ab04131fb40ea417d806e0dec01a80b10dce295436e8a5d09d61f0c0d38a3b0d9200cc027811100021ce452f832902fa51c4034862304b629441ad8915117612fa0bec037016200d43738669075a3142058c03706f6069c51d80350d9200cc000866914c61d243a187cd01620ee43ad8a0d05420a9c0e9837f0412017c355806512a6) (ReplayFast.packedGroup 6 0x15f401a800d13b226bc06f8bed16a9003600682eb01be26ea01ac68b03ba25e44c38b5112da19d4886843b222900ce5af8974802b1d6c1f78037116e1d0a004c0370066283c00a8035003225c405880750f2e00241f7875b0d0a1ae43a14075941e18bc088800103ba1a3403a800d0b42075427f8a1b0d1219cc7434009806e07740ed922107e20fe416b8375129a28340048b751d0102c60ee81db07aa1cf4a128075941e00040ee868d0d1608b40068e8680c701941e0842c806b00cc507804f002204c40ee8005006a1ed40118971136616640218a0b01760f0419c831e80870edc06f87d716f500d60028033009e18bc00881310222168c01a81d5141a02ec27f84fb0a02282c50d8a11129a00843e982c715ba07442dd87fb0fce02bc8f1826b02e228240658992802b00543178557096a044448c8207051a155c25a80151232081c6258033141e18bc088801912e2010c280806103aa26cc2d080df0d160baa021c00d0b32073c192804f002200dc033894d036613dc16180830ffa032440d8115061a0c3c7558e8f19ce0fac1bf835306ea2832019c0150c5e155c25a803702224eec0318033189624641828207004200645cf87430b42075427f868916ca0c34175403380c600dc0ee80330032010c2ac8d6f1d01010e0ee81db0f2e0b2c2f8875b04810066a2d862f006e04442d183490aba07541f784cd272d005600a803703ba05f487f872322310056088804300320054027862f002204c401b81db00662834507803512e21ed4011801f259a166402b89b305ae17fc2d089ed143a30ac19a806508b219b46ce885d01622882032c0370fe500d6027862f002204c401b81110b46075402b84ff09f614040d981570292286c010894d06ea28644c9877f068a10141bf8a28806718bc08881dd03b6018c00f80210b460d14165890d0485006600a8037006a00cc26684ff09f6132c280841b00ca4eec2558743069201d42ac801880cb00dc5068a0f141625344218019069200244b84033822218bc0ea859d0b4616846fa8035002a00dc2be8743277628345078a0b108600cc36d868516a900d601b8111098e15f403283c106ea0fdc2164015869a005401a84c700cb02ec0ee83d50e7a01dc39f862f022207542c3859d020204240e183c90be2156417f8064821300445078a1d12e2019c4a68335036613dc004842d25260ce41164101809e0044098800100c6018404f8a0f144226cc50a8159006200f49a78a11120a20c427785ef15a102ee0ee83d50e7a01dc39f804f002204c400081db0f6a008c00f816111d60ce4121850110ae28744b88a21136619b45c1833501634d3c5ef875280ef18bc08881dd03b6168ca2d833b03aa023c27f91f5004100d608880350b46184a01ac111006a184a03ac01f03ba076c5058a3d12ea2544255800913aa1a248f98eb6806b005401a81dd03b616842ce8033141628f44ba80630be2007c4a89239048a0024032c5331d6d00ce019806300c225c406f89b2806b00dc82b904b06c641b2019c01f00321564197879680333a841868e5c802b04440214011806e044403a8033006a072c03b8289002212d400a853b061a00642ab8c4b0f4a010e265857c803300640e58075006a005429d830d006601dc00884b5051200dc088800108621e94625855f0cde067c2914019839601d401a80150a760c3403b8033002212d41448037022210d41f98c730f4a137426f8658802b01dc019801100ca12d414481cb006a00dc0888001002a10d41f9810702020c142d68c730ee21e9200ac03300ee004403184b502ea0a240e58035006e2cc43d280150aae2464103820d0042010a00ac015006601dc008806300ca00dc9dd8289009e0444000810702021d042d781d5097a124c0e24015806a00dc019801116621e9403b806300ca12d414481cb0002138431781070792124c17f80210d12010c43e80b08023005405d85810066005405d81bb00d200640598035006e004421787a502ea072c000810106761f0c4c68b8f041e212405840bb80ee00641e48035006e004421787a502ea072c21688eb0eb60cec011868b008602c4106824c8033072c01a8037002210bc3d2801500ea19a400c853b061a02ec3138482803300540198001037616040834011802a05d40e58035006601d401b84350022083c10680b10086118c3be8019060a0c3429d81bb1816005c0344019839601dc144803500ea07f4426889b082614a4592867e8023005403b803303b6042400888eb0b1206ec62f4011821201dc1658135086a00540ba8289039600d4019804f00ea302c29d830d03ee25d442288e502d60c843ad833f1496288c2cd82ef0022010c08b823f0032207405889510fce2b7433c401182d6072c03a8035021201dc1658135002a302c29d830d051207dc42687f5086a00cc0028b1d002201c4603416b82ea00d40848077059604d400a8c0b0a76072c03a830d051207dc4228975086a00dc0ee81db2436090c002828508c61a0c3d2877d14961e249a5858d11f504d61a2860c821300540e580350066013c03a800113ba04d40b586c9021226bc1d88189060a0c34697853b106e041c49f86310f7227aa0c4c033002a04240348071026a05ac49384350c9a05d403b8289039600d401b8111000227540c4853b0afe1e943c481fb0aae))))) (q (q (q (ReplayFast.packedGroup 6 0x1404342804901fe038412180f787e20fe41ba40e18d0a14cc010812f01c2024e065809281c300dc02280e1072e03962ff83f106e9038602281dd0cd2076c01c86c31c3e3c4c7828f49041a0e02024c685006e03dc1e0801f06ea1e5c1cc8397009214cc2ac80391c3d037e00480370002041c1e08375006a233203bc11107e613f403b81d90e8101de008800902220fcc2d682d900ee03742c385a5033a00046378339028206bc01b87410d7202ec0ee81db01be119c29a824281bf169429a921a81772d642608011000202bc06a814b01be044c4c08985130625fc05d894281bf2d645518a9915622aac4b180bb89f2101a03bc009002204441f985ad033a06bc0008c6f0b4a161c06e803703b60c4419b8741272a1ae4364946b03a60c0c15980af01aa4a640a5820b0f221a6c11e83330ea2044c48e8985121619c437d4035806e0e541ba4009822200d400483f300c6003460b8741079a10b427e81d50b4a16ca02bc1db0612367a01ac11100120fcc3a487470c6a305a004c03500121d2402b8077068a00d400481dd03b60f543a0824305721dda058c48d081e4d8a03bc03500ae0024088851300ee018c19d800d016101de06f803580ae002400880010c6a00d403b83ed07de0f4c1e38159167616fc00480570c6a00d403b83ef022202c60ea87b10ab901de01b87c900ee1d1c04ec33b085901de08885af0692185c0ea403580ae002408881dd068a00d40ec85af13420f343a3403580ee015c1a280372776004400081dd03b6197427f855d025602741f883d3048613c40ac8685019a00d204ec057068a19740958077006e4eec31a8009002200040ee831f0e8e1f2415881c7006a03340ac407780ae0d144c68037277618d40048011022219a403183c710ba10143a386b906ea16bc4328399073607547bb86c109f60ac401c80430c01015e00481dd03b6015c04e80b10a020b5c12180bb01c20f1c03b40e18176018c06fc0090e9102ee0ee809d00ae076c05882d7048614040048111001a07545d681110162140400681d503ba027402b81db05ae090c0048077079a19da03bc1dd063e01dc3a340b1813a015c004803703ba007c3cb921b0a9e0fc41fc83d506ea00343a48077098a1f2204ec0090eb624c402b40918eb613fc28082de80af002402b80370222184c26c889880ef04443a4875d03b1015e004803700ae4eec2ef40578046015c2ac8009006e01dc27f8091013a1a2c05882e91cb21c8c73040b1822218dc670409d8122008c02b80090176156401181dd234a395c72a82c11c4d024603b84ff001210c40888063001a075427186db250501de01180570ab20024218803703ba19a40ed868900ea3c2c3ad809d012213ec20d80b10176018c39d842d0dd60f2c0e080e10ac608845ba80771a0902ee3a4886705d102c62ac8023234a39746728e5a813b18d400680630e910246011805700ea002421881110cd2075427186eb0e7619da02bc009006e04440ee8501013a0fc41fc83d506ea04dc006c011000218a431b81608013004408880010c5e0024006805703aa16842d1859d004602441e2809d18d614d2048c1dd00120034088862f00ae07542d180230b421a2c01b855900ea48e4785822d0ac62bac0ee8563006e35bc03bc1dd0ac600dc14987231c7501d62ac80230d1611a202bc65d00ad00560778736801b00243178011006e044400081dd0cd2076c00685a3068a075427f84fb002a00d4342824307e20fe416881c706ea1b0c0ac879102a61cca01ac3450aba001427d84ff025600440ed803502a605ec0bc8183006e19a4361947880af044431781d5002219a4261885b0bba1612021c6690d861a8ca0d403589f613fc27280af068a263400085e501b21ca48fc863b139a00e43518600802b044431785a303aa004400080c7193a14642618584801b18bc088800d03aa13fc280801f0eee1e5a006c59d0b42197400680090c5e07740ed856d0e86138c36d8685048a489422c400d801218bc0088037022200040ee81db25da0f5439e8063067205840ac82430d0a13fc2be885709c61c0c3c8872e8013004400081dd03b60024144800d07aa1cfc39e806300ee005419c8241085a001404687b5259a0fb402b816102b2161c2ce8475268202bc17988fb157227245388a9921ae2a0200ac1dd001a1cf41ea807700120a243178011022200040ed801503aa16740488337085a0fb40d9830300ce31ac38540158d16008c27f85010a66156400c400d8c5e0444006828d001a001400a80090512013c3178011006e044400081dd03b600d407282b9271a21540ea87430cda161c2d1859d0db61ae43da92cd10861c6c1f6816102b21a6c23a9341015e010c4bc8975130e25fc1948753123e25ec45c848c8087004409888fb1392010c5254061958a23ec1a88a02806b003400a862f022200d40ea85a10b461a1422c4035801a001400a80090512004401b811103ba19a40ed84e50cba133427d84cb0a0236143ff801f036604ac97f80af1786090c3aa83f905a2052c64f86c300721eac4e686a31e463c5414a8f4a801b044400685a10c2500ce51e89d50ce6292200cc0371ac9003600a8009051200dc3a1854f0d16003400c85331ac9006601b80e50db61c741f886b8801b00542a7868b003200241448ac702221564019850100c2) (q (ReplayFast.packedGroup 6 0x12403f8729245204d4004803702220d64416841b0e4e02d404881d50a02007c1b486890ab2366422340918eb2012203fc051026a003400a80490eb600240088111000207740ed807f012218ec0ea85a10b4e10c416c819d0206107406a84e3035e1cec9b9866306aa1d7405a937108b21e5c2ac84468123014409a800d002a01240048011022200040ee866903b60a044b2808503aa168421882d90206138c1aa873b0eba4b14375408580a213ec54a407f810a18ec03f408580a204d459f804880ff0144006801500920024008800109fe13ec28080470072010c7918115033a1cf407f405180fe003400a811100a218bc02485a103aa140400f84fb09fe1d6c00881dd0cd2076c1fc817f07460e9c12086c300861a24042407f8222014431780490b42075427d84ff002200dc0ed807f02f2024406881130f220a04021935301090246008807f02f2003400a811100a218bc02485a103aa13ec27f800101ae1ca4448863b00861ddc042c00d002a140400f81dd03b61e5c2ac839d1d1239ec1078ec480ff003400a811100a218bc02485a103aa140427d8ac70eb6002400880370002076c5888303008e1cf42bd80ff0aaa06bc39b86630f55014600680150092002400881110cd206740d8814b26d622ba006c04902220fcc0068c16802b01242d78009002200dc08880010cd2040431780f503aa13fc27d8501002a01140ac80510c761b0c1cd80e480a3002408080f50022000400a815b02b2044402485af0c5e075427d85010cae0afc01c81110c5e075427d8501008a13fc09b4015822201242d781010c5e075427d800901ea0044000810902c201440bd83a7073e0052028c111009216bc080862f03aa140427d875b0022076c028807f02f2011c14c812e80ff00dc028879100921d6c59d811105162c42028c049022216bc080862f03aa13ec27f800901ea2b1c0ee866903b61b0c08980511622347c13e81190ffe0fc416886890e72366437580ef044201fc0428d0501220a4c14a80de810b19a437584430876465c0fa927880ff19a4375868913b216f40eb40518cd2044402485af020218bc0ea84ff09f61b0c089869b0022002407a850109ca1d6c0ee81db006205e4139812f000a0084121866d00a225544ad89570b2202c2028c03703a201449dd807f058e1c04143808480ff2a5c55a8a6f138e29fc3e686251b75014603f8153138e014450d4109822201242d78101002219a40a8885a820301242d7811102020754006c00d02120e6409a41018012040408c8049006e04440ee81db09f61404010811b02ae1e440c3804728c62c441fc93530921055e08d81010a02008427d841b0c9e002408c80490b5e000431d8113197a1ca429193cd1629054e4278701121e032445c808512aa256c415895682370404280802109f613fc33481db008a046c31d86c3074a060a08dc0090202046408d84fb0a02011401084ff009200dc08881dd03b60a0401c81370f560fe43938261092104de0ed8281006e010c59b8266823713ec280804509fe01243ad8009002200040ed872906064dcc31d83950072010c0ac81151e45040621880490b5e00dc08881db198a046c0808729019604d40ea84ff09f6140431d8517050200e40218b38826b002400880010269046e0248cc50b5e002400881110002033408d81d5026b06c4314815a823714a402484b503b6193c27f84fb0a0235cc0228113050200e408d87270085046e7108f3719523cea08ac1ad005a3b62089c0490e4e18ea080c049198a16bc0048011006e0444000866903b64a9406c817b0e6e1eac08481d509fe13ec28081011a3e0dc2084c009002200dc00081b11d5a0032080c11100923314008800101b205ec01b87370f564a94057875b0012037433481db09ca13fc27d85010d86347c463827d0d120fc40808409082e015c4ec89df13ca276c06187d31a1a052c30f89ae820310c427d84ff0d1203bc20e8101052a0a4c26280de8187030c4f140df83ba08840eb80df1c72110c4ec4101886213ec27f868901de131404840ef883a0004507868d120a1a42061c9df129227944f081d105c10246344803703ba4bfc04881d72246445c1268e8a8123077493c88ad07ba38aa03bc3390a9d012600480490ae2069c02480090346030c07780770012004416c8090818701dc06180ef004214cc3428049006e168c0d285591ac103be02480090ae201dc01b80c300921974004801100021d1c9ca831b09b2068c011937b033a02641fc82d306ea03bc23a803d02bd03be00886690902052c02540e195a6058206fc1d71d8e462c2f59196818701dc3428049001200040ee81db048a048422c83390ae2040a024c077001200440888049035a06c40ea84ff0a0220a4048c685003e1e5c2b5404980ee0024008811100020124032800d02b205840ea8c2309fe140404880e10676046c1a0810701de1cd2024c077001200440888001009200340ac816103aa308c27f85010d0a037c01080e1025e05ec06140e1804214cc342841b000200440b08037033a06942ac8ec91d2e3abc39283631d7a29445298519043d030e03b8111009200340ea8501000200440ac84ff0d0a037c01080c281bf01dc004811103ba076c2a7824308b20fe458a8618809301dc0048037022200040ee81db01be18bc0ea84ff09f6) (ReplayFast.packedGroup 6 0xfdc2d987ab0e8e367439a859f016a11fc02c84770d6e027c299855911aa387a050c1d307421cd203fc1dd0b461d1c19d80f3063d017e0888017012201240ea800d00be16a403f8735023a032c56d405f8222005c048804903aa00dc3c8800900be152c9208cbc80eb00244ee89e713b227843a883d91182247202fc00d0222005c048804903aa00dc1d387910b0e1f24004873500be167c6ce807503a603bc920819080eb00dc00b809100921f240068009002200041ff8af7124a1c1c22c8c6b0f2e026403a405f801200440ee866903b61d1c19b831f0606074c06e82d9033a1c1c05d86ec807700dc0488017009204440ea85870f9202c400680090022000433481db01be017c0af83a70f2200ec39680a116760c0c0e989250e0e071c37680dd0ae202ee1da80ba814300dc2c387c9001204440ee81db06420cfc1a083370b821d1c461859f08ee1dac4ee89e712da277c4ec89e309d21f443a881cf0bce1854954403b822200dc00080170162004402f815f074e1e440068091009207543e480df001207740ed8735075e16943308cbd007603546f7932d0b521c0c96680770ed62e3c67b89d68077002433481c70ae21d1c6e4834f03a61c1c37693cb00760664080405f801a005c04880490222075401b87c901be00440ee805f07ee0e8405081ad063e37bc39a40a180be0e841fc8037001219a423f882d002e024402487c908ae0044006811103aa037c0a58587016207740ed81c7055203742b886ed0e8e1adc1a7922d24521cd433684730cc21a2c03b800500c23fd489b91290662432a030c061158a0e4446c835080bf00dc00b809100921f2422b80090cd211fc008800d0222075406f814b03ba1eac37786b70dda017c0e382a9076a46ac2b880a115ee0b2c2e287470e6a0d3c239810188b2042202fc009006e005c04880490f9219a437681110f561a6c00681d501be00440d6892500be074c08087351bde11cc2d488eb0e06007c084c5590a663aba080c1dd03b60cfc1a083370d0e0074236876b122d03be00082f9075d037e0588009002200dc0008159074e1e4492080df0c86249419583ae81cb0004593856907c614e42d840df806e0e9c3c886c90b0e002400081dd0cd2076c23f924108ae2bfc35b86430dda0ebc15483b501960acc16585c5003a11b43b5825912d9012631c862b0091024600680910e8502d60ed946b067e0c0a048c091002e003405a85b30e8203563198270816b10b407e87408123005c0068111012207543a082710e6a02d419b8571085902d60b287408123005c024800d012102c601b879c8093004401b800102b605841d38374802f003400881110002012400b81d5016a02c2068c009037e27c476d825d1f3902d600880010c560f1c0b040b184a60f040b080918c4e1d0200bc111006e0fb43d5800924820124008801702220fb42a58001162205641e08dee802f161c0248017022200dc1f687ab07e20fbc0068009002200040ee81db0e6a0c0c63580910b6202c404d801f04820db42ac80b507a21cfc19e91b1100502d60ed81dd07de0fc400f824100121d0c1e488390e3a1152058c017002200041f683ef03b6003439a830318d602bc02483f107560024098804f00d201bc04f83c907a20a9c00284590cda24841798263022e205c9598d93123e1d4c5468621139102460048b270b3e024403783c907a21d22048c011033a00241f8809b0e820f441e6833d05d23d8c3928f5e80930f4c1e5800d0e85005e0888011002e0f4c0db8550802f044401b83ed0f560fc41f7800d00120044000804900fe075405880b51b0e03440ac81610c86189c31585d3020e15541e48bc5187201bc41c801726120242068c3c104a502d60588011000203340ac815b010b0f0404240b187e200440008735148e032c0ac815b10a60216313874680ff16a42ec404980220444000804903aa168c2d48735148e032c28983c702b101261f883ef00220004326855d025e005439a80cd02b2056c31383c1020d00560088001019605640ad88530c4e041a006c7290e4e003408880370f56005403f85ab03aa2c942c5875b001200440ee8c030eae304c23883e11d061af42578085002e012415682dd03a606dc3e38091867a1b1c7e587211f8102160048011006e000406b801d261a207c5be83f106ea507203fc1110b5607543ad8009002200dc00081dd03b60ff434182431806006c74183f107c2035c2578375261a507200ac111002a16bc028c1d5007b00240088669280d005639480010e4e035c00680150c861074004842f022200dc3d5875b002207743ac875703aa11643cb826d182600ec02482ad007a20b433180ef036e1f1c0cd82bd0356037a024c009002206d4034403d8012304c3cb842f0022077415682dd03a606dc3e382bd067a06ac06f89d0807719a401e803b0d8500560ed872900021c9c06b841d001210bc3ad80110222077405a87590eae075422c879704da2e54308881f088e27744b6898f13be274c4ec89e50ab213a42cc85f307161f4c04c803112250036008811100020e9c1cd815902be18b445740098222014409a800901220752004c009001a005400880510092076c03f872924521d6c01b811103ba19a427f84fb0a020214361801f00721eac39383f9016a09042ac8e108013003400a801100a2))) (q (ReplayFast.packedGroup 6 0xab419e8667092e0a040a289f9136227b44fa8a0117fa088421c8050809312240064015801a00243348819002900ee004842f03b600ea00ac00d0046125402481dd00c60ab40058009001a008c283833d0cba04442bf8503002a193c0ed866703c20a040a289ed13ea252c500816700a20dcc1104063801600340048011006e0444000866903b6316c65085cd00a6141c04583ed18c2056468f87ab00fd012600a800b001a002400886690092034c6504049801219a437486ed07a2003439c865d002200040ee91ab055201240974015801a002433487bd002a01860048933001901460c68fb88077051404a40158002002c083833b001a19740ae80090022077433481db002a1ba4376831b0e761624148853300764ca4024c03d0126056201dc0090cd21bb400680110002076c14b8ca103a6141c045817b1a3e05640ad8cb7057e010c7a48029229d005e2998009086615bc5c78fb6802b0004005810706760034004864f006e077405982ad06361f2436380151f961c8c7d5401580120cf44c686890336075c4e8400b81ba003432e8011035a03cc0d780f5002a005c1fc83ff007a2094097800d0c9e002401b81dd0cd2076c3a487c906d61bb46e783551022002a011c669001211fa005c0111eee02bc0048433001a139434482470046032c066814b110e030c3e9803b03a2002c4ff89fb21e227f201dc057002204c44aa895312a2253c5b783630299002e02b80090866077433481db03a200ec0058c6304ba356a01dc00d09ca29ac536840714d1008e004800d0a1e1a242198011026200dc08881dd03b6125c3d5895d10e21a741c987cf10ea17e496e817300ae478c3cd825f0d3e318c5374017801203d400881af01e606b4006864f006e077433482a90e921f2440c86ec802b03d400881af01e606b408c87490012003432780370222077433487470f9219241b586ed1a360aa41aa82cb0c2e140c02386c316221eac03a400d80220444000801700c20054024800d020e0484435400d80c2012400b800d10ca1d1a006c111002a005c09281d5009201840088001001a00ec011815a8077044400a8017024a0754091803a801b005c006807e8093018400b800d0022000419d804900a2018c2168741079621940ac807f81960a2a03bc0371201014600b8111002a04840284075807204da024c017067600540088111000207741e6831f024203cc0ea862b02c2056c01e8402802b018400b801506921d043a383cd013900560308017001a04446e48085002a01dc0ea812f00ea012203bc085002e003403b4015810a005c006811100fe00f404280611b92005c000864d007604bc083801508060362042c017022216a4028407f83aa01de2d7872e80eb032c39b40618002004408880170b460754319862702c201940ad8399167600342c080c70e6d017e656804a80b30044000855d02520194a044053807a00241e183f50b9900f601b80f6802f005c088803d115d00ee0298009180600ec00840538022000477f403b836206dc0da842d0f25008e3158748802f00340ee805900c20f2c00b8665063d005e006872f006e016403083cb002206c407e87410f920c5c08881d50b0e002421981ad01ba008c00683db0cd2076c29485a500be2bdc029843726e61984376847f090a005c002808d08b219b403a88d9130225f44bc8989007625a203ac3db00122a344d48aa314e22adc01dc61b0bf210f200bc85305ce00dc0ee807706da11bc624855900fe005c01d822d0ac60a4c4698b7513e5018600681110e5e094c6f781d480bf00343984059801a0044000805902b6058403285d080b300341bc800d0022067400081db0e8e018c32d4023801a1cbc011806110ae11cc3a0402380220164030814b02f20034004805f004601d4034855900fe0cf48d585d080ff38b40148e0e80eb002404c91af00dd017e008805900c2052c0bc800d0012017c16b809b00de0de4008819d11d61d1a02fc01100b201840a5805f02f205ec0578009000207740ed8069003e01dc6e7854f048a03fc19e83ff067e19b413e80d710ae0ba40f58f5c80c319a4004848280bf004402c817b006e47fc1ba4059802200dc088922905ea07540248035010a1452024c0110002507201dc1db02ed005e0ed8e1f1cf23a5c757825d24e1003600881110002003400b80b1012201240ea805f02b201fc01d874d245100ee00680170222024402481d5006e0004058801100be056403f87c90d92161c00481dd0cd2076c050872d1bde09c42d2803b038e0f54216804f07ee0c8419c87ab0b82008c03a8b9500ae11fc02c882d0d6e027c14783910a6615640b7403b8222005c048804903aa02842d2932d04e200dc6f7872d001a0004058801100be056403f803b081a1f24004866903b637240d6847f00c21eac38192410d6e116404c80770ab2069429984471d6e0cc473c4061806e002433480170122012400080b10022017c088800d03aa1f2401d815900fe02842d281ad01ca11fc416848501ba1cb4294840d0b0e1e3c0ee81db07f2346c3d486ed245a12cc379866d0d163124103800500c22c5c20a8bd1112e183c47786a48143003400b8111012201240ea80a10ae2372439a81db2871028600680170222024402481d5006e0004058801100be056403f87c9001219a40e389250142) (q (ReplayFast.packedGroup 6 0x3400481dd0cd2076c0008a111a3e00e404b808f002d010e5c082ac807300c458281db05020024008803700721e44541804300d205240a58a5314fa1dbc57c4043960a0054508800b001a193c00481db183a086c0a24033801219a4242847e802f0ab45c082a8800300c4003800b001a193c0088037022200040ed869b0502010c3d5879107360fb401c8159011e071a003c00d001219a440c80170d92003427280090022077433481db0dda001c3cb8dcf059619b402a804f24360fdc3ad833f134a1a1428587ed098200cc0188047008a061c0a5869b0092014c37c835f1212250c99a896280a72d6400684e5001226145458ab110fe2aa2024ca7f06be255a019c00d0cd2269401b811103b6347c3d59352800f0024334800d01a6003400480170cd2002c32e801103b6001c2ae8129069201541ff83f700ca0d0419d80af0e8e00cc02b8029009209f4029850318fe1912029c037022219a436187ab00861f92024cbbb001900ce5ac89e5129227544eb89d303a20b1c58792051709001e0048669002e1ba437683d10016003432781dd000e30740c58355009200cc4b688890a062f6a024c0090cd200343de8558806707740048669002e1ba437683d1000e0d5468d800d006e04440198503008e1b0c3d580431c6e00b474c4007801a0024334800708fe140c2ac8033801219a400b86e9001600dc34482eb16ca358408280330e721cec4c28a4901c62a82019c1050ce61ce439d8979147a038c5354007801a005c14b804f001219a437486ed0d9213944f28949058e001c68880830ff2032445d890f0dfa1a6c01985030a66220439c89e0806700cc5ed400792922794006866903b6156428189db111a001c019869b1156347a00bc00d001219a400b806100921ef4344404980c2005c02a866d001a12ac024850b00ed012600a8a1b001600343278009002204c401b8063129a01ac0e387c913660cf43638d1d144100ce0ed8820802f003400486691032005a00cc00d0a1a002400881dd055a233c0d98068802f076c0ee8245002a002c006865d0c9e002400880370002005c00c81d70d1a25244ee89e5055a014c5f380690366275c4f583f5030a0ecc1ff83d5139e15744ea838312da0c9c0e4401983b607741228015001a193c0048037000200643468be70355006600b81db03ba0914005800d0cba193c0048037057a0bac01a83f500a62f9c1ff83d50aba008c281842f0ab200645b28033061a01e47378b751a861ab464340358016002445886c6802f1ad40064015801a0a2402e8289001a002400a8bf30092016400b803500e60154005800d0c9e002403a8077067a018c0e34077801a143416b86850eb6486a03ac00d0d1214342ac4035806a016600a804900aa0024144800d17e6002c3278037115a0ea403086c710ce1f241f783f1079a486c174873907190156005800d0cba15741a4834507190126004800d0cd2206400a800d08ca1dda01ac0090512003400a8bf300ee04f200ac289001219a400a803b0dda00d201dc00d03ba076c284850d0b1e007c1a28854806b04f400a82890016003432e864f0012004401b81dd03b6008c2818507003e00841a2824302560fc41ea82d1038e1f247bb833d0d8e050c1d48f8d061a034200ac00d001219a43de8289002a00ec01a81db03ba0914005800d0cba193c00480230a0e15642ae834907de071c22a403b806a076c0ee82450016003432e864f006e142428685590aba0d241f7833b272d00d60ed81dd048a002c006865d001219a437687050e1a1bc4284850d0a0a219c2ac841b067a157402c803b07ee09f200ac289001a00243348015002e209437640179c7200b474d400b801219a400688190015005645682d480170034004866901a6005c00a800b001a002400881dd0cd2328415686c7006a01243de801f06d21a22024c1dd055a002400081db00e6007c12281d70ab225244ee868d00aa38e201ac009002e07740088ca1055a0054363800b001a00dc33481db006a012403a8797003e140c02386c30fb600e43c880431f9243bc89291a322aa102c323407583ba0ab401b81db00e6007c3428e391d163aa474d8ecb0eb60a4c1b18241007a2832039c8110019018e00681dd03b60fbc1f8921b1b86090a00ac00d0c9e00dc3e483d3002901260ee80170012004465082ad0d8e012403b8faa8093002400b81dd0022328415686c703b600d40028245001a0124028c757134901260ee82ad0cd2011c36180250fb500d600b81dd0012004465082ad0016003432780370cd2076c01a8559000e140c02386c3028a0cf40d787c90d8e1e642058073088a253201ac00b001a2fec00b81dd0012004465082ad006a06bc00a8168806b0774156800d0c9e002401b81db0f921b1c71c8e8b1cfa3aa474d8ecb06c60a4c5068b61006a282200bc0090cd2005c23f400792de252c00389ce802f002400686690dd21bb40058011000207740ed85030a0e328400f8dcf0d12156402481030e7614cc2f6801680930034283800b0a0600240088ca103b619a437681dd003e373c2ac86890dd200dc39c857b02c500560058011000217a40ce400b801a0024334800b002a047c01185030a0a141c01080490dd21bb41e880c480930124004800b001a008c28380690cba04442bf85050a06037432781dd03b6) (ReplayFast.packedGroup 6 0x127c8e387250546064c2a9854d015a382401b4193a38e45bca0c84350262029c0ba93bd08521f246458749114a0c1433091d501d6064c3f641bf8e4200a43928f3282ab0a94983892309b21a5c037815525d60fa20dec72522c906ee0ce914c83731c8483041b79e5244a20c6c22b031906ae8b981ab22e106d697e93928363021c65d41af805e00f20acc72502b103c63ef80f0835b1c949449174834f069c3919173035724dc75141a79d8624dc8cf4007800e01ea0d2c1a10347459c391919283431c949d1419f805244b2071c19f01c5025611880952691067e391819d80523d1a0cdc7250e423ccc014913483334c7482c418d803a182c0e941698a5202f208ec119023a05a40c6851c8323129c22e418f8bba21ba0c6c5cf03aa16ac3e0415780064fac0018157247602ac92380ab2479062e0438231045e4f7a0c4c43b003f149c2928557003d061ea2b8666830b4a3c9d28183896a12146d34157a37e1c940ab40978aea075201bc09724a60c74970829f006d05e639181788303127c9fa8377083612b48e3935f0b4a184a0bec75f27ad025e18e809682f7015c02541798e4a43a20bbc43f0f2905d626b85d682e71d5c4214171893a46ca0b7c595190105ae2ee80ab1a7d05a62a0811d10c5059e24f91b282cb184c23e415f82be44b20b1cc4322590586390917a82bf1c8402a913482bb1c8c392918682b71c8c88f41598e4245fa0abc72121bd054e392872122c9006600c857727e5054611981ec829b06cc0b041498d262e820a1c693214504d6012802d1ddd006600c813502863e840a4844100661a4c7d4414995aa17746a34145805e3daa0a1c135246a3b740558441005604f600a90a2826b015476e81350e4602ac09bd3f71ee104d676e80550e4602ac703844100661a4c016915682671c8c7cf412f83de18140f8412d83de480c0f8412b8e464562094c7231f0503060608d1480b70b2c02d412587f20b32091c62f0a55047e32684a8806b00d4371411d892a04ca000c3d30001046e30487ca800f17ec003401b80364df208cc49b1a55045e3919152822b02ac2e3853e822702ac32581810b8e3272088c439114504262658cf0820b0a543ca4103a76e46e467e4101814a000a07fd34927fe16d207ec207197500ee103803a81ef118c03e408f811e322a07ac725203903ce35f8ea881df1afc8b140b58bb61a6446f8483016a126c28f83f3083903962ed8567018d038e0148f2c81bf009478f40db86fa506206cc0291e55035e0168fa081ab00b40148ed481a710fc3b340d188760682066c5db0acd032e23381252599031e34c80c708fe120c2ea8666818f135c30986670b91031628d84a51011030e7a9802d1ff502ee9f586fe816b1254301849d0f0502ce013802f00563b4a058c02d1f45002e005841a8143310c001409f89421eda04ec0a90dfd026e0168fc08133154c1a14085810a42aa009c43b19a6004c44f4037806e0d1c125403d9a3200f204bc757006d025623280108127428c37a90a4812300cc48d855304c21ac49e8408fa4aa4be2046c757011a00cc96f85830dc1023696f858327290216391909a810742e439190a080ff39b43918e6480f342ec39190a280ef10ec97c40758876004a039c723200d019685e87232149018e85887232139018684c87232115000600087ba80bb00046ba40598002484a02bc00115d90156000886080a700048e2405180024932024c0012519010e00092d4807b42dc391909e807710d4a05403986021b8c123812d006900de3a1825317ce081200dc3010dc6091c00d80358aa6036c20f4033800219aa010c22f0041008e21d8412804309841819024803f14a494340198aee1edc8d9844d056a10ca00bc6b318e24e3a00ac0012485004610091f70b69003614d8ef680070004001400b88c2117a004c00123e1001e28c8c7a800b1d7423386848003006401a8007001a008c28185070042141400080150016193c0048669000a0fc416581c714361bb44a68017067a0d7a002c00d0c9e008c32e8011096200cc00385030a0e007c01083450a0a005400481dd0cd2076c12181d304fa19b44d283ab0d1e1b0415687291436005c5048389000900460198035000e003401185030a0e007c005865d00420d1409580010022076c3008f7705a209fa01ac007001a008c28185070042141400a803702221a6c00c80330f5600d416582d1282900d6088869b006e006401987ab000e003401185030a0e007c01083450a0a005400481dd0cd2076c0e9827f00865052019c007001a008c2818507003e00841a281dd03b60fb41fc8d1b048619b40194019800e003401185030a0e007c0108345001207740ed806b059601441214017802a286c427894d0012284c000800d0c9e13940088131006e1b1c01a885d13660cf450686231ca5000600a800d03b600c400b803900021434384870f00320a0414e4039800e003400b84650a0a1dda002c015129a07444278007000a003432784e5001234448f0833d06460d3c50540338012003428286690dda141c00a894d1436001c002800b0c9e00dc0e387c9067a1b1c6884017800e0054005800d0c9e002401b81dd0cd2076c01d80010a06141c00f8021068a090c1f8803d0596283403586ed038e1f2419e86c71f563f2c1b18f9c800300cc0188007002a)))) (q (q (ReplayFast.packedGroup 6 0x6ee391872501b206ec78d9139227a1b1497b41bb81b21c940dd802f00523bcc3628f3483771c8c0148f38827700bc766406b88ae134c9ab806b079e04ea03ec44f00f9060e8378049216d036602a80d881c705ec39180191d750366071818301b200640da81ab805206867a08f3281b3036489541838e4a1c8c0c180190375060e391914500523cfa03dc57b00f5038e07181830342386470d87231c4600bc3628e128343060c07181a10d8a00a40138e62834300a45d5418381c6068421d8183034e06ac00f92d883571c8c00f86d2834f3c9c3918f188343038c0d081838bb6237c0c193248343038c014843b025b054c00fc0ab003d01ee03d852681c7038c09681a1034e00a470e41a7830a00a40178ef483433c7c74a8185004e4242096c725065a1c940c292d90e4a4bbc78c40e3836a06fc071405780aa06ac096805681c31264620405d8bba03846ee805c803b07b49808b07003904b60d383010eaa07049a1931880af1d540d08057025907062a283010e6d04b63718755034204b413b937e837b15ec6eb872b0e8904b6180812d034106ae02a81b5005e010c01e41a9897232a20d3c2fb04ea07c20d0c0a50a8a41f20cfc48f03d9066e14a926a806b015401a4193894e36520c7c553003618fa01ac5430069056639081590e4a060467981a1001a45ea01ac549006902460168fa4806b00d40da818f0122055c12f8193231a154c123891b00b2083c8e38435090a1aa40148f448327055c048825f0e4a1c84123891b00b245ec8bf8435090a083c354418f8f0e0606390872522f905f61559310806b07cc00d817d0dc64df401a82d11b9505f62a9824726fa246c180868302361cca09ac65d02f9039e0ae80e6823b12ec2004035860200d206fc01910e5009600390c28023004401240b580323762003c007004902ce0e8929a813f05c42a0811d013d017ea2b8c9c804b017c01280b31f2200bca068f6a816702cc012805f0e463e7ca06802f1ee102ce05d802580be02cc012807780ee000a059c05f27fa02e204acf2f005244ba02fc05f005a00ac9fe940d00c1017e04a802523be028491a4025816a009402f8fa500a2059c0598f6a80bf0154679402580be02d402880251a4a0602012d1df0e424ff4012405f831e04d402f8699005600f205ac0df00a2037c0c9872302ce02d409b419381be014406f818f82ce04d206fc0df031e1c940c98ed7093e4e9405c418f831e037c3928ed7032700a47cb40df81be064c392849f274a00b49c9419381be063e392805f0d32066a06fc725005a037a09ac0b302690636349818e831705648ba4181a3be00b497e40db81b63a8a04ac02d27fa02520bdc72519bd05a63929146829345f43909172828739a421d90a8827f310c8ad41398e4606848c9411f8bba02ac9b0853d0f3e4d7a078c7232331039e8b2872122b9036e3908eaa81933eb43908fa4804b009479940b98e4a33e204ac7252725020624e93a480ef3e946218fa080bf4a8424f80db0901008e3928e4a80431c8c836401180aa0554003805f000601dc0408f190152412405c93e7014a0a8c00c869327ca06040b4912922663a3c0108207043244bc008865d0ae5008621d8ff325f21fc43fa889511ea008c8218529004244ba040c077000e000c055805f25dd01de0aa81570052001c00193e7015202ac052805f0a2204e403b802f028501de1bd82a3009e4b6409f802f1fa6426c8528d6d1ae2429c03b82070402080c14f8305062a0c640d8837f0c7a399421d810b042e085407885570ac202043d7835d16ee2db408f87c8810310ec1f580c9106e06a4073880d0fde224c00792fb09e6020203bd0a504be1a6c0f1883d0fe2239c821932f012a01dc732413f805e401a09cc0ab03024b6205cd0c900bf01543918139000e000c052813f27ce02ac1bd80a902ae0a8c00c900121320bbc0c9816920a644f4800863d1d3a10ec08580b916da2d9c236934526e60c0c010839f00bd04fe0038003027202ac39181810326426209cc723000e055c00180a90156325c09c93e70d2604fc05480ab014a0a8c00c8511009e05240b4c8a907ce021c0c5818d183e11e42b387b2829300c49d4802f1fba42ac0a4807e827f02ac3918181027300a436940b982720b8c09f880f0171054e0138060803f177400f41498876097c1778cd5107a210441f88a10fe2202c44d88ef26ba47740858cd3017a4bec05c8427001e139c30d852f0a62073494d4089811231b201bc54d1bd1001e9fe8003006e054c003814910e646f2003c00702ab05540014007806e4e4c0d7803702ae054c00180a3014e00a40b4916722ba45d479682a302f600548b98007231a10e437a81ab033e1e02003c015006e45740c580211d4614a4003843b192215e425a820708fa1264008417b84ae097c8b9851b094a05ea0b4c1530e4600dc0ab80030262464c8bb91871fba468417780291e8e0a8c00a919f19aa2104405889b02d2467421c8c05034e067e242808707ce1c440c641698006029c01b906f02623f74051818b004205a4761415382a600dc243819b8e4622720a9c003026200dc01f81bb0e46067c96d40378006054c01b81098212134c20041539886054a0c9c0271e4d00de3908036807f05d4a0c91c70b4a15343308613007e1fb201bc003188606f40cd800302aa) (q (ReplayFast.packedGroup 6 0x16413c805700d601b47fe8fff1c863fdc37a843f02de1c941868ff9020a3f32036c05901760004035805700da349406380cd0046084c05ec725017903ce05d827900ae165c80b901902ee404205ec057017609e480f90132042365c081406d80b20004035805703a2015c05d81f304f207140368059000201ac0418213005e02f4064c1150bba058c2b38164817b015c05d82791faa3f6466581031fb5020e3918e5080db059c036406b817609e402b900b1fe6403480281711c89000605d800103e6005c02a801900d606d400c80b880d7015400c80c8802f134c9d7810927e610bc2b692810cce01ac023400180b202ec0008083002e03c405e816901a31c940168fbc817b02ec02c8083002e03c46928699000209e405e8d3b04261c940689138817b02f401680bb04f21c940e5819b1f7e05dc7e040bd8176349405e886881e31a6436285db11be03349b593250946048c84081d90f1a041c3c24017802e06d400b808301720002041c0550105034689f9149229603440a540bd8e4a02ec69282791d6a3b0475f80bd052a069a041c001002e020c071c7252319020e05d81f304f2071400b806d00b200040bd821302ba3fc422181b5017609e439180f31a2a012462180bd234101b617b94190a8e01b4238848f01161bda00bc0bb0002059c08280171ac235f40788117087600bc00f8082802f07cc05d8279038a015c0448d5900b20bdc093816708da000400b821301c62d2c085872301e741d4829810320ed038e21f80e2802f02ec0b380011aee038c21c8723003e2eac0178e6c8003016405d805703e6005c00081871a4a058409780f322e245a475291791f4e14b40d440f385ee0bf402c80bb1a4a0584236827900ae07cc1c780f30426064c0f6824905ae31b40c2916b2256040c8b6419380b202ec13c826f0e32064a097c69900b204bc0f7875b06721e8439a87310caa19743268c7b09c60c4c3a2419383e6016415680bb05ee07a424787bf18a6313462a94110d9a3eaa079cea101e638bc75385631ded061e000801700b2036c0c98b73030d064e02c8017000202eca0c8435030f02ec13c81b502b20242000c7790001041e3d1872723de1d12000c0bb00ae09e40f981c505fa0bdc04481d3037e15ec054831b037a0004083408985ee0bf41f8826f033e0b5c6368163008d005e02c80bb00ae07cc00b930b03e207b417e820704920fc416582d70112011c1b88485093e05840b181db071e07ac20888950fe2211c97c81dd271d058e2ee80ab0ace061a00bc059017609bc0eb81e11a4a031c0b0875902c6076c0f581930e6a14a46fd801703bb412414a905e832705840b181db03e635640c941dba2e245a40ee8ea48327058c236838f032607aa0b1c1611a2a076c0b141938426015c56d81931696042c82441eb82c23a847518e8f1912076c72c41e1817609bc0eb805904f207cc0e282f71ab2123c036816108da06d406d8b7303b6064c8b8916903bb335c82d41db817609e468a8049188602f48ba4193842602ec13c805715b62d2c085905d0206417a036c49f238e50642a3854d0e5611c430985cb0326022c3ee806d08f9075e05d810501ca06fe02c80bb04f21c640f981c51ab2015c0f980bb04f2071456d805902ce058423681d7071e06fc1098c531696042c82e86f520bd075e02c80bb02ce058489791691d4a00bc5b9801f214106fe7508e8f003e046a0b0c0bb04f2458474f915b2252458c0b8915e8177005405d40d9814245d205dc0bb02c2036400c805501bf037c07340d988a203620ddd09f1886426a0dbc7590a721cba0b0c16102a605843bc81aa82c305840dd80d882c303640df8059036e0584895912f1e3244c4899843909164a9c44a889711ce23bc22d41bfa36606fc2e785750f6d07463928723204506e60dc9058839f32840d840d38fee034a0e2c1f1038a04ba07fc0ff03d9073611c848f033e07c411a876083971c940168fb481c71c8c071919923063fc4836417390a605ca05cc02d01710726017909c838f04140d840c9836a00b4064407b815201ea0e2c75b0c81070e11b8d4c837f125440381c2834f3684088411f823e471a096c40d025a037e06f800282c3014496c411f8a6e047c08c849f0c264d7c3ec808b1011050e0b091708077211c4508425007607e2082c0a91a2902f601790b3216a39a485681430209007611d81b1003902ce6c28429117d003e08588a70fea202c44d8cd315c24be400780bd25f6139c25b855b042214c4059419d805a3eca0a5c8f5208501b60a5806c8113123c04481d282a3074c2478150825b456c0509166817702ec00c812d02a701540da412d80aa00640ce40bb80aa02ec39180d9036a069c8a2812d02a644f2096c1a7036a06ec8a98439025906ee00a81ba8177071401480bb0e4606fa0e2c7230e4a00a402a8f468387107c20e84610831007611d8bb327f24c0400e8b07068232120e0c23b01fe2eca0ddc23b176606ec07f41bf805e014477d41bb84762ecc3ab93010b8a1704141411b805e01fa06cc11b01b206dc0dd80551e32054c0da41bb80aa036408d81b7035605ac96c411b8376046c02a87230e4a45347938153958602ac0a9411b80aa046a0b8c213087e040a08dc1bb033a05c404f85412366046c23c841d0e5e1edc2d585750831067639187250339) (ReplayFast.packedGroup 6 0x4d4357403780ea2112005c00b01ae00b400580551f5a00dc0b58167027500de3908059006e00547df4037833600040ab869b04be473c69c8fbd01ee38ca00ec4632691002e00e800f00aa039c02c8029006a015401b800b034100de01b80550316036c14a8d3904be00c46ed8180806f45d4751820d00524edc79688451bb620ec677403180aa06aa00ec0171e520324759401780aa046404f91b308f212543db8567012d003e0ab8001801e015c05d80010182115c00c81cd07e209e43ab80ff0b96015403e842b1b9a02340f4801718921e449e8860723a62c3200bc019000601bc0d980ac801f003c0a980170176000402b88dd039a0fc41f68279038203fc01d80511b9a07a46248791289e4f4200bc017001e054a00bc0bb0002015c13c8239020a007446e8167039a0fc407f803b1b9a05cc0f48036801f005c20680bb000207341f883ed04f2015c02c8033038203fc34c8dcd03d2003c624879127a2181ca278051161a169409a400f802e016402b80bb04f200040e6840d038200cc34c83f11b9a05cc07f81e9006e011c09c8057017609e400081cd002e103402c81c100661a641f88dcd02e603fc0f48037009e000405d827900661a646e682e700b203fc1038057038200c4392872303a206b40bd8dfd005e4edc21d8183001e2132023c057017609e400081cd002e103402c81c100661a641f88dcd02e603fc0f480370a42016400080bb04f203fc01986991b9a07a410381c101b610ec0c58295276e033c42680711136320c023403780661a643ab805907da00dc636808b27ae11ac32a87ab036d00de2ee80ab0299005e0358059000202ec13c80ff00661a646e681e9006e005c025815c802f016400080bb04f203fc01986991b9a07a40e6803707da015c00b815c80d7000446e80bb02ce00dc11c81cd04f2015c0e0875701fe172c01d8dcd00f60b9c0f481271aee1c8c80d918f20d20a54186810b10da09445a740378176000413c8059006603fc34c8dcd03d200dc05d80d70097127ca0c8141008d00de02c8001017609e407f80330d3237340f481cd07e205cc3ab85cb03820fb411c8057002e400c8b18e9f1d660a540249055024e042c5a7825116b5005e24f91c70a8e06442a6804b0c2619842eb944e801b1a5c26c8ca4800302ec13c8001001a006402a845101bd003602c80bb001a005c89780370076045a01bc169225d005e0068059000202ec02b80171a4a00ec03580d100b200ec0e18003018e1d64951873505fa05441f887bf006e02b418d85710e8901ae8b880a122bd00ee07280f0802f003400b802381c6050a00bc0170e46003401780512171005e288800d005e4cbc001400d80b202ec13c81f3001a005c011803b1a4a03c43928f97227e44e48a4914b10a2470201dc023036a02ec0118017001a059c01d872300d501b6054800280d702ec13c91451f3e455c89e88f3238100ee02c812a8047005c00680590176008c078803b052a02ec69282790e4a072c035802d005e3efc0d38f6c80d71c940168fae80770164392809a8047005c00680b9002e0034011802d0e463eec0178439003e3dc2011c0bb02ce1c8c0ce4017801a016405d80010386015c0018087002e008c06387592546033401d4023836a02ec02b800b038604140e3820702561c8c05d8279228a455c89e905320860c3463c40178176000404380030386015c00b8023018e1d64951803b8e6a0bf40a883f10f7e00dc0568c6d024207a46e840378d3217841b7878c8047005c000800d004604e402b80bb0016000c0738439188600bc05d8087038609e402b8723007a467c02480fd0205008e02c8017035a003200bc0570176000400581c300b201440e3820701ca005c011802f00c5008e14a80bb04f207e442288e5005e02148218078801b000402c80bb04f2008c898912b226600dc7c8800d086a10e4a0c9128806f02ec13c91310dea070c02b8003001644a4621912d038e081c821923311ee12d43f08bb7236d008e05d80590002008c692803701e200b403b40378176349402c82790006031c3ac92a3019a1cbc3c7803700da01ac01d813f22cd01b68b08c4322e501ae37a804080770a5405d80031a4a23e401d802f096a4a3c0dd40418d4e4e0c352403781b203ba011c0bb00b209e40118037008201b406b812d087201aa036c059008202eca0c843500d702ec13c81591a42068c0069172808301640c54037804602ec0b380d7006e00bc05880bb04f210e400f8f6b001a01e201bc059273d008e02c80bb0002070c13c80570006021c011800b006e310c06c812d22e60a5421c8111005e040c25a81bb040e073a01bc0570176039c005c49f238e50642a6800b02ea00da011c0bb000201640e1805702ce01440e382071d6602ec13c8017276e00bc422909d00f223948214017805e0192000c0bb03e600040118055002e015c00c81d100ae3fcc0168f508047015c000806d018601b402b80bb000209e402c806b00823494078802301e6110c0418ffd1ffe3fdc0068f4e8107084c05e806a80830164000806b00ae07440f980bb04f2071402c800100d601b402b8167011211b438c8d5900a20dec041821301e6110c6278c5310f21bd4020408380ae020a036c057017600040369009020e031c06680f4820f015c000806d1abe4022036c0bb0002))) (q (ReplayFast.packedGroup 6 0x44114802100120294055801901ba012c01792d902aa09e408f90a1270e024c02e846d071e39940858be30c7a1c645bc4023814a00640118ff700320294055802f1fad008e011802f0156006402a80628047008c00c8017226d008e05280ab0032008406e840d00460b9c87b90cd045207bc9459141040e3a4c2368fe90216110c64d8529016e1cdc5658b208047006487b8019219a08a48a080ab211e1034052802101ba197c955863d08da042c01384431e3a2da49a2803b00ce01ac02881951679007600480ab03be007400880230032015464c4023803a1c8c00481df002202ac00c939a803b007400480ab003f421401790f2803b0024055801d210600a47768059006e12943919294803b00bc391805521f5002600e800901461c8c02a889c803b013c00f4009801200f402a81d1004200c4004830d00aa009400e8dd303ca1034103820d004605ec01993490b6a119c23293cd02da4f0a012c03100aa05e2004c031009e3fbc0129101003a103403280090d7e00dc78880290085019602780648063013c0008031220100e601080dd00ed006e00d8038809f054c016802900aa001c02780670f1501ee02a81a480f30074005801700aa02ac0428723005e44f2005c01d0032077c00b915b002243f40059128803b077c003801d003f00f4880401d83be001c00e910b003e077c00380af0042037405680810d7e00dc87c80291e2101de12980b30e8d007602a80e700420c340f2820d040e374c02a8023003a05ea01ec00d2259008601080a7015201dc02a803c80ef00840548055005e06d2029c0291e1d00d66928034808b020400b8099015900d602280068043008401a80530d3249bc03b4045893e506442c80450fba13f40a7935e80a7014c0dc4073897601cc08e4077a0fe4102039c84b099e198420f403580aa00d401080538e4a0662010c017004100d6010803500aa005c056905902624f12010c02100a6381481540538042014c03980ab00aa40ba039cc4300aa41ba029c021188601ca010c05300ee310c03c80b500aa008203bc05300ed01e682c801920ad01de82a90630e4a0064832405da516089c02e81b080a701e403d8077084204c481e90551f9e416400880af04524e2c69b865f0c7a00ac82480530052019c774407b80f20034824407980aa1c8c017905280ef310c702407181a63252020c07100823bb2038c027005e3c32036d101188643f2035c3ed07961122034cc4700dd019e151803a808b129c022850b0835019600f910080bf00340af405d86820cfc6e8405b805e015e7c880550265014e23693b91ea23d7c7178d7b02163eb41bd8f9106ce2db2028c0551a8e1c8c09b4049887e023a023c05502523e3a021d0f9188643d2020c029210500ee6618763033d00de01d8019285a00ec00c8725003e24a401b403b808200ec0b38d25003d00ee39187250086444c01d911880871c8c3928047008643e2023c0310e46011c017804901561b142ee81892221012601d9088808f00ec746404183be001402080470e461c947c7809d1f11011e392806d275501060ef80050e4a1c8c0208f8900763e3a020c1df000a077c39293ab008200b47c09082808700ec87d40418bba044c05586c50ace017ca2b805d03aa05fc1f8827f01c100de0168f888063015400f4005810e000c0208005009200c403391b701f603b407c8dd1259a010c01b868300aa238c3a2404387f20b44636403784860fdc66340058082000c01b8087015a011c02191b700ce135c26381471b8e4e646c080048087011c020808700860aac1f683ef036609fc0d88069193e03849e984d7000b001433340478082000c043805100ce051c6e3804707fe0b440d8404784fe0fdc023405180860aac1f78047848606c2021c3ff059606c2020c00300a6010c02080cb008e46dc8338ceb09ae0fb41f8827f187d011e0018053008601040658087008e0aac1f683cf04fe01a407084d7187d0106028906707da0fbc1f8804080a3011c15583ed07de010613f82430082371a023c2c900b634cc020c0bf1ba100de04380510202000c054803119a2419a018c12505560fb4663401f8e4a056a006c031001e0154006801900ae015400c80150292097c22b818b052a1c849d784d327e610bc2b680291e6600bc8e7803d003e45ea018c00d0032003c048805500324ebc22b84d3002a4fcc8ba842f22e615b414a825f005200bc8e78f2d007a463400fc4530fa90036005800d00aa1482006c00b0162002c0148f2b01920722005c00b001e007c006805500ae01540d780550062097c00a8148806304c402a840d00b2062c14a8d39239e036c00180490086310c9978015008e10d423393cd05ce49b40f384850a524e643c893d0801b0034028804a801b007c005800f03e6032400180a9014a00c401b8087001a010412b8c6d07da0fe40be404180aa032400180a9014a00c401b800d005e429c0328295239e428409e8015008e10d423284670b8601ac420885f11fa078c12a82070eda16d4379804080d7229c44d84271c02104a018c20d00d600bc12780311fa501ae94f8d39005e121414a9321214900de02a811a806300dc0fc401f803e00c202bc02d009f33cc690404b805a051200fc0d5001600a4288933125b2063408a85dd003e248c2b384350872184c9ed8f2e808f) (q (ReplayFast.packedGroup 5 0x440c0048511006a001404a8007800e43cc029800721e60024017802d210a00fc0234007800214440034009800a000462185112252457c006806d000f08a400340058002310c0048511000a01b49fe80e680130024002800f001643cc85f80210002157c002866d0a2203740c780ad0022441439091090d7e441c37a8f57008e00a401f8f0e80230014000802101ba0114973400b801e0004288802101ba001c008865f009a081c112801b015a04c400580450025002e000802100160124753401380021c84288802101b601248074011801e000428880070cbe004402a80da8023000428880070cda1a6c0268d550446081c01087210abe108421f8ccf0092227c45288e523aa33f433d874b00720c140ff831901d203ac9ee837f021e04342fb8197201e358c9ce400f80e6003a005c02101ba002a007c0010a2201ea005c01b2015002600280010a22077c00390f300da1c848848d2500a50016000800d00aa4bf2000c011002a003400480a50156422c0158f9100163a3c00080271e32021c062400180220054006800b1d1e0024055908b00b200ac7c8800103e600149f7400b802a004400680090156422c00c912b001e02947f9802100b244cc0158f910016037403a8013041a10ec44f8845096a07e421382890d9e155c0378071188e21248974015802200040ab801100420c3401182ef03ca081c93d8dd300f2007c3918055002e454c5d580152692455c21a802b00b636cc00e8f2680471c8c02a801700120294800401f801202ac02a8061002f00bc02a8cc10022008418680090156005c02a81e5041a00b43918029005e01fc7b88efb003b004400081f3002a01640024017801e0046004801d0046009401b801f002e00bc00880310452009c0338f20806300441149404802f00c401780110cbe005c69b8baa802f005c74840318022008421f802f009a081c6f587f50fde00ac47a889f199e10942ab84b5040e02ac01080dd00ae19ec3a587470e8207fc034401f803e1c8c004801d004600c40128037015600cc02a909880671b24019802101ba004432f80a50c7a08a4055801900aa39b485c810b087e00b47b88be30d2642ec38c86f516f2005c2364031801200c402a80ab00b242f201bc037003e01546604037805e00c400480a500aa4002018c723003d009600f80090156010401280ab0e4601548444025805e3e0439180e521f5007e004801d004602ac00f8025001202947f98009002e00940088229225e197c0048025004200c40858e8e806300641c78011045211b405280ab00420374845921f004e01647c88f19226609e45f191310c7a1c6437a8b78804b) (ReplayFast.packedGroup 1 0x180050e4a0002002c0010a22017c00280070012002c0399168801700042108005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42845 : (runProg 6 (evenMask 217) (s42845,get4 s42845 0) p42845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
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
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h85 h89 h101 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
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
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s42845 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3397,(R Z7237 u85 85),(R u65 Z31 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4354,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u96 Z1653 96),Z5217,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6656,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z377,Z3596,Z7410,Z377⟩,⟨(R Z1144 u85 85),Z4610,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),Z5649,(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2673,(R Z6807 u89 89),Z2673,Z2673⟩⟩,⟨⟨(R Z560 u67 67),Z3821,(R Z7581 u89 89),(R Z560 u67 67)⟩,⟨(R u122 Z1353 122),Z4806,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2065 112),Z6044,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2866,Z6950,Z2866,Z2866⟩⟩,⟨⟨Z706,Z4098,Z7736,Z706⟩,⟨(R u32 Z1520 32),Z5056,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2234 123),Z6348,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3147,(R Z7095 u85 85),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3439,Z7274,(R (R Z190 u66 66) u67 67)⟩,⟨Z1015,Z4418,Z1015,Z1015⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R u48 Z2409 48),Z6726,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u65 Z434 65),Z3644,(R Z7438 u89 89),(R u65 Z434 65)⟩,⟨Z1184,Z4678,Z1184,Z1184⟩,⟨(R u101 Z1958 101),Z5749,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2750,(R Z6830 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z600,Z3864,Z7618,Z600⟩,⟨Z1413,Z4911,Z1413,Z1413⟩,⟨(R Z2131 u97 97),Z6110,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6976 u85 85),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z741,Z4162,Z7829,Z741⟩,⟨(R u96 Z1558 96),Z5083,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6409,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u122 Z3190 122),(R Z7118 u89 89),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨Z293,Z3495,Z7325,Z293⟩,⟨Z1036,Z4482,Z1036,Z1036⟩,⟨Z1832,Z5303,Z1832,Z1832⟩,⟨(R u48 Z2461 48),Z6751,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z488,Z3684,Z7491,Z488⟩,⟨(R u32 Z1216 32),Z4735,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2002,Z5859,Z2002,Z2002⟩,⟨(R Z2782 u114 114),Z6865,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u5 Z633 5),Z3886,(R Z7654 u85 85),(R u5 Z633 5)⟩,⟨(R u96 Z1451 96),Z4930,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2170 122),(R Z6192 u89 89),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7016,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z772,Z4226,Z772,Z772⟩,⟨(R u96 Z1599 96),Z5144,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2320 u37 37),(R Z6476 u85 85),(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3252,Z7154,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z335,Z3527,(R Z7352 u89 89),Z335⟩,⟨Z1104,Z4546,Z1104,Z1104⟩,⟨Z1859,Z5417,Z1859,Z1859⟩,⟨(R u112 Z2483 112),Z6778,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z519,Z3758,Z7525,Z519⟩,⟨(R u57 Z1261 57),Z4767,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2023,Z5973,Z2023,Z2023⟩,⟨Z2827,(R Z6905 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z670 u69 69),Z4034,(R Z7692 u89 89),(R Z670 u69 69)⟩,⟨Z1483,Z4973,Z1483,Z1483⟩,⟨Z2207,Z6290,Z2207,Z2207⟩,⟨(R u122 Z3094 122),Z7059,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z894,Z4290,Z894,Z894⟩,⟨(R u32 Z1634 32),Z5185,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u101 Z2341 101),Z6542,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3328,(R Z7203 u85 85),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3417,(R Z7242 u89 89),Z159⟩,⟨Z990,Z4370,Z990,Z990⟩,⟨(R u96 Z1657 96),Z5224,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6688,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z382,Z3616,Z7422,Z382⟩,⟨Z1148,Z4626,Z1148,Z1148⟩,⟨Z1941,Z5712,Z1941,Z1941⟩,⟨(R (R Z2677 u114 114) u115 115),Z6813,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z565,Z3828,(R Z7587 u89 89),Z565⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨(R u112 Z2073 112),(R Z6058 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,Z6955,Z2872,Z2872⟩⟩,⟨⟨Z718,Z4114,Z7754,Z718⟩,⟨(R u32 Z1530 32),Z5060,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R Z6357 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3154 u121 121),Z7100,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3455,(R Z7296 u89 89),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1019,Z4434,Z1019,Z1019⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5262,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6734,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3651,Z7446,(R u65 Z447 65)⟩,⟨(R Z1195 u85 85),Z4694,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1966,Z5760,Z1966,Z1966⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6835 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z613,Z3874,(R (R Z7633 u85 85) u89 89),Z613⟩,⟨(R u32 Z1420 32),Z4916,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,(R Z6127 u89 89),Z2136,Z2136⟩,⟨(R u122 Z2985 122),(R Z6982 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z748,Z4178,Z748,Z748⟩,⟨Z1570,Z5100,Z1570,Z1570⟩,⟨(R u112 Z2281 112),(R (R Z6449 u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 Z3202 122),(R Z7123 u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3501,(R (R Z7332 u85 85) u89 89),(R Z297 u69 69)⟩,⟨Z1040,Z4498,Z1040,Z1040⟩,⟨Z1844,Z5309,Z1844,Z1844⟩,⟨(R u48 Z2471 48),Z6755,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z495,Z3715,(R (R Z7501 u85 85) u89 89),Z495⟩,⟨(R u96 Z1229 96),Z4739,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2009,Z5868,Z2009,Z2009⟩,⟨Z2787,Z6873,Z2787,Z2787⟩⟩,⟨⟨Z647,Z3986,(R Z7668 u85 85),Z647⟩,⟨(R u96 Z1458 96),Z4936,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2177,Z6229,Z2177,Z2177⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7022,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z777,Z4242,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5152,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2329 101),(R Z6493 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3261,Z7163,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3534,Z7361,(R (R Z348 u67 67) u69 69)⟩,⟨Z1114,Z4562,Z1114,Z1114⟩,⟨Z1865,Z5463,Z1865,Z1865⟩,⟨(R u113 Z2517 113),Z6786,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3762,Z7551,(R (R Z536 u3 3) u9 9)⟩,⟨Z1309,Z4771,Z1309,Z1309⟩,⟨(R u48 Z2035 48),(R Z5988 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2834 u115 115),(R Z6921 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z678,Z4050,(R Z7699 u89 89),Z678⟩,⟨Z1488,Z4981,Z1488,Z1488⟩,⟨(R u123 Z2218 123),(R Z6302 u85 85),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3109,(R Z7070 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z920,Z4306,Z920,Z920⟩,⟨(R u32 Z1640 32),Z5194,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6565,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3427,Z7248,(R (R Z164 u2 2) u3 3)⟩,⟨Z995,Z4386,Z995,Z995⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5230,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2401,Z6714,Z2401,Z2401⟩⟩,⟨⟨Z389,Z3620,(R Z7427 u85 85),Z389⟩,⟨Z1155,Z4646,Z1155,Z1155⟩,⟨(R Z1948 u37 37),Z5724,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u113 Z2712 113),(R Z6819 u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z587,Z3832,Z7596,Z587⟩,⟨(R Z1383 u59 59),Z4900,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2083,Z6073,Z2083,Z2083⟩,⟨Z2879,Z6964,Z2879,Z2879⟩⟩,⟨⟨Z723,Z4130,Z7778,Z723⟩,⟨(R u32 Z1534 32),Z5065,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6381,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R (R Z7107 u85 85) u89 89),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z247,Z3462,Z7307,Z247⟩,⟨Z1025,Z4450,Z1025,Z1025⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5266,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),Z6739,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z471,Z3660,Z7460,Z471⟩,⟨(R Z1200 u85 85),Z4710,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1970,Z5800,Z1970,Z1970⟩,⟨Z2768,Z6844,Z2768,Z2768⟩⟩,⟨⟨Z618,Z3878,(R (R Z7638 u85 85) u89 89),Z618⟩,⟨(R u32 Z1430 32),Z4920,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2154,Z6145,Z2154,Z2154⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z6987 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z763,Z4194,Z763,Z763⟩,⟨(R u32 Z1575 32),Z5116,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,(R Z6453 u85 85),Z2292,Z2292⟩,⟨(R Z3232 u59 59),Z7133,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨Z308,Z3508,(R Z7339 u85 85),Z308⟩,⟨(R u5 Z1050 5),Z4514,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1848,Z5368,Z1848,Z1848⟩,⟨(R u112 Z2475 112),Z6763,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z504,Z3721,(R Z7506 u85 85),Z504⟩,⟨(R u96 Z1238 96),Z4750,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u101 Z2015 101),Z5879,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2807,Z6888,Z2807,Z2807⟩⟩,⟨⟨Z654,Z4002,(R Z7674 u85 85),Z654⟩,⟨Z1472,Z4955,Z1472,Z1472⟩,⟨(R u122 Z2181 122),(R Z6246 u85 85),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7042 u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,(R Z6510 u89 89),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7188,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z353,Z3563,Z7384,Z353⟩,⟨Z1134,Z4578,Z1134,Z1134⟩,⟨Z1869,Z5502,Z1869,Z1869⟩,⟨Z2646,(R Z6794 u85 85),Z2646,Z2646⟩⟩,⟨⟨Z542,Z3794,Z7560,Z542⟩,⟨(R Z1329 u58 58),Z4775,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2044 48),Z6012,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),(R Z6935 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z693,Z4066,(R Z7712 u89 89),Z693⟩,⟨Z1508,Z5007,Z1508,Z1508⟩,⟨(R u123 Z2225 123),(R Z6307 u89 89),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u57 Z3117 57),Z7081,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4322,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1645 96),Z5202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6600,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3433,Z7253,Z186⟩,⟨Z1005,Z4402,Z1005,Z1005⟩,⟨(R (R Z1759 u97 97) u114 114),Z5241,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2405 48),(R Z6719 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z401,Z3637,(R Z7433 u85 85),Z401⟩,⟨Z1164,Z4662,Z1164,Z1164⟩,⟨(R u101 Z1954 101),Z5743,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6824 u85 85),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩⟩,⟨⟨Z593,Z3860,Z7604,Z593⟩,⟨(R u123 Z1404 123),Z4906,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2110,Z6081,Z2110,Z2110⟩,⟨Z2888,(R (R Z6971 u85 85) u89 89),Z2888,Z2888⟩⟩,⟨⟨Z737,Z4146,Z7786,Z737⟩,⟨(R u96 Z1548 96),Z5069,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6398,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3181 u58 58),(R Z7112 u85 85),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨Z267,Z3467,Z7314,Z267⟩,⟨Z1030,Z4466,Z1030,Z1030⟩,⟨Z1821,Z5284,Z1821,Z1821⟩,⟨(R u112 Z2437 112),Z6744,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3677,Z7478,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1209 32),Z4726,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z5816,Z1996,Z1996⟩,⟨Z2775,Z6852,Z2775,Z2775⟩⟩,⟨⟨(R u5 Z626 5),Z3882,(R Z7645 u85 85),(R u5 Z626 5)⟩,⟨(R u96 Z1444 96),Z4924,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2165 122),Z6172,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 Z3031 123),Z7000,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z767,Z4210,Z767,Z767⟩,⟨(R u32 Z1579 32),Z5140,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R Z6466 u85 85),Z2314,Z2314⟩,⟨(R Z3236 u59 59),Z7141,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3514,(R Z7346 u89 89),(R u5 Z315 5)⟩,⟨Z1099,Z4530,Z1099,Z1099⟩,⟨Z1853,Z5385,Z1853,Z1853⟩,⟨(R u112 Z2479 112),(R Z6768 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z510 u66 66),Z3735,(R Z7515 u89 89),(R Z510 u66 66)⟩,⟨(R u96 Z1245 96),Z4757,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u101 Z2019 101),Z5955,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2816,Z6896,Z2816,Z2816⟩⟩,⟨⟨(R Z665 u69 69),Z4018,(R Z7684 u85 85),(R Z665 u69 69)⟩,⟨Z1479,Z4965,Z1479,Z1479⟩,⟨Z2193,Z6268,Z2193,Z2193⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7054,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4274,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1630 32),Z5177,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2337,(R Z6530 u89 89),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7197,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z366,Z3575,(R Z7399 u85 85),Z366⟩,⟨Z1140,Z4594,Z1140,Z1140⟩,⟨(R u101 Z1905 101),Z5583,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6800,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z550,Z3811,(R Z7571 u85 85),Z550⟩,⟨(R u122 Z1349 122),Z4780,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2050 48),Z6034,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2861,Z6942,Z2861,Z2861⟩⟩,⟨⟨Z702,Z4082,(R Z7719 u89 89),Z702⟩,⟨(R Z1516 u85 85),Z5017,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2230,Z6321,Z2230,Z2230⟩,⟨Z3133,Z7088,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4338,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5212,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6649,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R Z7231 u85 85),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3399,(R Z7238 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R (R Z986 u67 67) u115 115),Z4358,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u96 Z1654 96),Z5220,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6670,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z378,Z3613,(R Z7411 u85 85),Z378⟩,⟨(R Z1145 u85 85),Z4614,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),Z5652,(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2674,Z6808,Z2674,Z2674⟩⟩,⟨⟨(R Z562 u67 67),Z3823,(R Z7582 u89 89),(R Z562 u67 67)⟩,⟨(R Z1354 u89 89),Z4808,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2067 112),Z6045,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2867,Z6952,Z2867,Z2867⟩⟩,⟨⟨Z707,Z4102,Z7740,Z707⟩,⟨(R u32 Z1521 32),Z5057,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u123 Z2235 123),Z6349,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3151,(R Z7096 u89 89),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3451,Z7277,(R (R Z191 u66 66) u67 67)⟩,⟨Z1016,Z4422,Z1016,Z1016⟩,⟨Z1770,Z5259,Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z6730,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u65 Z437 65),Z3645,(R Z7439 u89 89),(R u65 Z437 65)⟩,⟨Z1191,Z4682,Z1191,Z1191⟩,⟨(R u101 Z1959 101),Z5752,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2754,(R Z6832 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z605,Z3866,Z7619,Z605⟩,⟨(R u32 Z1414 32),Z4913,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6115,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z6977 u85 85),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z745,Z4166,Z7833,Z745⟩,⟨(R u96 Z1559 96),Z5091,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6425,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u122 Z3191 122),(R Z7119 u89 89),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3496,Z7326,(R (R Z294 u66 66) u69 69)⟩,⟨Z1037,Z4486,Z1037,Z1037⟩,⟨Z1834,Z5304,Z1834,Z1834⟩,⟨(R u48 Z2464 48),(R Z6752 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z489,Z3703,Z7494,Z489⟩,⟨(R u32 Z1218 32),Z4736,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z2004 101),Z5862,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2783 u114 114),Z6868,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z634,Z3974,(R Z7655 u85 85),Z634⟩,⟨(R u96 Z1452 96),Z4932,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2171,Z6208,Z2171,Z2171⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7017,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z773,Z4230,Z773,Z773⟩,⟨(R u96 Z1600 96),Z5145,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u101 Z2326 101),(R Z6489 u85 85),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u123 Z3254 123),Z7157,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨Z336,Z3528,Z7353,Z336⟩,⟨Z1105,Z4550,Z1105,Z1105⟩,⟨Z1860,Z5421,Z1860,Z1860⟩,⟨(R u112 Z2484 112),(R Z6781 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z522,Z3759,Z7533,Z522⟩,⟨(R u57 Z1267 57),Z4768,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2028,Z5977,Z2028,Z2028⟩,⟨Z2828,(R Z6906 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z671,Z4038,(R Z7693 u89 89),Z671⟩,⟨Z1484,Z4974,Z1484,Z1484⟩,⟨(R Z2212 u59 59),Z6293,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3105,Z7061,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4294,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5186,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨Z3331,(R Z7204 u89 89),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3418,(R Z7243 u89 89),Z160⟩,⟨Z991,Z4374,Z991,Z991⟩,⟨(R u96 Z1658 96),Z5225,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6697,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z383,Z3617,(R (R Z7423 u85 85) u89 89),Z383⟩,⟨Z1149,Z4634,Z1149,Z1149⟩,⟨Z1943,Z5713,Z1943,Z1943⟩,⟨(R (R Z2678 u114 114) u115 115),Z6814,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z567,Z3829,Z7590,Z567⟩,⟨Z1371,Z4857,Z1371,Z1371⟩,⟨(R u112 Z2074 112),(R Z6060 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,Z6958,Z2873,Z2873⟩⟩,⟨⟨Z719,Z4118,Z7755,Z719⟩,⟨(R u32 Z1531 32),Z5062,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z6361,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u121 121),Z7101,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3456,Z7297,(R u5 (R u1 Z205 1) 5)⟩,⟨Z1021,Z4438,Z1021,Z1021⟩,⟨Z1796,Z5263,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6735,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3654,Z7452,(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),Z4698,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1967,Z5785,Z1967,Z1967⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6838 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z614,Z3875,(R (R Z7634 u85 85) u89 89),Z614⟩,⟨(R u32 Z1424 32),Z4917,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z6129,Z2141,Z2141⟩,⟨(R u122 Z2988 122),(R Z6983 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z749,Z4182,Z749,Z749⟩,⟨Z1572,Z5101,Z1572,Z1572⟩,⟨(R u112 Z2285 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,(R Z7124 u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3503,(R Z7334 u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1041,Z4502,Z1041,Z1041⟩,⟨Z1845,Z5312,Z1845,Z1845⟩,⟨(R u112 Z2472 112),Z6757,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z497,Z3716,(R Z7502 u85 85),Z497⟩,⟨(R u96 Z1232 96),Z4740,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z5870,Z2010,Z2010⟩,⟨Z2795,Z6880,Z2795,Z2795⟩⟩,⟨⟨Z648,Z3990,(R Z7669 u85 85),Z648⟩,⟨Z1463,Z4942,Z1463,Z1463⟩,⟨(R u122 Z2178 122),Z6230,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3052,Z7027,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4246,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5158,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2330 101),(R Z6494 u89 89),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3264,Z7169,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3536,Z7364,(R (R Z349 u67 67) u69 69)⟩,⟨Z1119,Z4566,Z1119,Z1119⟩,⟨Z1866,Z5464,Z1866,Z1866⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u121 121),Z6787,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3763,Z7552,(R (R Z538 u3 3) u9 9)⟩,⟨Z1312,Z4772,Z1312,Z1312⟩,⟨(R u48 Z2038 48),Z6004,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u115 115),Z6932,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z679,Z4054,(R Z7700 u89 89),Z679⟩,⟨Z1489,Z4996,Z1489,Z1489⟩,⟨Z2219,(R Z6304 u85 85),Z2219,Z2219⟩,⟨(R u57 Z3111 57),(R Z7071 u89 89),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z931 u114 114),Z4310,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1642 32),Z5197,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6568,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7216 u89 89),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3428,Z7250,(R (R Z165 u2 2) u3 3)⟩,⟨Z999,Z4390,Z999,Z999⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5236,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6716,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z391,Z3632,(R Z7428 u85 85),Z391⟩,⟨Z1160,Z4650,Z1160,Z1160⟩,⟨Z1950,Z5727,Z1950,Z1950⟩,⟨(R u113 (R u101 Z2713 101) 113),(R Z6820 u85 85),(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩⟩,⟨⟨Z588,Z3854,Z7598,Z588⟩,⟨Z1394,Z4903,Z1394,Z1394⟩,⟨Z2084,Z6074,Z2084,Z2084⟩,⟨Z2882,Z6965,Z2882,Z2882⟩⟩,⟨⟨Z724,Z4134,Z7781,Z724⟩,⟨(R u32 Z1535 32),Z5066,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6384,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R Z7108 u85 85),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z261,Z3463,(R Z7308 u85 85),Z261⟩,⟨Z1027,Z4454,Z1027,Z1027⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5267,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),Z6741,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z472,Z3672,Z7468,Z472⟩,⟨Z1201,Z4714,Z1201,Z1201⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨Z2769,Z6847,Z2769,Z2769⟩⟩,⟨⟨(R u5 Z620 5),Z3879,(R (R Z7639 u85 85) u89 89),(R u5 Z620 5)⟩,⟨(R u32 Z1431 32),Z4921,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u58 58),Z6152,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6991 u89 89),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z764,Z4198,Z764,Z764⟩,⟨(R u32 Z1576 32),Z5122,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R Z6454 u85 85),Z2295,Z2295⟩,⟨(R Z3233 u59 59),Z7136,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z309,Z3509,(R Z7342 u85 85),Z309⟩,⟨(R u5 Z1056 5),Z4518,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z1850,Z5378,Z1850,Z1850⟩,⟨(R u112 Z2476 112),Z6765,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z506 u66 66),Z3722,(R Z7508 u85 85),(R Z506 u66 66)⟩,⟨(R u96 Z1241 96),Z4751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u101 Z2016 101),Z5887,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6889 u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z656,Z4006,(R Z7677 u85 85),Z656⟩,⟨Z1475,Z4959,Z1475,Z1475⟩,⟨(R u122 Z2182 122),(R Z6248 u85 85),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3077 u59 59),Z7047,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4262,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5167,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2334,(R Z6512 u89 89),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7191 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z354,Z3564,Z7388,Z354⟩,⟨Z1137,Z4582,Z1137,Z1137⟩,⟨Z1870,Z5505,Z1870,Z1870⟩,⟨Z2647,(R Z6795 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z544,Z3795,(R (R Z7567 u85 85) u89 89),Z544⟩,⟨(R Z1330 u58 58),Z4777,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2045 48),Z6026,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z6936,Z2840,Z2840⟩⟩,⟨⟨Z694,Z4070,(R Z7713 u89 89),Z694⟩,⟨(R (R Z1513 u85 85) u89 89),Z5008,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2226,(R Z6308 u89 89),Z2226,Z2226⟩,⟨(R u57 Z3118 57),Z7082,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z936,Z4326,Z936,Z936⟩,⟨(R u96 Z1646 96),Z5203,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z6632,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3355,(R (R Z7227 u85 85) u89 89),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3434,Z7256,Z187⟩,⟨Z1010,Z4406,Z1010,Z1010⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5242,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2406 48),(R Z6720 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z403,Z3639,(R Z7434 u89 89),Z403⟩,⟨Z1167,Z4666,Z1167,Z1167⟩,⟨(R u101 Z1955 101),Z5744,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2734,(R Z6825 u85 85),Z2734,Z2734⟩⟩,⟨⟨Z594,Z3861,Z7613,Z594⟩,⟨(R u123 Z1405 123),Z4907,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2113,Z6084,Z2113,Z2113⟩,⟨Z2890,(R Z6972 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z738,Z4150,Z7819,Z738⟩,⟨(R u96 Z1549 96),Z5070,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6400,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R Z7113 u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z287,Z3488,Z7316,Z287⟩,⟨Z1031,Z4470,Z1031,Z1031⟩,⟨Z1822,Z5287,Z1822,Z1822⟩,⟨(R u48 Z2456 48),Z6747,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3680,Z7482,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1210 32),Z4730,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1997,Z5834,Z1997,Z1997⟩,⟨Z2776,Z6855,Z2776,Z2776⟩⟩,⟨⟨(R u5 Z627 5),Z3883,(R Z7648 u85 85),(R u5 Z627 5)⟩,⟨(R u96 Z1445 96),Z4926,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2166,(R Z6185 u85 85),Z2166,Z2166⟩,⟨(R u123 Z3032 123),Z7004,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z768,Z4214,Z768,Z768⟩,⟨(R u32 Z1580 32),Z5141,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2317 u37 37),(R Z6469 u85 85),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u123 Z3248 123),Z7144,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z3515,(R Z7347 u89 89),(R u5 Z316 5)⟩,⟨Z1100,Z4534,Z1100,Z1100⟩,⟨Z1854,Z5389,Z1854,Z1854⟩,⟨(R u112 Z2480 112),Z6769,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z511 u66 66),Z3737,(R Z7516 u89 89),(R Z511 u66 66)⟩,⟨(R u96 Z1247 96),Z4761,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2020,Z5956,Z2020,Z2020⟩,⟨Z2821,Z6897,Z2821,Z2821⟩⟩,⟨⟨(R Z666 u69 69),Z4022,(R Z7688 u89 89),(R Z666 u69 69)⟩,⟨Z1480,Z4968,Z1480,Z1480⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7055,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4278,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1631 32),Z5178,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u101 Z2338 101),(R Z6532 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7198,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z372,Z3589,(R Z7400 u89 89),Z372⟩,⟨Z1141,Z4598,Z1141,Z1141⟩,⟨(R u101 Z1911 101),Z5603,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6801,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z551,Z3813,(R Z7577 u85 85),Z551⟩,⟨Z1350,Z4782,Z1350,Z1350⟩,⟨(R u112 Z2058 112),Z6035,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2862,Z6945,Z2862,Z2862⟩⟩,⟨⟨Z703,Z4086,(R Z7722 u89 89),Z703⟩,⟨(R (R Z1517 u85 85) u89 89),Z5028,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u123 Z2231 123),Z6328,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3134,Z7089,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4342,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5213,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6650,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R Z7232 u85 85),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3412,(R Z7239 u89 89),Z141⟩,⟨(R (R Z988 u67 67) u115 115),Z4362,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u96 Z1655 96),Z5221,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6672,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z379,Z3614,(R Z7412 u89 89),Z379⟩,⟨(R Z1146 u85 85),Z4618,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R (R Z2675 u114 114) u115 115),Z6809,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z3826,(R Z7583 u89 89),(R Z563 u67 67)⟩,⟨Z1360,Z4811,Z1360,Z1360⟩,⟨(R u112 Z2070 112),(R Z6053 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2869,Z6953,Z2869,Z2869⟩⟩,⟨⟨Z715,Z4106,Z7750,Z715⟩,⟨(R u32 Z1522 32),Z5058,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,(R Z6353 u85 85),Z2237,Z2237⟩,⟨(R Z3152 u121 121),Z7097,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3452,Z7282,(R u5 (R u1 Z195 1) 5)⟩,⟨Z1017,Z4426,Z1017,Z1017⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5260,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z6731,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u65 Z441 65),Z3647,(R Z7440 u89 89),(R u65 Z441 65)⟩,⟨Z1193,Z4686,Z1193,Z1193⟩,⟨(R u101 Z1960 101),Z5757,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6833 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z606,Z3868,Z7623,Z606⟩,⟨(R u32 Z1418 32),Z4914,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6121 u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z6978 u85 85),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z746,Z4170,Z746,Z746⟩,⟨(R u96 Z1560 96),Z5097,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6433,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3193,(R Z7121 u89 89),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3498,Z7328,(R (R Z295 u66 66) u69 69)⟩,⟨Z1038,Z4490,Z1038,Z1038⟩,⟨Z1840,Z5305,Z1840,Z1840⟩,⟨(R u48 Z2467 48),(R Z6753 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z491,Z3708,Z7495,Z491⟩,⟨(R u32 Z1219 32),Z4737,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z2006 101),Z5864,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2785 u114 114),Z6869,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u5 Z638 5),Z3978,(R Z7659 u85 85),(R u5 Z638 5)⟩,⟨(R u96 Z1456 96),Z4933,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2172 122),Z6212,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7018,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z774,Z4234,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5146,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z6490 u85 85),Z2327,Z2327⟩,⟨(R u123 Z3255 123),Z7158,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨Z346,Z3531,Z7355,Z346⟩,⟨Z1107,Z4554,Z1107,Z1107⟩,⟨Z1863,Z5432,Z1863,Z1863⟩,⟨(R u112 Z2485 112),(R Z6782 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z531,Z3760,Z7534,Z531⟩,⟨(R (R Z1275 u9 9) u17 17),Z4769,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2030,(R Z5981 u85 85),Z2030,Z2030⟩,⟨Z2829,Z6911,Z2829,Z2829⟩⟩,⟨⟨Z676,Z4042,(R Z7696 u89 89),Z676⟩,⟨Z1485,Z4977,Z1485,Z1485⟩,⟨(R Z2214 u59 59),Z6294,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u57 Z3106 57),Z7064,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4298,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5189,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,Z6549,Z2348,Z2348⟩,⟨Z3333,Z7205,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3422,(R Z7244 u89 89),Z161⟩,⟨Z992,Z4378,Z992,Z992⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨(R u112 Z2390 112),Z6700,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z385,Z3618,(R Z7424 u85 85),Z385⟩,⟨Z1151,Z4638,Z1151,Z1151⟩,⟨(R Z1945 u37 37),Z5716,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R Z2680 u114 114),Z6817,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z573,Z3830,Z7591,Z573⟩,⟨Z1374,Z4858,Z1374,Z1374⟩,⟨(R u112 Z2076 112),Z6061,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2876,(R Z6959 u85 85),Z2876,Z2876⟩⟩,⟨⟨Z720,Z4122,Z7758,Z720⟩,⟨(R u32 Z1532 32),Z5063,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),Z6365,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u121 121),Z7103,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3458,Z7302,(R u5 (R u1 Z206 1) 5)⟩,⟨Z1023,Z4442,Z1023,Z1023⟩,⟨(R (R Z1812 u97 97) u115 115),Z5264,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2431 112),(R Z6736 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z455 u89 89),Z3656,Z7454,(R Z455 u89 89)⟩,⟨(R Z1197 u85 85),Z4702,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨Z2762,Z6841,Z2762,Z2762⟩⟩,⟨⟨Z616,Z3876,(R (R Z7636 u85 85) u89 89),Z616⟩,⟨(R u32 Z1425 32),Z4918,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,Z6133,Z2145,Z2145⟩,⟨(R u122 Z2991 122),(R Z6985 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z761,Z4186,Z761,Z761⟩,⟨(R u32 Z1573 32),Z5103,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R (R Z6451 u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,(R Z7127 u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3505,(R Z7336 u85 85),(R Z299 u66 66)⟩,⟨Z1044,Z4506,Z1044,Z1044⟩,⟨Z1846,Z5330,Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z6758,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z498,Z3718,(R Z7503 u85 85),Z498⟩,⟨(R u96 Z1235 96),Z4746,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2013,Z5871,Z2013,Z2013⟩,⟨Z2796,Z6886,Z2796,Z2796⟩⟩,⟨⟨Z650,Z3994,(R Z7672 u85 85),Z650⟩,⟨Z1466,Z4945,Z1466,Z1466⟩,⟨(R u122 Z2179 122),Z6236,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R (R Z3073 u58 58) u59 59),Z7030,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4250,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5160,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2331,(R Z6506 u89 89),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7176 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3555,Z7369,(R Z350 u69 69)⟩,⟨Z1121,Z4570,Z1121,Z1121⟩,⟨Z1867,Z5480,Z1867,Z1867⟩,⟨Z2628,Z6792,Z2628,Z2628⟩⟩,⟨⟨Z539,Z3764,Z7553,Z539⟩,⟨Z1313,Z4773,Z1313,Z1313⟩,⟨(R u48 Z2039 48),Z6005,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u115 115),Z6933,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z680,Z4058,(R Z7701 u89 89),Z680⟩,⟨Z1490,Z5002,Z1490,Z1490⟩,⟨(R u123 Z2223 123),(R Z6305 u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u57 Z3112 57),Z7075,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4314,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1643 96),Z5198,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6585,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7217,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3430,Z7251,Z184⟩,⟨Z1001,Z4394,Z1001,Z1001⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5237,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6717,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z392,Z3633,(R Z7429 u85 85),Z392⟩,⟨Z1161,Z4654,Z1161,Z1161⟩,⟨(R u101 Z1951 101),Z5733,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u113 Z2718 113),(R Z6822 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z590,Z3858,Z7599,Z590⟩,⟨(R u123 Z1395 123),Z4904,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,Z6966,Z2885,Z2885⟩⟩,⟨⟨Z735,Z4138,Z7782,Z735⟩,⟨(R u96 Z1546 96),Z5067,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6385,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3179 u58 58),(R Z7109 u85 85),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨Z262,Z3464,(R Z7309 u89 89),Z262⟩,⟨Z1028,Z4458,Z1028,Z1028⟩,⟨Z1818,Z5272,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6742,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z475,Z3674,Z7469,Z475⟩,⟨(R u32 Z1203 32),Z4718,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5813,Z1977,Z1977⟩,⟨Z2770,Z6849,Z2770,Z2770⟩⟩,⟨⟨Z621,Z3880,(R (R Z7642 u85 85) u89 89),Z621⟩,⟨(R u32 Z1432 32),Z4922,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u58 58),Z6153,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z6994,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z765,Z4202,Z765,Z765⟩,⟨(R u32 Z1577 32),Z5127,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,(R Z6457 u85 85),Z2305,Z2305⟩,⟨(R Z3234 u59 59),Z7138,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z310,Z3510,(R Z7343 u89 89),Z310⟩,⟨(R (R Z1064 u17 17) u53 53),Z4522,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1851,Z5381,Z1851,Z1851⟩,⟨(R u112 Z2477 112),Z6766,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z507 u66 66),Z3724,(R Z7511 u85 85),(R Z507 u66 66)⟩,⟨(R u96 Z1242 96),Z4753,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u101 Z2017 101),Z5934,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6890 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z657,Z4010,(R Z7678 u85 85),Z657⟩,⟨Z1476,Z4960,Z1476,Z1476⟩,⟨Z2184,(R Z6252 u89 89),Z2184,Z2184⟩,⟨(R Z3078 u58 58),Z7049,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4266,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5173,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u101 Z2335 101),(R Z6516 u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7192,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z357,Z3566,Z7391,Z357⟩,⟨Z1138,Z4586,Z1138,Z1138⟩,⟨(R u101 Z1899 101),Z5508,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2648,Z6796,Z2648,Z2648⟩⟩,⟨⟨Z545,Z3799,(R Z7568 u85 85),Z545⟩,⟨(R Z1333 u58 58),Z4778,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2047 48),Z6029,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,Z6939,Z2841,Z2841⟩⟩,⟨⟨Z695,Z4074,(R Z7714 u89 89),Z695⟩,⟨(R (R Z1514 u85 85) u89 89),Z5010,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u123 Z2227 123),Z6310,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3121,(R Z7083 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z941,Z4330,Z941,Z941⟩,⟨(R u96 Z1647 96),Z5206,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6633,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,(R Z7228 u85 85),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3436,Z7272,(R (R Z188 u66 66) u67 67)⟩,⟨Z1011,Z4410,Z1011,Z1011⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5247,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2407 48),Z6724,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z404,Z3641,(R Z7435 u89 89),Z404⟩,⟨Z1172,Z4670,Z1172,Z1172⟩,⟨(R u101 Z1956 101),Z5745,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2748,(R Z6828 u85 85),Z2748,Z2748⟩⟩,⟨⟨Z595,Z3862,Z7614,Z595⟩,⟨(R u123 Z1406 123),Z4908,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2116,Z6085,Z2116,Z2116⟩,⟨Z2891,(R Z6973 u85 85),Z2891,Z2891⟩⟩,⟨⟨Z739,Z4154,Z7822,Z739⟩,⟨(R u96 Z1556 96),Z5071,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R Z6401 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3184 u58 58),(R Z7114 u85 85),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z288,Z3489,(R Z7321 u89 89),Z288⟩,⟨Z1034,Z4474,Z1034,Z1034⟩,⟨Z1826,Z5293,Z1826,Z1826⟩,⟨(R u48 Z2458 48),Z6749,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3682,Z7485,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1212 32),Z4733,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1998 u37 37),Z5849,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2780,Z6863,Z2780,Z2780⟩⟩,⟨⟨Z628,Z3884,(R Z7651 u85 85),Z628⟩,⟨(R u96 Z1446 96),Z4927,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,(R Z6186 u85 85),Z2167,Z2167⟩,⟨(R u123 Z3035 123),Z7005,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z770,Z4218,Z770,Z770⟩,⟨(R u32 Z1581 32),Z5142,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,(R Z6472 u85 85),Z2318,Z2318⟩,⟨(R u123 Z3249 123),Z7152,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨Z320,Z3521,(R Z7348 u89 89),Z320⟩,⟨Z1101,Z4538,Z1101,Z1101⟩,⟨Z1856,Z5398,Z1856,Z1856⟩,⟨(R u112 Z2481 112),Z6770,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z512,Z3741,(R Z7517 u89 89),Z512⟩,⟨Z1250,Z4762,Z1250,Z1250⟩,⟨Z2021,Z5964,Z2021,Z2021⟩,⟨Z2822,Z6903,Z2822,Z2822⟩⟩,⟨⟨(R Z668 u69 69),Z4026,(R Z7690 u89 89),(R Z668 u69 69)⟩,⟨Z1481,Z4969,Z1481,Z1481⟩,⟨Z2202,Z6274,Z2202,Z2202⟩,⟨(R u123 Z3086 123),(R Z7056 u85 85),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4282,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1632 32),Z5183,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u101 Z2339 101),Z6533,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3322,Z7201,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z374,Z3591,Z7401,Z374⟩,⟨(R Z1142 u85 85),Z4602,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5611,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2671,Z6802,Z2671,Z2671⟩⟩,⟨⟨Z557,Z3816,(R Z7578 u89 89),Z557⟩,⟨(R u122 Z1351 122),Z4800,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2061 112),Z6040,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2864,(R Z6947 u85 85),Z2864,Z2864⟩⟩,⟨⟨Z704,Z4090,(R Z7726 u89 89),Z704⟩,⟨(R (R Z1518 u85 85) u89 89),Z5053,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u123 Z2232 123),Z6330,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3135,Z7090,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4346,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5215,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6651,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R Z7233 u85 85),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3413,(R Z7241 u89 89),Z158⟩,⟨Z989,Z4366,Z989,Z989⟩,⟨(R u96 Z1656 96),Z5222,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6686,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z380,Z3615,Z7419,Z380⟩,⟨Z1147,Z4622,Z1147,Z1147⟩,⟨Z1936,Z5709,Z1936,Z1936⟩,⟨(R (R Z2676 u114 114) u115 115),Z6812,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z3827,(R Z7584 u89 89),(R Z564 u67 67)⟩,⟨Z1362,Z4812,Z1362,Z1362⟩,⟨(R u112 Z2071 112),(R Z6054 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2870,Z6954,Z2870,Z2870⟩⟩,⟨⟨Z716,Z4110,Z7753,Z716⟩,⟨(R u32 Z1523 32),Z5059,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R Z6356 u85 85),Z2242,Z2242⟩,⟨(R Z3153 u121 121),Z7098,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3454,(R Z7295 u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1018,Z4430,Z1018,Z1018⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5261,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6732,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3649,(R Z7443 u89 89),(R u65 Z443 65)⟩,⟨Z1194,Z4690,Z1194,Z1194⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6834 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z612,Z3873,Z7629,Z612⟩,⟨(R u32 Z1419 32),Z4915,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6122 u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u122 Z2984 122),(R Z6981 u85 85),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z747,Z4174,Z747,Z747⟩,⟨(R u96 Z1561 96),Z5098,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3201 122),(R Z7122 u89 89),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3500,Z7331,(R (R Z296 u66 66) u69 69)⟩,⟨Z1039,Z4494,Z1039,Z1039⟩,⟨Z1843,Z5306,Z1843,Z1843⟩,⟨(R u48 Z2469 48),Z6754,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z492,Z3710,Z7497,Z492⟩,⟨(R u32 Z1221 32),Z4738,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u101 Z2007 101),Z5865,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2786 u114 114),Z6870,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z645,Z3982,(R Z7667 u85 85),Z645⟩,⟨(R u96 Z1457 96),Z4935,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2176 122),Z6216,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7021,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z775,Z4238,Z775,Z775⟩,⟨(R u96 Z1602 96),Z5147,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,(R Z6492 u85 85),Z2328,Z2328⟩,⟨(R u123 Z3256 123),Z7159,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3533,Z7356,(R (R Z347 u67 67) u69 69)⟩,⟨Z1108,Z4558,Z1108,Z1108⟩,⟨Z1864,Z5459,Z1864,Z1864⟩,⟨(R u112 Z2487 112),Z6784,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3761,Z7547,(R (R Z533 u3 3) u9 9)⟩,⟨Z1307,Z4770,Z1307,Z1307⟩,⟨(R u48 Z2032 48),(R Z5987 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,Z6912,Z2833,Z2833⟩⟩,⟨⟨Z677,Z4046,(R Z7698 u89 89),Z677⟩,⟨Z1486,Z4980,Z1486,Z1486⟩,⟨Z2217,(R Z6301 u85 85),Z2217,Z2217⟩,⟨Z3108,Z7069,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4302,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5192,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),Z6552,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7209,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3424,(R Z7247 u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨Z993,Z4382,Z993,Z993⟩,⟨Z1723,Z5228,Z1723,Z1723⟩,⟨Z2399,Z6713,Z2399,Z2399⟩⟩,⟨⟨Z386,Z3619,(R Z7425 u85 85),Z386⟩,⟨Z1154,Z4642,Z1154,Z1154⟩,⟨(R Z1946 u37 37),Z5720,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 Z2708 113),(R (R Z6818 u85 85) u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z574,Z3831,Z7593,Z574⟩,⟨Z1377,Z4875,Z1377,Z1377⟩,⟨Z2079,Z6065,Z2079,Z2079⟩,⟨Z2878,(R Z6960 u89 89),Z2878,Z2878⟩⟩,⟨⟨Z721,Z4126,Z7765,Z721⟩,⟨(R u32 Z1533 32),Z5064,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z6373,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,Z7106,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3460,Z7306,(R u5 (R u1 Z211 1) 5)⟩,⟨Z1024,Z4446,Z1024,Z1024⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5265,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2432 112),(R Z6737 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z459,Z3658,Z7455,Z459⟩,⟨(R Z1198 u85 85),Z4706,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨Z2764,Z6842,Z2764,Z2764⟩⟩,⟨⟨Z617,Z3877,(R (R Z7637 u85 85) u89 89),Z617⟩,⟨(R u32 Z1426 32),Z4919,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z6986 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z762,Z4190,Z762,Z762⟩,⟨(R u32 Z1574 32),Z5110,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3226,Z7130,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z300,Z3506,(R Z7338 u85 85),Z300⟩,⟨(R u5 Z1045 5),Z4510,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1847,Z5363,Z1847,Z1847⟩,⟨(R u112 Z2474 112),Z6760,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z501,Z3719,(R Z7505 u85 85),Z501⟩,⟨(R u96 Z1236 96),Z4749,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u101 Z2014 101),Z5872,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2797,Z6887,Z2797,Z2797⟩⟩,⟨⟨Z651,Z3998,(R Z7673 u85 85),Z651⟩,⟨Z1471,Z4952,Z1471,Z1471⟩,⟨Z2180,(R Z6245 u85 85),Z2180,Z2180⟩,⟨(R (R Z3074 u58 58) u59 59),(R Z7041 u85 85),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4254,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5163,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u101 Z2332 101),(R Z6508 u89 89),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7177 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3560,Z7382,(R (R Z352 u67 67) u69 69)⟩,⟨Z1133,Z4574,Z1133,Z1133⟩,⟨Z1868,Z5493,Z1868,Z1868⟩,⟨Z2645,Z6793,Z2645,Z2645⟩⟩,⟨⟨Z541,Z3793,Z7557,Z541⟩,⟨Z1315,Z4774,Z1315,Z1315⟩,⟨(R u48 Z2041 48),Z6008,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),(R Z6934 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z692,Z4062,(R Z7704 u89 89),Z692⟩,⟨Z1502,Z5004,Z1502,Z1502⟩,⟨Z2224,(R Z6306 u89 89),Z2224,Z2224⟩,⟨Z3115,Z7078,Z3115,Z3115⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4318,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1644 96),Z5200,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6597,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3432,Z7252,Z185⟩,⟨Z1003,Z4398,Z1003,Z1003⟩,⟨Z1749,Z5239,Z1749,Z1749⟩,⟨(R u48 Z2404 48),Z6718,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z398,Z3635,(R Z7430 u85 85),Z398⟩,⟨Z1163,Z4658,Z1163,Z1163⟩,⟨(R u101 Z1953 101),Z5738,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R u113 (R u101 Z2719 101) 113),(R Z6823 u85 85),(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩⟩,⟨⟨Z591,Z3859,Z7601,Z591⟩,⟨(R u123 Z1396 123),Z4905,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6080,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2887,Z6967,Z2887,Z2887⟩⟩,⟨⟨Z736,Z4142,Z7783,Z736⟩,⟨(R u96 Z1547 96),Z5068,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6397,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3180 u58 58),(R Z7111 u85 85),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨Z263,Z3465,Z7311,Z263⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨Z1820,Z5280,Z1820,Z1820⟩,⟨(R u112 Z2436 112),Z6743,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z478,Z3675,Z7473,Z478⟩,⟨(R u32 Z1206 32),Z4722,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1994,Z5815,Z1994,Z1994⟩,⟨Z2774,Z6850,Z2774,Z2774⟩⟩,⟨⟨Z622,Z3881,(R Z7643 u85 85),Z622⟩,⟨(R u96 Z1440 96),Z4923,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6166,Z2164,Z2164⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6996,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z766,Z4206,Z766,Z766⟩,⟨(R u32 Z1578 32),Z5133,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,(R Z6465 u85 85),Z2311,Z2311⟩,⟨Z3235,Z7139,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z3512,(R Z7344 u89 89),(R u5 Z314 5)⟩,⟨Z1095,Z4526,Z1095,Z1095⟩,⟨Z1852,Z5383,Z1852,Z1852⟩,⟨(R u112 Z2478 112),(R Z6767 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z509 u66 66),Z3733,(R Z7513 u89 89),(R Z509 u66 66)⟩,⟨(R u96 Z1244 96),Z4754,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u101 Z2018 101),Z5951,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6894,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z660,Z4014,(R Z7681 u85 85),Z660⟩,⟨Z1477,Z4961,Z1477,Z1477⟩,⟨Z2189,Z6253,Z2189,Z2189⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7053,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4270,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5176,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u101 Z2336 101),(R Z6520 u89 89),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7193,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z360,Z3572,Z7394,Z360⟩,⟨Z1139,Z4590,Z1139,Z1139⟩,⟨(R u101 Z1900 101),Z5537,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6797,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z548,Z3800,(R Z7569 u85 85),Z548⟩,⟨(R u122 Z1348 122),Z4779,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2048 48),Z6030,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2853,Z6941,Z2853,Z2853⟩⟩,⟨⟨Z697,Z4078,(R Z7717 u89 89),Z697⟩,⟨(R Z1515 u89 89),Z5011,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u123 Z2229 123),Z6314,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u57 Z3124 57),(R Z7084 u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4334,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1648 96),Z5211,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6636,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,(R Z7229 u85 85),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3437,Z7273,(R (R Z189 u66 66) u67 67)⟩,⟨Z1014,Z4414,Z1014,Z1014⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5253,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2408 48),Z6725,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z405,Z3642,(R Z7437 u89 89),Z405⟩,⟨Z1180,Z4674,Z1180,Z1180⟩,⟨(R u101 Z1957 101),Z5746,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2749,(R Z6829 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z599,Z3863,Z7617,Z599⟩,⟨(R Z1407 u89 89),Z4910,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6109,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2892,(R Z6975 u85 85),Z2892,Z2892⟩⟩,⟨⟨Z740,Z4158,Z7826,Z740⟩,⟨(R u96 Z1557 96),Z5072,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R Z6402 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3189 122),(R Z7117 u85 85),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨Z289,Z3491,Z7323,Z289⟩,⟨Z1035,Z4478,Z1035,Z1035⟩,⟨Z1828,Z5298,Z1828,Z1828⟩,⟨(R u48 Z2460 48),Z6750,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z486,Z3683,(R Z7490 u89 89),Z486⟩,⟨(R u32 Z1215 32),Z4734,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u37 37),Z5852,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2781 u114 114),Z6864,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u5 Z632 5),Z3885,(R Z7653 u85 85),(R u5 Z632 5)⟩,⟨(R u96 Z1450 96),Z4928,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2168 122),(R Z6188 u85 85),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 Z3044 123),Z7008,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z771,Z4222,Z771,Z771⟩,⟨(R u32 Z1582 32),Z5143,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2319 u37 37),(R Z6474 u85 85),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u123 Z3250 123),Z7153,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨Z334,Z3524,(R Z7349 u89 89),Z334⟩,⟨Z1102,Z4542,Z1102,Z1102⟩,⟨Z1857,Z5414,Z1857,Z1857⟩,⟨(R u112 Z2482 112),Z6773,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z518,Z3756,(R Z7521 u89 89),Z518⟩,⟨Z1255,Z4763,Z1255,Z1255⟩,⟨Z2022,Z5970,Z2022,Z2022⟩,⟨Z2823,Z6904,Z2823,Z2823⟩⟩,⟨⟨(R Z669 u69 69),Z4030,(R Z7691 u89 89),(R Z669 u69 69)⟩,⟨Z1482,Z4971,Z1482,Z1482⟩,⟨Z2204,Z6276,Z2204,Z2204⟩,⟨(R u122 Z3092 122),(R Z7057 u89 89),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z883,Z4286,Z883,Z883⟩,⟨(R u32 Z1633 32),Z5184,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2340,Z6541,Z2340,Z2340⟩,⟨Z3324,Z7202,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z375,Z3595,Z7406,Z375⟩,⟨(R Z1143 u85 85),Z4606,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z5624,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2672,Z6805,Z2672,Z2672⟩⟩,⟨⟨(R Z559 u67 67),Z3820,(R Z7579 u89 89),(R Z559 u67 67)⟩,⟨(R u122 Z1352 122),Z4802,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2064 112),Z6042,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,(R Z6948 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z705,Z4094,(R Z7729 u89 89),Z705⟩,⟨Z1519,Z5055,Z1519,Z1519⟩,⟨Z2233,Z6346,Z2233,Z2233⟩,⟨Z3141,Z7091,Z3141,Z3141⟩⟩,⟨⟨Z967,Z4350,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5216,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6652,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7234 u85 85),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42845 ok42845)
