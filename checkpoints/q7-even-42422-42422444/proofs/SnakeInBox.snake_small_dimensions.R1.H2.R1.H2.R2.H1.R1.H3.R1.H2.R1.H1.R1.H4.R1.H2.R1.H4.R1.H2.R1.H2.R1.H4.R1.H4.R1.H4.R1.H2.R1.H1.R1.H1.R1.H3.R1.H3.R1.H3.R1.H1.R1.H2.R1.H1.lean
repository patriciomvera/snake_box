import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38311 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3490073) (lf 891789696731332620) (lf 1138821)) (node (lf 97318390243469) (lf 7526974227183351070744) (lf 1108000964973576242) (lf 97318390243469)) (node (lf 42336231399437) (lf 7822230229749414133804) (lf 42336231399437) (lf 42336231399437)) (node (lf 1827037) (lf 1157506477490077708) (lf 1827037) (lf 1827037))) (node (node (lf 87420906365067) (lf 3490121) (lf 6051225691885624573972) (lf 87420906365067)) (node (lf 1499191) (lf 9298086838244058185752) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 9371900848231422787630) (lf 16174948559) (lf 16174948559)) (node (lf 131957436039342) (lf 1157536165243994138) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14429659283) (lf 3252619) (lf 115459056353306) (lf 14429659283)) (node (lf 12684992669) (lf 8043600157037493141532) (lf 12684992669) (lf 12684992669)) (node (lf 119311441748167) (lf 8043699250522946633782) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822262) (lf 1157560357318737988) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8117414157133615939732) (lf 918841538581725238) (lf 13556596786) (lf 8117414157133615939732)) (node (lf 117111478853765) (lf 8855419026968287068190) (lf 117111478853765) (lf 117111478853765)) (node (lf 120410684874907) (lf 8043744299713359953998) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 11006148616) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 581647) (lf 3490079) (lf 9002677718788222386190) (lf 581647)) (node (lf 16040452239) (lf 7822176175558769311768) (lf 8560235113882099269700) (lf 16040452239)) (node (lf 13758931085) (lf 8043618180232095678508) (lf 13758931085) (lf 13758931085)) (node (lf 1990851) (lf 725164211931660302) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 3227987) (lf 111060607123476) (lf 26939175854093)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 133605361361107) (lf 9297978767246163886132) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 1157559255659610148) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028833030774804) (lf 3391869) (lf 7748515301152875118618) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 9371864809538799108124) (lf 12819325087) (lf 12819325087)) (node (lf 1777753) (lf 9298059835337991585850) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 1157552661676752978) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122608365592731) (lf 1135026965952036954) (lf 115462009143366) (lf 122608365592731)) (node (lf 117661167575234) (lf 9150368779262130241576) (lf 117661167575234) (lf 117661167575234)) (node (lf 6241820701) (lf 9372062998708729348180) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 108856349179912) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 24740957921293) (lf 3506479) (lf 130851414065166) (lf 24740957921293)) (node (lf 11879686289) (lf 7379508360984463310872) (lf 8781695125257353756746) (lf 11879686289)) (node (lf 131405666967755) (lf 8043735273822407524396) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355549880520) (lf 1157560353694859278) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 10403094675) (lf 3440993) (lf 7453367392674450538516) (lf 10403094675)) (node (lf 67624059232283) (lf 6862945485923151052828) (lf 67624059232283) (lf 67624059232283)) (node (lf 102762089264516544363790356) (lf 7896134304032744914996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 17248698450) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 11006263332) (lf 102815008792731)) (node (lf 1056825) (lf 6862945487022662680606) (lf 1056825) (lf 1056825)) (node (lf 16711885013) (lf 9371927876426256826426) (lf 16711885013) (lf 16711885013)) (node (lf 67627146502203) (lf 76969169485832) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 160531650773029) (lf 7822131135164449013776) (lf 137453047332946) (lf 160531650773029)) (node (lf 114912455614661) (lf 9150422822457658785832) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376087631) (lf 134151224172660) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 1071965570347876360) (lf 2105585) (lf 2105585)))) (node (node (node (lf 95118293049477) (lf 3375425) (lf 9224254820455253835790) (lf 95118293049477)) (node (lf 33538661720085) (lf 7527109335172172431384) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 9150395804158429397038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16913105068) (lf 1044923634168954900) (lf 16913105068) (lf 16913105068))) (node (node (lf 86321931657349) (lf 3244399) (lf 9224317874148572020756) (lf 86321931657349)) (node (lf 4094124077) (lf 6862972507520915324956) (lf 4094124077) (lf 4094124077)) (node (lf 134705007206549) (lf 9372080995515052818484) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440148023) (lf 141302814277682) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 7748515306650433257508) (lf 1286173)) (node (lf 2105521) (lf 7379535385880762466334) (lf 2105521) (lf 2105521)) (node (lf 104575551798932480008470554) (lf 9298122893429356281928) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052310303523002) (lf 9932275720) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1384489) (lf 9371783738148436525072) (lf 1107993268392067122) (lf 1384489)) (node (lf 1486237360290627659) (lf 8043735271623384268840) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114587343) (lf 107762944606216) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 7453124193896525578252) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3293467) (lf 7453376395475658784780) (lf 1597579)) (node (lf 12684992677) (lf 8043483061248158040088) (lf 7453376426261984362564) (lf 12684992677)) (node (lf 12249052440094493409292) (lf 9150395803058917769260) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1826977) (lf 9395511308) (lf 1826977) (lf 1826977))) (node (node (lf 113811198713999) (lf 3244363) (lf 7305604288900155785236) (lf 113811198713999)) (node (lf 1515703) (lf 9298113859841822457880) (lf 1515703) (lf 1515703)) (node (lf 14027432081) (lf 9371927869829187059758) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 1098966830100152346) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224787) (lf 3408249) (lf 135250265948186) (lf 12282224787)) (node (lf 4228341815) (lf 7600896313666168111132) (lf 4228341815) (lf 4228341815)) (node (lf 14564384967) (lf 9371900852629469298742) (lf 14564384967) (lf 14564384967)) (node (lf 2039929) (lf 945864778902454305) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 981891933633462330) (lf 16375513138) (lf 34636696870927)) (node (lf 918844288368394372) (lf 9372026940224896368670) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8191345281055680184474) (lf 9371927887421373104206) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243729007) (lf 1071946878649925640) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 7305604285601620901902) (lf 40133852274697)) (node (lf 3288719377) (lf 6715389545532692463640) (lf 9002920943954426413126) (lf 3288719377)) (node (lf 52232104534087) (lf 7822320301741961707564) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528037642281) (lf 10805690382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 3391829) (lf 134150351650836) (lf 26939175837705)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 8043744303020015894674) (lf 7896044232040197341236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 1318962) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563877013) (lf 3506557) (lf 9224254827052323602458) (lf 14563877013)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 5973401625) (lf 9371864826031473524794) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 1126015366369067090) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104910) (lf 5756068777307456864272) (lf 135253218738246) (lf 8191210140627843104910)) (node (lf 48933166964805) (lf 7896017203845363302440) (lf 48933166964805) (lf 48933166964805)) (node (lf 14832853205) (lf 9372081014206750490710) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099734106302) (lf 130849266089992) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1207006483456327693) (lf 3309875) (lf 882783596854001678) (lf 1207006483456327693)) (node (lf 16174686353) (lf 8043591147639215128600) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 8043744281021662281772) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117024664621220008) (lf 9932382228) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14161240211) (lf 3539297) (lf 9224254823753788719124) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 8043537106642709839900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704738771155) (lf 7896161325630509187124) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 15973228654) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558603) (lf 918841536836894748) (lf 115459727441956) (lf 102814874558603)) (node (lf 1564857) (lf 6862963501421172195358) (lf 1564857) (lf 1564857)) (node (lf 16711884953) (lf 9372062984415078187066) (lf 16711884953) (lf 16711884953)) (node (lf 13946306040904549089338) (lf 666610811518697480) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 95119098552453) (lf 6862963493724590800912) (lf 137454523727976) (lf 95119098552453)) (node (lf 128107668906183) (lf 7822320299542938452008) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523604055) (lf 141296639508488) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1098989367538040840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 6346382602072256233604) (lf 3506497) (lf 8781541969884674048014) (lf 6346382602072256233604)) (node (lf 93091568025198314593337364) (lf 9297996766251510611992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 9371783754641110941742) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574767) (lf 1098966829697499156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 3375473) (lf 738675004639838234) (lf 117110136316053)) (node (lf 4094074909) (lf 6862999529118679597084) (lf 4094074909) (lf 4094074909)) (node (lf 9003002018649834406036) (lf 7896044233139708969014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1684412239320891446) (lf 891820483057057825) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 8560181053094384680996) (lf 33537051025421)) (node (lf 1630403) (lf 7896044219945569435678) (lf 1630403) (lf 1630403)) (node (lf 138003542139091) (lf 9371927884122838220872) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619388) (lf 1098959680723648520) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10920940896786848227336) (lf 8043735258429244735504) (lf 1044943972181000242) (lf 10920940896786848227336)) (node (lf 120410416455883) (lf 9298140890235679752232) (lf 120410416455883) (lf 120410416455883)) (node (lf 778329) (lf 141302814277640) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 9002704739286475030540) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11074117765) (lf 3440925) (lf 9076689873965052117004) (lf 11074117765)) (node (lf 1433647) (lf 6641539518842936737816) (lf 9002902928456405270596) (lf 1433647)) (node (lf 13758980293) (lf 7527091331768779194412) (lf 13758980293) (lf 13758980293)) (node (lf 1810593) (lf 1157552656979132428) (lf 1810593) (lf 1810593))) (node (node (lf 113811198828687) (lf 3391821) (lf 7231862348601457147924) (lf 113811198828687)) (node (lf 16577454263) (lf 9371909843336049639448) (lf 16577454263) (lf 16577454263)) (node (lf 1728595) (lf 9298276001523035996206) (lf 1728595) (lf 1728595)) (node (lf 13577380161131920359472) (lf 17248321572) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 100066162573458) (lf 3506553) (lf 909811792090644506) (lf 100066162573458)) (node (lf 4228309039) (lf 9150422815860589019164) (lf 4228309039) (lf 4228309039)) (node (lf 135804116164807) (lf 9371927874227233570870) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 1157559257941311558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551960982613844549658) (lf 1135017070347386952) (lf 111063828348996) (lf 10551960982613844549658)) (node (lf 47834058006599) (lf 7527046293573482151976) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224371956382669815962) (lf 9372062995410194464846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186634747998) (lf 13556596744) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9597722763) (lf 3506473) (lf 90169483231246) (lf 9597722763)) (node (lf 3288670225) (lf 7895981166252251250712) (lf 9002956972751445442630) (lf 3288670225)) (node (lf 61028197556239) (lf 9150485875051465343020) (lf 61028197556239) (lf 61028197556239)) (node (lf 1621361844068098088) (lf 1157533965415399438) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849072136) (lf 3539285) (lf 891794094777843732) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 7895918118056491204636) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 7822320306140008218676) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 13288128545) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673631771) (lf 3408255) (lf 8781541976481743814682) (lf 32437673631771)) (node (lf 9371806279240076607646) (lf 9371909845535072895004) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8120901705) (lf 8043735281518988918842) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 1157560359734657128) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 9150269686876188377104) (lf 130855440597066) (lf 270361)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832804045) (lf 9372063002007264231514) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 891820483057057800) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112709673787531) (lf 3359031) (lf 1044913185855258638) (lf 112709673787531)) (node (lf 168229171789875) (lf 7379517368183718068248) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439694991) (lf 9298140892434703007788) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980517069) (lf 882786895388745748) (lf 16980517069) (lf 16980517069))) (node (node (lf 46732801155093) (lf 3260771) (lf 7748542319452104507412) (lf 46732801155093)) (node (lf 104466222637210) (lf 6862963500321660567580) (lf 104466222637210) (lf 104466222637210)) (node (lf 134704470319301) (lf 8043744285419708792884) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 17248977012) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120409073901723) (lf 981891931620196380) (lf 135250937036836) (lf 120409073901723)) (node (lf 1548473) (lf 7822203200455068467230) (lf 1548473) (lf 1548473)) (node (lf 67626341195859) (lf 9371873840927309676616) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067229371) (lf 891790796242665480) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 94569275629700) (lf 8043555114444149587984) (lf 135256305746036) (lf 94569275629700)) (node (lf 972891882211819716) (lf 7600977385056530694184) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523603999) (lf 141296773742600) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1126015363751493640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7527046286980775231620) (lf 3195205) (lf 8560199055398266290190) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 7896107267041817853976) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 9371846805035894243374) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666798638) (lf 1125988427461771284) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 8781388854094412939290) (lf 6641530511650192507012)) (node (lf 8389107741) (lf 7896017197248293535772) (lf 8389107741) (lf 8389107741)) (node (lf 1761367) (lf 7822320307239519846454) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 945863679390810145) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736280076) (lf 918841537910636588) (lf 9002920925262728740900) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 9297996769550045495326) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003542139035) (lf 9372081006510169096264) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599029) (lf 84665750994952) (lf 16980599029) (lf 16980599029))) (node (node (lf 15637749925) (lf 9372026932528314974224) (lf 1126008766681628722) (lf 15637749925)) (node (lf 981897982156300482) (lf 9372080988917983051816) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 761937) (lf 141303619682312) (lf 761937) (lf 761937)) (node (lf 3227925) (lf 108861046964236) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 13221798021) (lf 3359007) (lf 7453151216593801478158) (lf 13221798021)) (node (lf 11879702671) (lf 6346436649659320827928) (lf 8781560013969997512772) (lf 11879702671)) (node (lf 14027432133) (lf 9371765739143089799212) (lf 14027432133) (lf 14027432133)) (node (lf 2105553) (lf 1157560353560641548) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354318991) (lf 3359055) (lf 9002749779680795328532) (lf 927837191354318991)) (node (lf 3825655849) (lf 9372062965723380514840) (lf 3825655849) (lf 3825655849)) (node (lf 185823505596499) (lf 7379517383576880857140) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175145169) (lf 1157532867380150308) (lf 16175145169) (lf 16175145169))) (node (node (lf 117659959279762) (lf 3244411) (lf 1098962979258777626) (lf 117659959279762)) (node (lf 8523341871) (lf 9371846795140289593372) (lf 8523341871) (lf 8523341871)) (node (lf 14967038151) (lf 7896107285733515526202) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554777) (lf 1157552661139882058) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12819095707) (lf 1135020368882270286) (lf 134153572876356) (lf 12819095707)) (node (lf 1468220762757857351) (lf 9371720700947792756776) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369947) (lf 9371909876321398472788) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 16375513096) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13624270987) (lf 3506477) (lf 108861181181966) (lf 13624270987)) (node (lf 11879702697) (lf 8043564126041450856472) (lf 9224416980828165046342) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 8043699245025388494892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803273) (lf 1157552657113350158) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850316) (lf 3391835) (lf 1071938082557018132) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9297870667660967264284) (lf 12416524441) (lf 12416524441)) (node (lf 46734814781461) (lf 9371846808334429126708) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407239156768820) (lf 13557309514) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1270064574955225115) (lf 3539327) (lf 8560199061995336056858) (lf 1270064574955225115)) (node (lf 499769) (lf 9371927859933582409756) (lf 499769) (lf 499769)) (node (lf 14564384969) (lf 9371909862027747311674) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 1108019659557224564) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 7822122127965194256400) (lf 127557442535506) (lf 1319065)) (node (lf 99135754527527676485877828) (lf 9371765736944066543656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14832738461) (lf 9372081032898448162936) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 1107993268392067080) (lf 1056881) (lf 1056881)))) (node (node (node (lf 86321394720901) (lf 3522871) (lf 7748515294555805351950) (lf 86321394720901)) (node (lf 33538661834789) (lf 7896026202248525037592) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532684431) (lf 9372080991117006307372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16913400012) (lf 1157536164841340948) (lf 16913400012) (lf 16913400012))) (node (node (lf 1243039680132481045) (lf 3211625) (lf 9224281845351552991252) (lf 1243039680132481045)) (node (lf 137451571470490) (lf 7895981168451274506268) (lf 137451571470490) (lf 137451571470490)) (node (lf 119311307415701) (lf 9298140896832749518900) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135043461982617780) (lf 16778215457) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8043618172539944263826) (lf 918841536971112478) (lf 945846087204618276) (lf 8043618172539944263826)) (node (lf 1515697) (lf 8043591150937750011934) (lf 1515697) (lf 1515697)) (node (lf 67626072694859) (lf 9150539933640156676168) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663513274) (lf 1071934784021839880) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12215238824) (lf 8043591143241168617488) (lf 909834881834975282) (lf 12215238824)) (node (lf 1044953874766045380) (lf 9371864816135868874792) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 14967070879) (lf 141297579147272) (lf 14967070879) (lf 14967070879)) (node (lf 3227913) (lf 1099009158747635720) (lf 3227913) (lf 3227913)))) (node (node (node (lf 25840603766799) (lf 3211591) (lf 9002956941965119864846) (lf 25840603766799)) (node (lf 846777897163456660) (lf 7600977376260437671960) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436416017) (lf 7896161322331974303790) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 17248239642) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7822230220957683957892) (lf 3277173) (lf 10335174682) (lf 7822230220957683957892)) (node (lf 16980091067) (lf 6863008536317934354460) (lf 16980091067) (lf 16980091067)) (node (lf 103367511432038939215151174) (lf 9371846809433940754486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 1098986069003108385) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572230805) (lf 900827139937992756) (lf 9076743930354720194596) (lf 121506572230805)) (node (lf 178126521434181) (lf 8043708244528061857822) (lf 178126521434181) (lf 178126521434181)) (node (lf 138003676356811) (lf 8043744298613848326220) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980598973) (lf 1071941381091704840) (lf 16980598973) (lf 16980598973))) (node (node (lf 1417261) (lf 6198808653873847435288) (lf 1098989367538040882) (lf 1417261)) (node (lf 981897982089117834) (lf 6862999537914772619308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1056857) (lf 141304022384648) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 130851279847436) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 945832893065084940) (lf 1204357)) (node (lf 11879686309) (lf 7600761203478323494936) (lf 1126015363751493682) (lf 11879686309)) (node (lf 12249052440094493458500) (lf 7896017206044386557996) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1827033) (lf 1157509776025010188) (lf 1827033) (lf 1827033))) (node (node (lf 96216999387275) (lf 3539273) (lf 84672327663636) (lf 96216999387275)) (node (lf 65425170161715) (lf 9371873814539030609944) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448465) (lf 9298122879135705120814) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788145326) (lf 1157540563290570778) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12282224793) (lf 3277175) (lf 127553684439066) (lf 12282224793)) (node (lf 16980091053) (lf 9371765730346996776988) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415315) (lf 9371864823832450269238) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117028513516011702) (lf 1157562556342026308) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8117414157133615939724) (lf 1144021519950659638) (lf 14093533234) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 9150566932148176764958) (lf 117111747289221) (lf 117111747289221)) (node (lf 138003407855771) (lf 8855401038958056620110) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980353213) (lf 882795691481792520) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1677860873) (lf 3522847) (lf 9076464695083194810382) (lf 1677860873)) (node (lf 1071961176731410574) (lf 7895963151853741735960) (lf 9224317900536851087428) (lf 1071961176731410574)) (node (lf 14832738445) (lf 8855274919476792344620) (lf 14832738445) (lf 14832738445)) (node (lf 1982658) (lf 1157509776159227918) (lf 1982658) (lf 1982658))) (node (node (lf 44531361898509) (lf 3277139) (lf 115458653700116) (lf 44531361898509)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 120410819158163) (lf 9371765743541136310324) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 1107975676205760545) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028833030774792) (lf 3416479) (lf 8560172040397571784730) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 8043708243428550230044) (lf 17114325179) (lf 17114325179)) (node (lf 5973401685) (lf 9371846811632964010042) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 1098993765584617505) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12819095695) (lf 1144034165206794330) (lf 127556637229126) (lf 12819095695)) (node (lf 117661570228418) (lf 7379508369780556333096) (lf 117661570228418) (lf 117661570228418)) (node (lf 8389369933) (lf 9372081013107238862932) (lf 8389369933) (lf 8389369933)) (node (lf 140204578693311) (lf 111055640870920) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 42333143965709) (lf 3162419) (lf 134149948997646) (lf 42333143965709)) (node (lf 16174686381) (lf 7527082313574408159256) (lf 9224416987425234813010) (lf 16174686381)) (node (lf 114912858300559) (lf 8855392013067104190508) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355549880488) (lf 1157562552718147598) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 14161191059) (lf 3473761) (lf 8560172037099036901396) (lf 14161191059)) (node (lf 67624193450035) (lf 7527028272577902870556) (lf 67624193450035) (lf 67624193450035)) (node (lf 102762974726248130400632852) (lf 8855364995867386429492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 15570108449) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120407194837147) (lf 878296495806578716) (lf 107763145932836) (lf 120407194837147)) (node (lf 1056817) (lf 8043537107742221467678) (lf 1056817) (lf 1056817)) (node (lf 14564368537) (lf 9298239979323086733370) (lf 14564368537) (lf 14564368537)) (node (lf 13946306041455445885018) (lf 891789696731021320) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 160532187643941) (lf 8043492064049366286352) (lf 130857453863016) (lf 160532187643941)) (node (lf 119310502125765) (lf 9297996775047603634216) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604059) (lf 137449759055994) (lf 8523604059) (lf 8523604059)) (node (lf 3187075) (lf 1098987168514752520) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112710479093893) (lf 3408193) (lf 7453376396575170412558) (lf 112710479093893)) (node (lf 64324987297813) (lf 7822257240352062128152) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125265038) (lf 9297969756748374245422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1157552657516003348) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 3260783) (lf 9003056024455457079316) (lf 99516339658901)) (node (lf 4094124061) (lf 8043564128240474112028) (lf 4094124061) (lf 4094124061)) (node (lf 134704470204565) (lf 7379535399074901999670) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 141303619682354) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944730714125) (lf 878300894658461736) (lf 9002893903664964468772) (lf 15944730714125)) (node (lf 2105505) (lf 7527109338470707314718) (lf 2105505) (lf 2105505)) (node (lf 104576584825608357357961242) (lf 9371909869724328706120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 882786895388639240) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128485) (lf 8043681215233716191248) (lf 1126007667169984562) (lf 57727649128485)) (node (lf 1486246156383649867) (lf 9371900844932887904296) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 14966972575) (lf 141300398063624) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 81373255860236) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597587) (lf 3326235) (lf 7748524300655548481548) (lf 1597587)) (node (lf 11611185293) (lf 9150287705672744402968) (lf 7748524331441874059332) (lf 11611185293)) (node (lf 114912724082885) (lf 9297969755648862617644) (lf 114912724082885) (lf 114912724082885)) (node (lf 1810649) (lf 10805673996) (lf 1810649) (lf 1810649))) (node (node (lf 96217938911371) (lf 3260747) (lf 9002704743684521541652) (lf 96217938911371)) (node (lf 16577405111) (lf 9371900836136794882072) (lf 16577405111) (lf 16577405111)) (node (lf 16174948553) (lf 9150666020136072118318) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132323209296) (lf 1157560354500165658) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429708435) (lf 3424633) (lf 137449289236506) (lf 14429708435)) (node (lf 4228341807) (lf 7822257242551085383708) (lf 4228341807) (lf 4228341807)) (node (lf 16577667287) (lf 8043744286519220420662) (lf 16577667287) (lf 16577667287)) (node (lf 66528440393833) (lf 1157552660871446598) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915343) (lf 918844288233209928) (lf 16509747250) (lf 52228882915343)) (node (lf 954873085387358340) (lf 9372080983420424912926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9224371956933029675162) (lf 9150666037728258162766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243728991) (lf 409608) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 8781343811501069385742) (lf 40134926016521)) (node (lf 7583703087) (lf 7379472332187444281368) (lf 9076707920249398837318) (lf 7583703087)) (node (lf 61028197556295) (lf 7896107278036934131756) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129453998121) (lf 9530515470) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3424597) (lf 135249863294996) (lf 44531361882121)) (node (lf 12416639157) (lf 7526983236581629083676) (lf 12416639157) (lf 12416639157)) (node (lf 8929188018558074372242) (lf 8043618184630142189620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1126035163149394130) (lf 2105394) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14564139161) (lf 3539325) (lf 7453376403172240179226) (lf 14564139161)) (node (lf 12819226783) (lf 9298113862040845713436) (lf 12819226783) (lf 12819226783)) (node (lf 5973385289) (lf 8043708259921224646714) (lf 5973385289) (lf 5973385289)) (node (lf 9445854496202495295672) (lf 1157562557281550418) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1318945) (lf 5829855753602429288464) (lf 137452242026566) (lf 1318945)) (node (lf 57729259987013) (lf 8043591156435308150824) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832853197) (lf 9298239996915272777818) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 134148203626504) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1207006484530069517) (lf 3326259) (lf 891790796242960398) (lf 1207006484530069517)) (node (lf 32439284441139) (lf 9297969744653746339864) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 9298122878036193493036) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255299691) (lf 10805739540) (lf 8255299691) (lf 8255299691))) (node (node (lf 1220629) (lf 3162467) (lf 7748524305053594992660) (lf 1220629)) (node (lf 11585104751533025091610) (lf 9371702679952213475356) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311307530389) (lf 8043735278220454035508) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028021) (lf 17248927854) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407060603019) (lf 927848736091652124) (lf 127554355527716) (lf 120407060603019)) (node (lf 1564849) (lf 7600833264370896437278) (lf 1564849) (lf 1564849)) (node (lf 9150562459341049888920) (lf 9372080998813587701818) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204713140467) (lf 9529573384) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 99517145063557) (lf 7379472327789397770256) (lf 134156391448686) (lf 99517145063557)) (node (lf 128107132035269) (lf 7896107275837910876200) (lf 128107132035269) (lf 128107132035269)) (node (lf 6376054815) (lf 78067540279304) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 1126010965704917000) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7526974222789667537028) (lf 3522881) (lf 9002902898769591320590) (lf 7526974222789667537028)) (node (lf 93091568025198314593222676) (lf 9371783742546483036184) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465225) (lf 7600959373956556062766) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 1157559254585868308) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339626117) (lf 3408241) (lf 7453223280784909303834) (lf 99516339626117)) (node (lf 8389107765) (lf 7379508363183486566428) (lf 8389107765) (lf 8389107765)) (node (lf 9002984002601856041108) (lf 8043618185729653817398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684415537855774774) (lf 891820487016497220) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 8781541981979301953572) (lf 51129237069837)) (node (lf 1663171) (lf 8043618172535514284062) (lf 1663171) (lf 1663171)) (node (lf 121510733439131) (lf 9372026963314640552008) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 1107966880112607240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89464347826477860678565896) (lf 9298113855443775946768) (lf 1071965570347876402) (lf 89464347826477860678565896)) (node (lf 113813212455051) (lf 9371927866530652176424) (lf 113813212455051) (lf 113813212455051)) (node (lf 778321) (lf 130852689133576) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 9224065668171392303116) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 13221601413) (lf 3473693) (lf 81373390077966) (lf 13221601413)) (node (lf 1360147564766560303) (lf 6862900447727854010392) (lf 9076689904751377694788) (lf 1360147564766560303)) (node (lf 112713566560397) (lf 7822239236948668891180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1777873) (lf 1157555955514064908) (lf 1777873) (lf 1777873))) (node (node (lf 783713206245908618) (lf 3457357) (lf 7305649324896429572116) (lf 783713206245908618)) (node (lf 2023607) (lf 9298140881439586730008) (lf 2023607) (lf 2023607)) (node (lf 50033618231379) (lf 9372062977818008420398) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 90163309215777) (lf 16175194345) (lf 16175194345))) (node (node (lf 117658348617874) (lf 3539321) (lf 945840589646479386) (lf 117658348617874)) (node (lf 4228309023) (lf 9297996768450533867548) (lf 4228309023) (lf 4228309023)) (node (lf 14430134471) (lf 9372026953419035902006) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445145505848) (lf 1157562556476244038) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798350) (lf 981896882039767116) (lf 115461874925636) (lf 86441664369572614550798350)) (node (lf 5302198343) (lf 7822194198753371848744) (lf 5302198343) (lf 5302198343)) (node (lf 1810525) (lf 9372081009808703979598) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 14093533192) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10403029131) (lf 3522857) (lf 7453223274187839537166) (lf 10403029131)) (node (lf 7583703081) (lf 8043555118842196099096) (lf 9076743949046417866822) (lf 7583703081)) (node (lf 61028197523471) (lf 9371846803936382615596) (lf 61028197523471) (lf 61028197523471)) (node (lf 1621357445551554600) (lf 1157536164438687758) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849055752) (lf 3359063) (lf 909808493555761172) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 8043492070646436053020) (lf 12416622761) (lf 12416622761)) (node (lf 48933972369477) (lf 7896107282434980642868) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305913909) (lf 13288874054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859676187) (lf 3441023) (lf 9002902905366661087258) (lf 50029859676187)) (node (lf 516157) (lf 8855419025868775440412) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 9298113878533520130106) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 1157562558757945448) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 134153975529546) (lf 270353)) (node (lf 57729796874309) (lf 7527091329569755938856) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980353237) (lf 9372081016405773746266) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 1044942872669356040) (lf 1056895) (lf 1056895)))) (node (node (node (lf 95118293049483) (lf 3408183) (lf 1107963581577969678) (lf 95118293049483)) (node (lf 168229171806259) (lf 7527091320773662916632) (lf 168229171806259) (lf 168229171806259)) (node (lf 131405532717199) (lf 9371927868729675431980) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980517037) (lf 882794047583322132) (lf 16980517037) (lf 16980517037))) (node (node (lf 46732801187861) (lf 3309923) (lf 8560199058696801173524) (lf 46732801187861)) (node (lf 137451705696443) (lf 7379472334386467536924) (lf 137451705696443) (lf 137451705696443)) (node (lf 117112149942421) (lf 9298122882434240004148) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863540) (lf 16509747233) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120409073868947) (lf 1135014318951071772) (lf 137449960325156) (lf 120409073868947)) (node (lf 1548465) (lf 8043564129339985739806) (lf 1548465) (lf 1548465)) (node (lf 52232909905947) (lf 7896161336625625464904) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578857179) (lf 909805195020582920) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 98967322140804) (lf 8855211853688846254096) (lf 137455329034356) (lf 98967322140804)) (node (lf 1044949476249747652) (lf 7822338313941447966760) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 14967070935) (lf 88520618311688) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 1071984262045827080) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7527046286980976582788) (lf 3260741) (lf 9002920913168100835342) (lf 7527046286980976582788)) (node (lf 134702859460773) (lf 8043681219631762702360) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 8043699246124900122670) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538449985582) (lf 1157562553120800788) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822122132367603810436) (lf 3506545) (lf 9002749782979330211866) (lf 7822122132367603810436)) (node (lf 12685107381) (lf 8043591149838238384156) (lf 12685107381) (lf 12685107381)) (node (lf 65426915254355) (lf 7896107283534492270646) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672215) (lf 945863682545041476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736230924) (lf 954870334929666092) (lf 9076707901557701165092) (lf 85837127663781805736230924)) (node (lf 1459212463857270853) (lf 9371783745845017919518) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 122610245066955) (lf 7896161338824648720460) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245789) (lf 891797393312530440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15637815465) (lf 9372062961325334003728) (lf 945866977925742642) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 6641611587432091074604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1056861) (lf 135250735710216) (lf 1056861) (lf 1056861)) (node (lf 3277077) (lf 111060070252556) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 882795696851353733) (lf 3408159) (lf 7748299121773691174926) (lf 882795696851353733)) (node (lf 16040468655) (lf 6641584554839210524696) (lf 9002920942854914785348) (lf 16040468655)) (node (lf 14027432077) (lf 7379535393577343860780) (lf 14027432077) (lf 14027432077)) (node (lf 1712289) (lf 1125988426924900364) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354310794) (lf 3457359) (lf 9932521492) (lf 927837191354310794)) (node (lf 3825655833) (lf 9372080980121890029592) (lf 3825655833) (lf 3825655833)) (node (lf 120410953392339) (lf 7527091336166825705524) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175145137) (lf 945846087204503585) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 3277179) (lf 1107970178647736346) (lf 1253401)) (node (lf 8523341855) (lf 7822338307344378200092) (lf 8523341855) (lf 8523341855)) (node (lf 16577716439) (lf 8043681238323460374586) (lf 16577716439) (lf 16577716439)) (node (lf 136905775456473) (lf 1157555959674814538) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966579355) (lf 981901280086278228) (lf 135253084520516) (lf 14966579355)) (node (lf 118211393167559) (lf 7379481348182792060968) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241869853) (lf 9298140914424935563348) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889951) (lf 16509747208) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13624369291) (lf 3522861) (lf 111060204470286) (lf 13624369291)) (node (lf 11879702673) (lf 9297942723055982067736) (lf 9224444002425929318470) (lf 11879702673)) (node (lf 100949364644900102929465358) (lf 9371864818334892130348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803241) (lf 1157555955648282638) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936845490254913678) (lf 3318163) (lf 1098959680723894292) (lf 936845490254913678)) (node (lf 16711622825) (lf 9371657643955939688476) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158293) (lf 7822338320538517733428) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675405039931916340) (lf 17248632906) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064576834273307) (lf 927848735286345744) (lf 9076707896060143026202) (lf 1270064576834273307)) (node (lf 499761) (lf 9372026939125384740892) (lf 499761) (lf 499761)) (node (lf 16711885015) (lf 8855419042361449857082) (lf 16711885015) (lf 16711885015)) (node (lf 69827243630683) (lf 1157560360539963508) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1319057) (lf 8043483056850111528976) (lf 130855977467986) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 7379535391378320605224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980353181) (lf 10805583880) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 1126007667169984520) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112709673787525) (lf 3391803) (lf 8560172033800502018062) (lf 112709673787525)) (node (lf 29140480991253) (lf 8043600154838469885976) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 7822230230848925761582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16913399980) (lf 945837291111456788) (lf 16913399980) (lf 16913399980))) (node (node (lf 1243039680132513813) (lf 3309929) (lf 8560235087493820203028) (lf 1243039680132513813)) (node (lf 137451705688218) (lf 8043555121041219354652) (lf 137451705688218) (lf 137451705688218)) (node (lf 134704738771093) (lf 9371927873127721943092) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 16778535034) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539944263818) (lf 927848736225869854) (lf 1098968476816916516) (lf 8043618172539944263818)) (node (lf 1515681) (lf 6863008537417445982238) (lf 1515681) (lf 1515681)) (node (lf 50033349713947) (lf 9298113886230101524552) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 1107963581577674760) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1425576) (lf 7527091316375616405520) (lf 945863679390810162) (lf 1425576)) (node (lf 1663051) (lf 8855364989270316662824) (lf 1663051) (lf 1663051)) (node (lf 14967038159) (lf 270344) (lf 14967038159) (lf 14967038159)) (node (lf 3260681) (lf 1108016358136594440) (lf 3260681) (lf 3260681)))) (node (node (node (lf 43432789811215) (lf 3260743) (lf 9076743918260092289038) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 7822338305145354944536) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 8043735274921919152174) (lf 7583965201) (lf 7583965201)) (node (lf 140203773255855) (lf 891801247240732698) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7822230220957885309060) (lf 3309941) (lf 107762474844186) (lf 7822230220957885309060)) (node (lf 12685058221) (lf 7379517370382741323804) (lf 12685058221) (lf 12685058221)) (node (lf 12617996333166656897094) (lf 7600977392753112088630) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 135805995245751) (lf 1098986072023400516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 103914386186381) (lf 918841538447507508) (lf 9224317882944665042980) (lf 103914386186381)) (node (lf 178126521466949) (lf 8043735266125826129950) (lf 178126521466949) (lf 178126521466949)) (node (lf 122610245001371) (lf 9371909871923351961676) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067049149) (lf 1098962979258581000) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 26941055082509) (lf 6346382606463792283672) (lf 1126010965704917042) (lf 26941055082509)) (node (lf 1679437) (lf 7379508371979579588652) (lf 1679437) (lf 1679437)) (node (lf 1056849) (lf 725157614727577612) (lf 1056849) (lf 1056849)) (node (lf 3408153) (lf 134149814779916) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1597573) (lf 3244315) (lf 1098955282677383180) (lf 1597573)) (node (lf 11879686285) (lf 7822122132363240767512) (lf 1108013059601662002) (lf 11879686285)) (node (lf 100344237589254090412032012) (lf 8043591158634331406380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1827025) (lf 738678858970333196) (lf 1827025) (lf 1827025))) (node (node (lf 96217938927759) (lf 3162443) (lf 693635709831168020) (lf 96217938927759)) (node (lf 11437512784544570728498) (lf 7896161310237346398232) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027432137) (lf 9150566940944269787182) (lf 14027432137) (lf 14027432137)) (node (lf 139654017433774) (lf 1157552657918656538) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14429708441) (lf 3309943) (lf 130852219371546) (lf 14429708441)) (node (lf 16980091037) (lf 7379535384781250838556) (lf 16980091037) (lf 16980091037)) (node (lf 14564384979) (lf 9298086854736732602422) (lf 14564384979) (lf 14564384979)) (node (lf 1144050661371592886) (lf 909835987185123398) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615890572) (lf 900827140340645946) (lf 15570108466) (lf 8117414157133615890572)) (node (lf 954875284611965122) (lf 9298140884738121613342) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 138003407790235) (lf 9298122896727891165262) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 891802890870751240) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2751668233) (lf 3178789) (lf 9224038647673139658766) (lf 2751668233)) (node (lf 3288719405) (lf 9371702677753190219800) (lf 7748542346939895201862) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 9297996777246626889772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 1157515273717448718) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 3293523) (lf 127553281785876) (lf 26939175854089)) (node (lf 3825541145) (lf 6715326497336932417564) (lf 3825541145) (lf 3825541145)) (node (lf 133605361377491) (lf 7379535397975390371892) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846348531) (lf 1157560355171254308) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 9002893898167406329882) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 9371873816738053865500) (lf 12819292335) (lf 12819292335)) (node (lf 5973401673) (lf 7896125300132025040954) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360888) (lf 1157560358258262098) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579343) (lf 1144046259834699888) (lf 130855172161606) (lf 14966579343)) (node (lf 1646665) (lf 7527082322370501181480) (lf 1646665) (lf 1646665)) (node (lf 6241755165) (lf 9298140915524447191126) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 115454224252936) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 42334217707533) (lf 3195187) (lf 135249460641806) (lf 42334217707533)) (node (lf 11879653521) (lf 7822230218754297856024) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967751) (lf 9298113870836938735660) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957033337000) (lf 693635715132768276) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1269907) (lf 3490145) (lf 8781532965983954173972) (lf 1269907)) (node (lf 67624193450011) (lf 7822176177757792567324) (lf 67624193450011) (lf 67624193450011)) (node (lf 102762974726248130400518164) (lf 9298086853637220974644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 17248878696) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102814874558611) (lf 878304192388087836) (lf 108862657576996) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 6420241643651337650206) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885001) (lf 9372026955618059157562) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445884986) (lf 1044912086343319560) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 160532187676709) (lf 9371702673355143708688) (lf 134155988795496) (lf 160532187676709)) (node (lf 128106595147973) (lf 9371783751342576058408) (lf 128106595147973) (lf 128106595147973)) (node (lf 6376087583) (lf 88520081375240) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 1107994367903711240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552835717) (lf 3440961) (lf 7748524301755060109326) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 7896044216647034552344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092016033906830) (lf 9371756733043346669614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 1157555956050935828) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525703317) (lf 3285391) (lf 9224416953340374351892) (lf 117108525703317)) (node (lf 8389107771) (lf 9371729701549977747484) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834406084) (lf 7527109351664846848054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537923154006) (lf 135247849472033) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 33537051025429) (lf 900827139132686376) (lf 7453376408669798318116) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 7600896314765679738910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 104576584825608357357895706) (lf 9150566955237920948296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 891794094777597960) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112224777) (lf 9371846788543219826704) (lf 909835981346619442) (lf 57727112224777)) (node (lf 1486246157188956235) (lf 8043744278822639026216) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 17114587295) (lf 141300532297736) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 7305577262904345001996) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 106662426919044) (lf 3375389) (lf 8560181039900245147660) (lf 106662426919044)) (node (lf 12684992653) (lf 9297861658262689251352) (lf 8560181070686570725444) (lf 12684992653)) (node (lf 14027432139) (lf 9371756731943835041836) (lf 14027432139) (lf 14027432139)) (node (lf 1810641) (lf 17248124940) (lf 1810641) (lf 1810641))) (node (node (lf 113810124955787) (lf 3293515) (lf 9224065672569438814228) (lf 113810124955787)) (node (lf 1564855) (lf 8043744270026546003992) (lf 1564855) (lf 1564855)) (node (lf 14027399313) (lf 9298239972726016966702) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132323012656) (lf 1157562553523453978) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14429905043) (lf 3449251) (lf 882790193923768346) (lf 14429905043)) (node (lf 4228341791) (lf 8043618171436002656284) (lf 4228341791) (lf 4228341791)) (node (lf 122609976631495) (lf 9371909859828724056118) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 1157555959406379078) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 52231030431771) (lf 927851487487967304) (lf 16778215474) (lf 52231030431771)) (node (lf 954875284410613892) (lf 6641602578033813061672) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224371956933029609626) (lf 9298239990318203011150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243663455) (lf 13153894408) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 9002704740385986658318) (lf 40134926082057)) (node (lf 3288703017) (lf 7527046284777389129752) (lf 9224281872839343685702) (lf 3288703017)) (node (lf 43435743043599) (lf 8043681230626878980140) (lf 43435743043599) (lf 43435743043599)) (node (lf 66527500509225) (lf 17248141326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907356971112272592904) (lf 3473749) (lf 137448886583316) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 7600770212876601507868) (lf 12416639145) (lf 12416639145)) (node (lf 8929206032956583854226) (lf 9297996781644673400884) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 13153894433) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454292) (lf 3359103) (lf 7748524308352129875994) (lf 972878685320454292)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 8120901717) (lf 9371873833230728282170) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 1157555961688080488) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 7822104113566684741648) (lf 115462277578826) (lf 270367)) (node (lf 40136939708425) (lf 9371756729744811786280) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980353243) (lf 9372026973210245202010) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 135247849472008) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1207006484530167821) (lf 3391797) (lf 909805195020877838) (lf 1207006484530167821)) (node (lf 1378133375436881971) (lf 9371756720948718764056) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 113813078204559) (lf 9371909854331165917228) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960523) (lf 17248190484) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004497941) (lf 3195235) (lf 8781541973183208931348) (lf 29139004497941)) (node (lf 138001394393243) (lf 6641602571436743295004) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510330785989) (lf 9298113875234985246772) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 16375513121) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008776331) (lf 954870333855924252) (lf 130852890460196) (lf 102815008776331)) (node (lf 1564833) (lf 8043555122140730982430) (lf 1564833) (lf 1564833)) (node (lf 1794139) (lf 8855365006862502707272) (lf 1794139) (lf 1794139)) (node (lf 140204713140443) (lf 78068681129992) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99517413499013) (lf 7822194185559232315408) (lf 135255903092846) (lf 99517413499013)) (node (lf 128107668906181) (lf 8043681228427855724584) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523604047) (lf 88520215609352) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 1044950569250865160) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7527046280383705464964) (lf 3547567) (lf 9076689875064563744782) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 7527172385566955733016) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965263) (lf 8855337970971087274030) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 1107974028952256532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525670533) (lf 3441009) (lf 7748371185964799000602) (lf 117108525670533)) (node (lf 4094009373) (lf 7527082315773431414812) (lf 4094009373) (lf 4094009373)) (node (lf 9003002017000365523092) (lf 9297996782744185028662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672243) (lf 1157533969039278148) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85835946946058649289785356) (lf 878300894926897196) (lf 7748542328248197529636) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 8855274911780210950174) (lf 1728707) (lf 1728707)) (node (lf 138003542139083) (lf 9298276015816687157320) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 1125981278890524680) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11879653541) (lf 9371900831738748370960) (lf 1098987168514752562) (lf 11879653541)) (node (lf 120410282221707) (lf 9372026945722454507560) (lf 120410282221707) (lf 120410282221707)) (node (lf 1056863) (lf 141303216979976) (lf 1056863) (lf 1056863)) (node (lf 3522833) (lf 9395650572) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 11074183301) (lf 3490077) (lf 7231790287708884205582) (lf 11074183301)) (node (lf 11142328850567662002190) (lf 7822131139562495524888) (lf 7748542345840383574084) (lf 11142328850567662002190)) (node (lf 14832738507) (lf 7896026213243641315372) (lf 14832738507) (lf 14832738507)) (node (lf 2105561) (lf 1098966829160628236) (lf 2105561) (lf 2105561))) (node (node (lf 927828394321764490) (lf 3490125) (lf 7453223277486374420500) (lf 927828394321764490)) (node (lf 1515577) (lf 9371927857734559154200) (lf 1515577) (lf 1515577)) (node (lf 185823237144659) (lf 9372080992216517935150) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175194321) (lf 90168610930724) (lf 16175194321) (lf 16175194321))) (node (node (lf 117659959230610) (lf 3187075) (lf 1044919782925025306) (lf 117659959230610)) (node (lf 8523341879) (lf 9371783744745506291740) (lf 8523341879) (lf 8523341879)) (node (lf 16577650899) (lf 9372062982216054931510) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955257345633878072) (lf 1157540566511796298) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551960982613844549646) (lf 1135019269370642508) (lf 127556503011396) (lf 10551960982613844549646)) (node (lf 5839069255) (lf 7895981175048344272936) (lf 5839069255) (lf 5839069255)) (node (lf 6241869909) (lf 8043744303011894837332) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 15570108424) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13624254603) (lf 3391789) (lf 9529868302) (lf 13624254603)) (node (lf 7583703057) (lf 9297933715856727310360) (lf 9224317901636362715206) (lf 7583703057)) (node (lf 61029271330831) (lf 7822338316140471222316) (lf 61029271330831) (lf 61029271330831)) (node (lf 1621361843598065704) (lf 945844441963970574) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316511015053) (lf 3424599) (lf 945837291111596052) (lf 97316511015053)) (node (lf 12416622745) (lf 8855148809891132719132) (lf 12416622745) (lf 12416622745)) (node (lf 51132995625029) (lf 8043681235024925491252) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 17248600134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 3473791) (lf 9076689881661633511450) (lf 50031738724379)) (node (lf 516153) (lf 9150566931048665137180) (lf 516153) (lf 516153)) (node (lf 8120901657) (lf 9371900854828492554298) (lf 8120901657) (lf 8120901657)) (node (lf 68727732002907) (lf 1157562559160598638) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1319071) (lf 6641530507245635469328) (lf 135253487173706) (lf 1319071)) (node (lf 44535120437257) (lf 7822239234749645635624) (lf 44535120437257) (lf 44535120437257)) (node (lf 14832803997) (lf 9372063014101892137072) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 1071964470836232200) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112710479093899) (lf 3424567) (lf 7305793436785970806798) (lf 112710479093899)) (node (lf 1482805) (lf 7600878297068635340824) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 9150666019036560490540) (lf 131406606491847) (lf 131406606491847)) (node (lf 16174915757) (lf 891801246838079508) (lf 16174915757) (lf 16174915757))) (node (node (lf 1243022086335823893) (lf 3342691) (lf 9002920916466635718676) (lf 1243022086335823893)) (node (lf 1126004373065261210) (lf 7527046286976412385308) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704470319253) (lf 9371909858729212428340) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004367540) (lf 16509837430) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 6862900449933387776138) (lf 878304192522305566) (lf 882795691481907236) (lf 6862900449933387776138)) (node (lf 1548449) (lf 6862999530218191224862) (lf 1548449) (lf 1548449)) (node (lf 52232909840411) (lf 8043735289215570313288) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578660539) (lf 945833992576417800) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98967590576260) (lf 9150359758868735950864) (lf 137455463252086) (lf 98967590576260)) (node (lf 1044953874296258756) (lf 7896125290236420390952) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 14967070927) (lf 81372517662728) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 1099005860212703240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171471) (lf 3293509) (lf 8560235084195285319694) (lf 1171471)) (node (lf 134702859460757) (lf 9298059816646293913624) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448785) (lf 8855364992568851546158) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735759) (lf 10335035418) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957885309074) (lf 3539313) (lf 9076536759274302636058) (lf 7822230220957885309074)) (node (lf 12685107373) (lf 9297969746852769595420) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003847) (lf 8043681236124437119030) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 1157540566109143108) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86322065875085) (lf 963877534184423468) (lf 9224281854147646013476) (lf 86322065875085)) (node (lf 1459212463857270853) (lf 8043681222930297585694) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356819) (lf 8043735291414593568844) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067245757) (lf 945840589646282760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637881001) (lf 9372080975723843518480) (lf 1044946171204288562) (lf 15637881001)) (node (lf 927853687049044106) (lf 7600842279266732589100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 761889) (lf 141303753916424) (lf 761889) (lf 761889)) (node (lf 3293461) (lf 115458116829196) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 122889) (lf 3440927) (lf 8559955861018387841038) (lf 122889)) (node (lf 12819226767) (lf 6715371531134182948888) (lf 9076707919149887209540) (lf 12819226767)) (node (lf 14832738501) (lf 7527109346167288709164) (lf 14832738501) (lf 14832738501)) (node (lf 9445732885817342951584) (lf 725160913396727822) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 3162451) (lf 107762072190996) (lf 1187857)) (node (lf 8120639543) (lf 6198817663272125448220) (lf 8120639543) (lf 8120639543)) (node (lf 133605092925651) (lf 7600878312461798129716) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464106941382832) (lf 1157552658589745188) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330428900450345582600) (lf 3309947) (lf 1125984577425653786) (lf 10330428900450345582600)) (node (lf 12819325111) (lf 7896125283639350624284) (lf 12819325111) (lf 12819325111)) (node (lf 16577650887) (lf 8855337977568157040698) (lf 16577650887) (lf 16577650887)) (node (lf 136905775325369) (lf 1157562556744679498) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 105014032031887) (lf 1135023667417153620) (lf 137452107808836) (lf 105014032031887)) (node (lf 963883583378350274) (lf 7527055300772736909352) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6241820749) (lf 9371927890719907987540) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889919) (lf 16778215432) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 909811796654784651) (lf 3359023) (lf 115458251046926) (lf 909811796654784651)) (node (lf 16174686383) (lf 6715425574329711493144) (lf 9224471024023693590598) (lf 16174686383)) (node (lf 100949364644900102929432590) (lf 8043708252224643252268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789159081) (lf 1098966829294845966) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936845490254913676) (lf 3375457) (lf 1107966880112853012) (lf 936845490254913676)) (node (lf 16711622809) (lf 6346436651858344083484) (lf 16711622809) (lf 16711622809)) (node (lf 64327135043605) (lf 7896125296833490157620) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955171892) (lf 14093533217) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834289691) (lf 963877532305375248) (lf 9003083049351756234778) (lf 1270064576834289691)) (node (lf 466993) (lf 9372062967922403770396) (lf 466993) (lf 466993)) (node (lf 14564384921) (lf 9150566947541339553850) (lf 14564384921) (lf 14564384921)) (node (lf 69827243630651) (lf 1126035157578367094) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1351717) (lf 9371648630159615164432) (lf 134154512400466) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 8043618178033072422952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826911) (lf 88520082333708) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 945864778902454280) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479126669) (lf 3522875) (lf 8781532962685419290638) (lf 112710479126669)) (node (lf 64324987412517) (lf 9297978751853001097240) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 7896017207143898185774) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16107798700) (lf 945837294265974804) (lf 16107798700) (lf 16107798700))) (node (node (lf 86321931657363) (lf 3342697) (lf 8781596016378737475604) (lf 86321931657363)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 134705007206597) (lf 9372026952319524274228) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511255) (lf 17249026170) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8043618171440365453450) (lf 954870333990141982) (lf 7305793448880598712356) (lf 8043618171440365453450)) (node (lf 2105529) (lf 7527091324072197799966) (lf 2105529) (lf 2105529)) (node (lf 67626072694811) (lf 9371900862525073948744) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663316666) (lf 1125977980355592200) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1491112) (lf 9371765723749927010320) (lf 1044942872669356082) (lf 1491112)) (node (lf 50033081294923) (lf 9150512894450206359592) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114587351) (lf 1318920) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 1108019656671526920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 43433863553039) (lf 3293511) (lf 8781695092272004923406) (lf 43433863553039)) (node (lf 1098981675520925844) (lf 9371864807339775852568) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448525) (lf 9150539919346505515054) (lf 14027448525) (lf 14027448525)) (node (lf 139654084813006) (lf 891797397272313882) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 10671562899) (lf 3342709) (lf 108861986488346) (lf 10671562899)) (node (lf 12685058205) (lf 7527091322972686172188) (lf 12685058205) (lf 12685058205)) (node (lf 12618104422856315822162) (lf 7822338321638029361206) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310192311) (lf 1157559257807093828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 121508719730843) (lf 954870335466537012) (lf 13153894450) (lf 121508719730843)) (node (lf 117111747322053) (lf 9371900839435329765406) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003676356763) (lf 9371927886321861476428) (lf 138003676356763) (lf 138003676356763)) (node (lf 16980549853) (lf 1107970178647539720) (lf 16980549853) (lf 16980549853))) (node (node (lf 1351112876781576204) (lf 6641530511643681980440) (lf 1044950569250865202) (lf 1351112876781576204)) (node (lf 44535388921925) (lf 7527082324569524437036) (lf 44535388921925) (lf 44535388921925)) (node (lf 663585) (lf 1157503178955145228) (lf 663585) (lf 663585)) (node (lf 3424537) (lf 135249326424076) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1204363) (lf 3277083) (lf 7305793435686459179020) (lf 1204363)) (node (lf 103915460010125) (lf 7895909108658213191704) (lf 1099009158747635762) (lf 103915460010125)) (node (lf 12249052440094493458444) (lf 8855247897879028072492) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2105567) (lf 1157515273583230988) (lf 2105567) (lf 2105567))) (node (node (lf 113810124972175) (lf 3195211) (lf 7231817312605183361044) (lf 113810124972175)) (node (lf 1396180759832100919) (lf 8043735262827291246616) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16174948557) (lf 9298140893534214635566) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 1157555956453589018) (lf 1974385) (lf 1974385))) (node (node (lf 14429905049) (lf 3375481) (lf 134150754304026) (lf 14429905049)) (node (lf 1564735) (lf 7527109337371195686940) (lf 1564735) (lf 1564735)) (node (lf 135804250415303) (lf 7896161326730020814902) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 1157536168196784198) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302559) (lf 918841538850160698) (lf 15972810802) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9371927861033094037534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224371956933029675210) (lf 9371909873022863589454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 1044925280483049480) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 84671925010446) (lf 22541666230281)) (node (lf 3288719401) (lf 6641602569237720039448) (lf 8560199086184591867974) (lf 3288719401)) (node (lf 1695823) (lf 9371783753541599313964) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 9529729038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898505) (lf 3342675) (lf 130851816718356) (lf 44531361898505)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 8929206034056162730178) (lf 7822257255745224917044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 409633) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393365) (lf 3473789) (lf 9076680874462378754074) (lf 12416393365)) (node (lf 12819292319) (lf 7896161312436369653788) (lf 12819292319) (lf 12819292319)) (node (lf 8120901719) (lf 8043699252721969889338) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 1126015363751493665) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966841503) (lf 1144052856904466556) (lf 134153707094086) (lf 14966841503)) (node (lf 44535120453701) (lf 7822230227550390878248) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389369885) (lf 9372026971011221946454) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 127550328553480) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 42334217805837) (lf 3277107) (lf 137448483930126) (lf 42334217805837)) (node (lf 16174686377) (lf 7896017195049270280216) (lf 16174686377) (lf 16174686377)) (node (lf 114912858267791) (lf 9371900847131911159852) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355079848104) (lf 738678859507204116) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1728659) (lf 3514795) (lf 9076680871163843870740) (lf 1728659)) (node (lf 67623924949019) (lf 7895963154052764991516) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311307530437) (lf 9371873829932193398836) (lf 119311307530437) (lf 119311307530437)) (node (lf 134706483601589) (lf 15972810785) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120407060603027) (lf 900827138327379996) (lf 111061680865316) (lf 120407060603027)) (node (lf 1564861) (lf 6641602572536254922782) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 9298276008120105762874) (lf 14564270233) (lf 14564270233)) (node (lf 13946297033705294348346) (lf 1098955282677071880) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 99517413531813) (lf 6641602564839673528336) (lf 135255500439656) (lf 99517413531813)) (node (lf 128107132035271) (lf 7600959370658021179432) (lf 128107132035271) (lf 128107132035271)) (node (lf 6376054863) (lf 76974471086088) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 1044946171204288520) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552966797) (lf 3473729) (lf 8560181040999756775438) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 8043618169236979400728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 8043618181331607306286) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 1098959680723755028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235077) (lf 3309935) (lf 90170288537626) (lf 117108257235077)) (node (lf 4094074925) (lf 6715425576528734748700) (lf 4094074925) (lf 4094074925)) (node (lf 8117540287063797563540) (lf 7822257256844736544822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1684415537923153974) (lf 141303753916466) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 51129237069845) (lf 918841537642201128) (lf 7748524313849688014884) (lf 51129237069845)) (node (lf 1614019) (lf 7822257243650597011486) (lf 1614019) (lf 1614019)) (node (lf 121510733439179) (lf 9298140907827865796680) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 1071938082556772360) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10920724719606218129416) (lf 7822338300747308433424) (lf 945864778902454322) (lf 10920724719606218129416)) (node (lf 1486246157188972619) (lf 9371909852132142661672) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 778333) (lf 141300800765960) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 84671790792716) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 10000375941) (lf 3391773) (lf 9002902897670079692812) (lf 10000375941)) (node (lf 846773498580074636) (lf 9371648634557661675544) (lf 8781541999571487998020) (lf 846773498580074636)) (node (lf 121509793849541) (lf 7379517379178834346028) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105565) (lf 882782501436162060) (lf 2105565) (lf 2105565))) (node (node (lf 113811198697611) (lf 3342667) (lf 90169885884436) (lf 113811198697611)) (node (lf 16577454263) (lf 9298122867041077215256) (lf 16577454263) (lf 16577454263)) (node (lf 16174948497) (lf 9372026949020989390894) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 11006148641) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905055) (lf 3473785) (lf 891797393312727066) (lf 14429905055)) (node (lf 8523341883) (lf 8855274910680699322396) (lf 8523341883) (lf 8523341883)) (node (lf 14967038163) (lf 9298140897932261146678) (lf 14967038163) (lf 14967038163)) (node (lf 66528306077753) (lf 1098987171535028294) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960966121102983182) (lf 954873085252239432) (lf 108864805060676) (lf 10551960966121102983182)) (node (lf 1630279) (lf 6715389554328785485864) (lf 1630279) (lf 1630279)) (node (lf 9224362949183415074970) (lf 9372026966613175435342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826975227999) (lf 13288128520) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9740205152083657228297) (lf 3457321) (lf 9224065669270903930894) (lf 9740205152083657228297)) (node (lf 3288702993) (lf 7822194189957278826520) (lf 8560235114981610897478) (lf 3288702993)) (node (lf 52232104534031) (lf 8855337969871575646252) (lf 52232104534031) (lf 52232104534031)) (node (lf 1621361844068098120) (lf 1157532865903755278) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072140) (lf 3490133) (lf 882786895388885012) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7822131141761518780444) (lf 12416639129) (lf 12416639129)) (node (lf 8929206034056095482002) (lf 9371783757939645825076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 17248583748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 3383707) (lf 8560181047596826542106) (lf 1269787)) (node (lf 17114325151) (lf 9298122869240100470812) (lf 17114325151) (lf 17114325151)) (node (lf 5973385241) (lf 7896161328929044070458) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979499) (lf 1157559260223012968) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270365) (lf 7895891089861657165840) (lf 127556905664586) (lf 270365)) (node (lf 57729796874311) (lf 6863008542915004121128) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832853149) (lf 9298276025712291807322) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 137447141163016) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 95117487743115) (lf 3424565) (lf 945833992576712718) (lf 95117487743115)) (node (lf 168228903354419) (lf 6863008534118911098904) (lf 168228903354419) (lf 168228903354419)) (node (lf 131406606491851) (lf 8855419034664868462636) (lf 131406606491851) (lf 131406606491851)) (node (lf 8255266891) (lf 141297176690708) (lf 8255266891) (lf 8255266891))) (node (node (lf 46731190542357) (lf 3228003) (lf 9002902902068126203924) (lf 46731190542357)) (node (lf 138001528610971) (lf 6715389547731715719196) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510330785941) (lf 9371900851529957670964) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664330421) (lf 16375881844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194820747) (lf 963877533110681628) (lf 134151425392676) (lf 120407194820747)) (node (lf 2105535) (lf 6862972508620426952734) (lf 2105535) (lf 2105535)) (node (lf 51133398278219) (lf 9150512912042392404040) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067229403) (lf 882783596853706760) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 98967590600869) (lf 7895981161854204739600) (lf 137454926381166) (lf 98967590600869)) (node (lf 8560262142083443769540) (lf 9371846801737359360040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6375989279) (lf 78073982730248) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 1071972167417741320) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7527046286980976582794) (lf 3178821) (lf 7748542316153569624078) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 7822320290746845429784) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465169) (lf 9150485876150976970798) (lf 5436465169) (lf 5436465169)) (node (lf 13503584177088541573166) (lf 1157560354097512468) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117110136348821) (lf 3457393) (lf 8560027925209495666714) (lf 117110136348821)) (node (lf 8389107757) (lf 7822230220953321111580) (lf 8389107757) (lf 8389107757)) (node (lf 9003002018649834291348) (lf 7527172402059630149686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775538391) (lf 1157536168062566468) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736280084) (lf 900827139401121836) (lf 8560199067492894195748) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9150422816960100646942) (lf 1613893) (lf 1613893)) (node (lf 121510733373595) (lf 9372062992111659581512) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824769596) (lf 10334978056) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12416524453) (lf 9371927853336512643088) (lf 1107994367903711282) (lf 12416524453)) (node (lf 120410416439435) (lf 9372062974519473537064) (lf 120410416439435) (lf 120410416439435)) (node (lf 761945) (lf 134151224066056) (lf 761945) (lf 761945)) (node (lf 3178773) (lf 107761535320076) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 13221666949) (lf 3522845) (lf 7305577264003856629774) (lf 13221666949)) (node (lf 1360147564766552078) (lf 8043492068447412797464) (lf 8560199085085080240196) (lf 1360147564766552078)) (node (lf 13758980237) (lf 8043600165833586163756) (lf 13758980237) (lf 13758980237)) (node (lf 1777825) (lf 1157559254048997388) (lf 1777825) (lf 1777825))) (node (node (lf 927837190414786698) (lf 3539277) (lf 7748371182666264117268) (lf 927837190414786698)) (node (lf 3825655861) (lf 9372026936926361485336) (lf 3825655861) (lf 3825655861)) (node (lf 185823505580115) (lf 6863008549512073887796) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175194289) (lf 882795697723179044) (lf 16175194289) (lf 16175194289))) (node (node (lf 117659959279768) (lf 3219847) (lf 1071941381091901466) (lf 117659959279768)) (node (lf 4228243487) (lf 8043681221830785957916) (lf 4228243487) (lf 4228243487)) (node (lf 135804653068487) (lf 9372080996614564446262) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554793) (lf 1044946175029739594) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579279) (lf 981897981551394894) (lf 130855037943876) (lf 10671579279)) (node (lf 5839118407) (lf 8855211866882985787432) (lf 5839118407) (lf 5839118407)) (node (lf 6241869901) (lf 9298122900026426048596) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 15972810760) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10403045515) (lf 3457325) (lf 107761669537806) (lf 10403045515)) (node (lf 11879702701) (lf 7895990173451506008088) (lf 8781695123058330501190) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 7896125292435443646508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282196226605859799080) (lf 1157540562485264398) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 936836693155233932) (lf 3359067) (lf 1044916484390141972) (lf 936836693155233932)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158341) (lf 9298059832039456702516) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768852) (lf 13556596769) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50031738740763) (lf 3506559) (lf 9224263834251578359834) (lf 50031738740763)) (node (lf 516145) (lf 9298140883638609985564) (lf 516145) (lf 516145)) (node (lf 14564384981) (lf 8043744288718243676218) (lf 14564384981) (lf 14564384981)) (node (lf 68727732002875) (lf 1108019656671526945) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319069) (lf 6862891436130552741904) (lf 137452510462026) (lf 1319069)) (node (lf 57729259970569) (lf 7896026211044618059816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980353229) (lf 9372081028500401651824) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 1098986069003108360) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112711552835723) (lf 3506487) (lf 7453367389375915655182) (lf 112711552835723)) (node (lf 31339638579237) (lf 7822239225953552613400) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 9372026947921477763116) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980222125) (lf 909815645347594260) (lf 16980222125) (lf 16980222125))) (node (node (lf 1243039678521868309) (lf 3178857) (lf 9076707892761608142868) (lf 1243039678521868309)) (node (lf 1126004373065261210) (lf 7822194192156302082076) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704738771141) (lf 9150566944242804670516) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 17248993398) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8043492070650799079562) (lf 900827138461597726) (lf 909817289648783396) (lf 8043492070650799079562)) (node (lf 2105533) (lf 7822230222052832739358) (lf 2105533) (lf 2105533)) (node (lf 67626341195803) (lf 8855392028460266979400) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663513306) (lf 1044913185854963720) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12282355881) (lf 7822230214356251344912) (lf 891820483057057842) (lf 12282355881)) (node (lf 1044953874766045382) (lf 8043699242826365239336) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 17114587355) (lf 141297176444936) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 1108013059601661960) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2080514063) (lf 3342661) (lf 8781596013080202592270) (lf 2080514063)) (node (lf 134702322458773) (lf 9371846792941266337816) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965257) (lf 9150512897748741242926) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 10805788698) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230218758660702340) (lf 3178869) (lf 9224110711864247484442) (lf 7822230218758660702340)) (node (lf 12685107357) (lf 9371756723147742019612) (lf 12685107357) (lf 12685107357)) (node (lf 65427317907527) (lf 9298059833138968330294) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775308983) (lf 1157552660737228868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386186389) (lf 1135014320024813612) (lf 9002956954059747770404) (lf 103914386186389)) (node (lf 178125984563269) (lf 8043699237328807100446) (lf 178125984563269) (lf 178125984563269)) (node (lf 122610245066907) (lf 9371900864724097204300) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980599005) (lf 1044919782924828680) (lf 16980599005) (lf 16980599005))) (node (node (lf 1044936280432255140) (lf 5829873772398985314328) (lf 1071967769371164722) (lf 1044936280432255140)) (node (lf 981896882577490058) (lf 6715425585324827770924) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 729169) (lf 137449758998536) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 127552744914956) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 581641) (lf 3473695) (lf 8781316789903305113614) (lf 581641)) (node (lf 16040583343) (lf 7527028270378879615000) (lf 9224281871739832057924) (lf 16040583343)) (node (lf 121509793800333) (lf 7896044227642150830124) (lf 121509793800333) (lf 121509793800333)) (node (lf 2900074) (lf 1157506477624295438) (lf 2900074) (lf 2900074))) (node (node (lf 9346855575561) (lf 3195219) (lf 108861583835156) (lf 9346855575561)) (node (lf 3825639465) (lf 6346391615862070296604) (lf 3825639465) (lf 3825639465)) (node (lf 118211795902611) (lf 7822239241346715402292) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 1098968479837356068) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573015638421438472) (lf 3375485) (lf 7453367395972985421850) (lf 10330573015638421438472)) (node (lf 12819325103) (lf 8043699236229295472668) (lf 12819325103) (lf 12819325103)) (node (lf 9076798002144061571270) (lf 9150485882748046737466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 1044950569250865185) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122606218076303) (lf 1135024766928781398) (lf 111063962566726) (lf 122606218076303)) (node (lf 113263121064130) (lf 8855220874082240544808) (lf 113263121064130) (lf 113263121064130)) (node (lf 8389369941) (lf 9372026969911710318676) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824415) (lf 107756703334408) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1155085) (lf 3457327) (lf 127552879132686) (lf 1155085)) (node (lf 11879686313) (lf 6862999526919656341528) (lf 9224480031222948347974) (lf 11879686313)) (node (lf 114912858300615) (lf 7896161321232462676012) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835670185) (lf 1157559254183215118) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220755) (lf 3408225) (lf 7305793440084505690132) (lf 1220755)) (node (lf 1531963) (lf 6641584557038233780252) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 9371864822732938641460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028083) (lf 14094180434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87421711769739) (lf 1135014318145765392) (lf 9224480007033692536858) (lf 87421711769739)) (node (lf 466977) (lf 9372080982320913285148) (lf 466977) (lf 466977)) (node (lf 14564368585) (lf 9298140900131284402234) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 9395339272) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 6862900443329807499280) (lf 135254024044626) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 8855274917277769089064) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6376087639) (lf 141296773898254) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 1044943972181000200) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552868493) (lf 3350935) (lf 9076680867865308987406) (lf 112711552868493)) (node (lf 64324987412501) (lf 9371765728147973521432) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781587041621250719886) (lf 8043591159733843034158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 138554572898476) (lf 1157540562887917588) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 99516339626131) (lf 3211631) (lf 9002956945263654748180) (lf 99516339626131)) (node (lf 4094124085) (lf 9371720694350722990108) (lf 4094124085) (lf 4094124085)) (node (lf 121510330671253) (lf 9372062981116543303732) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511223) (lf 141300398063666) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8043618172539877081226) (lf 981891931754414110) (lf 7453367401470543560740) (lf 8043618172539877081226)) (node (lf 1450145) (lf 8043600158137004769310) (lf 1450145) (lf 1450145)) (node (lf 67626072629275) (lf 8043744296414825070664) (lf 67626072629275) (lf 67626072629275)) (node (lf 1135045111048782010) (lf 693635708220506120) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1491118) (lf 8043618164838932889616) (lf 1071964470836232242) (lf 1491118)) (node (lf 58829979623499) (lf 7896161319033439420456) (lf 58829979623499) (lf 58829979623499)) (node (lf 14967038111) (lf 2105352) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 78074720927756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5301854223) (lf 3424585) (lf 9224480000436622770190) (lf 5301854223)) (node (lf 9002857885867424645268) (lf 7896134288639582126104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027448521) (lf 9298113871936450363438) (lf 14027448521) (lf 14027448521)) (node (lf 139654084812974) (lf 909811795781828634) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 12282175635) (lf 3211639) (lf 111061009776666) (lf 12282175635)) (node (lf 16980091061) (lf 7822239228152575868956) (lf 16980091061) (lf 16980091061)) (node (lf 12618104422856315822150) (lf 7896125297933001785398) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050661371822294) (lf 1107993268392067105) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 121508719730837) (lf 900827140072210486) (lf 13288128562) (lf 121508719730837)) (node (lf 112713432342661) (lf 8043744273325080887326) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003407855819) (lf 9372081008709192351820) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549821) (lf 1125984577425457160) (lf 16980549821) (lf 16980549821))) (node (node (lf 11068316686594672459788) (lf 6862891440528599253016) (lf 1098993765584617522) (lf 11068316686594672459788)) (node (lf 51132458688581) (lf 7600869300864496861228) (lf 51132458688581) (lf 51132458688581)) (node (lf 106390194915959185433296928) (lf 725160913262510092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 137448349712396) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p38311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dfa9bac7bb0f7e34543de8d170c2a183c35686af09d234225dcc2f10b4e1c543b789091307248c4904233a6f6260c06587bb26ea2ee43df8d15054e4dac3d8861506c60d7411987150a6a4dfe0968a5ea6f7260c06587bd0f761efc68a8d1706ba0d5c35686b104fa328a4c1c7bb0f7e34549ba8bb9054e12443e087bd0cb2196c9b58d170f6218541b1835d26f6342411989830e2a1ac4651937f26fa27740138a5f01d204b29bec61906c60d849be537f8f821efc3218de893071ec43de87bb1a2e1efc68a936b09224dd45dc82a726f634244c185271a1a127431142338f761f0468982330f7a196432d936b0f6218641b1836112161f34476869108f627749bec05f01794dee357852d0b3e1c5426188a912114de63df87c10c854abe30f92af11954dde4158875917621d29bac7c10f7a196c3dd87bf1a2a345c4c1835d26e64bac65186b11da14dce3518622a6e32434492536f8fa6200a9b5d36b0f761f0468987bf1a2a189c67c862917721ef468b87b10c1e0d8c1ae83570cb619649758ca30d620bac9b7836f08420df4684852d0b3e1dbc49287cd1156131406580d3030a2c0a9b6c61926d94dae9b5936f8f761efc68a87c11a26189c67c86190c4a4db630a83d8a6d71f043de86590cb61eec68987bf1a2a189c67c8629177218941b0835d06fa4c8c36c53699cde1c2c7314ee3826a1ce47464ea19d423b8c735536786ee21be30f886f26cb245446553638c1e0d8c1ab81850182060a771c25b1dc54d862d382f102de4d7e40a87d112521dba9aec0c900194d6e01b815ea6b3065c0ab52678802499a9abc6190c2a004c1ec53558a264d129a9c0c926a300dc006534f8f821ef432c534d8f76178430e534b8c761caa9a4c59b0b7e4d0a56ed34905ca0b8456e534995a20bbc58943118a4e1edc14e83110dc24d1e1a28713262621929a2c36907454cd62429334a6874c440b9531d8c0e1eec98e4149869e181c0d44145829205140065341806601b2984c5ff2612131299ec7b30b2a1cfc2ff933d0f254cfe2ff92c9267b4bfc45e40df85fa06dc06f8147030124b6496892f123d4cee0db82f7063a0d9299cd3270b114cde3508622a66b0df41e85333806600320adc53f09d105660ad800702b14cc61b3847f0baa4cb4990861d07d214fc1c6532f86fa16c4212532d8b5216ac1c6532b818203c2994c86306894c8623f93210c394c9e25484ab0d521632992c36707154c069808344a647071c0fb53218786117298fc36900194c7633f8462a63700cc0345319a5fe203298bc52726214c563e988c8a6271f3448553118bfe203c49188bea6171654985416da5ca05b2987c92310694c2e2df930a84cb0c24132530d836e16e40338182a617148c24985ff09824c2645f88a9924622a2462c7d1118a17fa982c2ef26094c1e301845ca60b168c0ff8409107222564638894a6070a5c371834525924c0643092ff925e24b297ec3e90b1145ee8bd855b22e9099616f829704960d1497e8264909b248c42652fd909a248c43152fb8a8a1ca297cc13d25ef2284402c90110094bd6163917c9c0f18fc3954e05847e0bec0e38e071c0a0d92979c23f05f6071c10752f18c7e1b42977c90d109d4bb63528622a5d7071c17d827aa5d30bec11f8364a5cf0df41ec52e5902a0d143e88868a5c7087c3d08684a5c33aac7548364a5bf1e8433f52dd863a0b4296dc26d25b307bc0e94e4d9c9639341b252d79112228296ac80925a722ec48e52c785e24b1a968c36b07f11e5e3d985c90f2d4b3e3cc8706873b0da41ce52cd912623c440952cb8f6617343cb52c98f661e5a963c7b50b4e0d140b98863258b248c40752c38f721a3c960c34511de23c443352bf9142495648089189b1b24bc45947c7925e226235ec8a50d7a1f1c47d4bc184ee0752466c8cd0c3d1d063e087bd0f76364c3348d8c8e6b1ef43dd87350e6e1cf43a08db2977f1f043df8bc11776189c5df473b8d4e495239ac7bd0f761cec6a087351a951cee39d872f1a7d21f645d887ca57b1efc30a860f0d5a13bc25e8d58a577109c92f52b98a26046295bc01500194ad6063800ca5671f043dd867c90f321e448b889e91132404444482d896e4a5a3e4c7c910594ac63e087bd25214abe3e1882503894ab63e087bd08261962955c4b72553125c953c37b254b496444e52a3802e00323f7c9150fdd4a860b1813aa53f13c424c529d8d621abc94dc251251a125a94cc8bb11492346468861ea52f187c24b88d191a2228e47288a2a52b0f143205293817e0032948c4110cb14a3e24c8253251b229445d8848a4e3187c9388252a51703447355289802a03e2943c16301b54a16468861ea507097493c9281838a210c93fc915104949f693c927ba4e2187a939c7bf0f7a0d741ab86d324e609e293cc25d04a149de48a87dea4eb492c44452738f7e1ef426a86d0a4e32344423c8e5108d49be1fd9262a4db193475d525fa4be0f9a935c61f0856234c93283e6a4d30d5c1a782d0a4cf0f9492d8376a4cb22ec4465263a4be0f92930c01324a5497e3e28888a4a34944443525d87ca0dec92dc88524b3245443752578f7e1eec28886fea4ab1efc3dd85150dfd494e018800ca4a3245c43c47c58f8a493e467861ea49b144c257524b9202233a924c42b07cd491e23b82330c561a3a922c39b079d) (ReplayFast.packedGroup 6 0x1efc6da86150c1e0d741ab93d885073a943e087bb0f7a36dc4d287bf1b6a0d741ab828302120034008800f002609e466e86b1272e3a82727d3cf1e210b5e00780c100190a0e75287bb0f82037454b89a50f7e08cc14186db0e021a7c3538e4f001e003406082d69c9f1ef43dd87c11b6e1efc6da86150c1e0d741ab827d09d24a2a141c2331d4a1eec3df87c11b6a037454b82a90a6a06c401f87bd1b6e2694307836306ba0d5c737800d0022003c13c8cdd05060604428cb3b0b4e03349bf938702410a0e3de87bb0f8236dc1ab8ea5134a39bc006800f06ba004413c8cdd05d621443df8db501ba2a5c154853503621ec430c836306c2065c05d89f11dce04847278e1f1bae1ff414180a50f9a4e0e43283449dcf1f043dd8ea5134a39bc0068357001e0d74008827919ba037454b87bd019a2cec03080630cbd39be3dd87bf0f8236d473786e10216369a752c36300624e8a737c0c505ad214677387c10f760d741ab8011001e09e47528e6f04b6337216bc7bb0f7e1f046da80dd152e0aa429a87bd1b6e1ec4307836306ae0d3c05f938303021ab459d87110b4e0bc448389090faa1f2c4288921050e1dac18482d6a7bf1cb42c58daca7071ef43dd87c11b6e1efc6da86150c1e0d8c1ae8357017e031c062827d09d2060466e8d9f27061ac473553db86ba0d5c13d53d989de09fc945cd9f2516337298ec7c10f7619fa792c7c10f76186498e86829d1706c409280b3115f1ff448687e68fa3367c0778cdc8203130c3e888ae81bb00fc06e93d90f821eec3de8db7134a1ec400693db00a6032c59d81af0b4e0bc49bf88150fa224a43b780ff8f7a1eec3e08db70f7e36d435786b11b3e03a466e40dd8f821eec3de8db70f7e36d43d880fd01ba040407f80c7018a2e2459d8da704661c1429386e1053a0c4c7458f251dce04cc098929d0e22244c14388598fa621629edd3d9007e1f043dd89a506c60d5c1a7800d006200cc01a805302922cec5c493db27c208cc0838da70b964f7c3de87bb0f8236dc17885a7035e1ec41ab834f02e2203440a87d50fa2206449481910ed60c3416bc72d05ae35129f0c7bd0f761f046db82f10b4e06bc3d8860f0c0e0c4c9f08171101a20543ea87d1103224a40c8876b0b8a1cb42c68daca7c31eec3e08357069e4f7e09882d11a894f764978850a7b71eec3e087bd1b6e1efc6da835d06ae1ab4358827d19b94f6630a836306ba003c09640dd8c1e0d8c1ab80dd018a0602029c7bd0f820154029865ea62306bc09985c5262205c26c7c7c10f761864307836306c20d5c21283ed007200ec1f58dad0172060c0a48d8f13e22cec5c4807b0266388a9ebc7b112421dba9eac91127a7231c40053d184561a429e7cdf1075a3bf29e6c03900194ea631593a8a797117422d87c10f76088433f4f2d9e163c642158f2ca79303049a853c787f619629bfc2f102e53796358937e9bc737946f153ad8f821ef432d53ab8f821eec9d5862727594eae3e087bb275635aa9e2c36106ba4c8a9cdc62927354f0e9df88bca78317fc3f4c7fd121a23023e7c7cf0fd14efe4978818a6e3053c00647dfa6e222aa3e1c0bf01e5013644287c30fbe0132776c3672779378e7768ef70762378a9dec01707194eee092938702e54ee642288ff922e23fa9dac36303be044404593b4a76f0d8c9a28113011a4ed609f8148a7671f0c41281c0a7631efc3de87bb0d3e1bfc38086d309e20a0412a928d892a4a3412753a3806605221cac39506f137966f283b727454ebe05e89f0a75b18b45f653ab8c522f3a9d4c02b1bd14e9e3de87bb0f7e36e43e08db70c3218541ec8d710c4e00a46f453a58f7e1ef43dd8db90dc236a29d1c3ad1e1519263e087bf0c921eec6da8a9717da35ac316802d1bd14e863e087bf0c3218541e88640a5171ac4945539f85261c129bbd37703854e763e987eca737009c6f4539986c20d740fb53978f7e1ef430a860f0da61b6435184e6a72b18641b1836100e601c401880baa72706049c8c0331a254e3e3e087bf03e2190a9c6c86f06f5232e465861ea4eb187c93a83e2a7170ddc9c4d37703814e1e40789230ff54e163e788ee9bcb37946f183ab1bd14e0e06880cf15ed4dee008800ca6eb032c27748338fa620ca9b5c7c10f7e190268ac7bf0f7a0d741ab86d9071a005c00c82789a27031400649dd806a0032476c03b001908ce9b587bb0f7e34543e08d130f7a345c3d886150c1e196c32c823311da17bc2fb852d0a6214d46848cf914be0df427284e70d5a039458182f10ede24843e5937d11d6277411a869091db08cc3e087bd0cb21eec3df8d151a2e1ec430a860f0c0e4dd406588ed0d5a1abc3588d091946139407480ef0822297c58181b10b4e0bc49bd87cb101e24840b7876d025e1624688855d0abe3c529bdc7bb0f7e345415481b10ff60482476d37501964dac3dd87bf1a2a1f0468987bd1a2e1ec430c836306c223b458181af0b4e0bc45dc876f067a248449487cb0fa223ac40a869102e611ec01f80bd13b923b69ba87c10f7a196432d936b0f761efc68a8d130f624dec38a890b0f9a23b49be89dd270308d423d8690a6ff0bac3b7537b85520a8c52f80e319454dd611987c10f7a196432d87bb0c1e0d8c1ab937526f62c0c0338184a6f74dac3dd87bf1a2a1ef468b87b10c2a0d8c1ae8bb90552)) (q (ReplayFast.packedGroup 6 0xd5c0508b3b030606144d286151be2027c71f80370dc22a5c0148d6b031e005c21283d1089a0fe40a18094831f1eec3e0836301ba183c1ab80a11676060c01b9363031d1b8606e87bb0f82028459d936306ae183c1b18185134a0384006464986ae037430783630f761f040508b3b030a1ef46db87bf1b6a1abc35887d0854706bc092938702dd079e107865a831f2694006414586ae0d8410780a38f821ef432f40a18f7a1eec3e08db70b4e02843e580a30f621efc6da89211bca3374178876f0d5a4f6a07fc0371a25028e05087cb101e1ef43dd87c11b6e169c0d780dd0f7e36d430c836306c202f44f880ff1b3e063c35686b119ba028c9bf804118ae071c0f38d6b0c9203a40a241e78f761f0430c80a10f964d3c07f8d9f0c2a4e3c97340a38f821eec07f8d9f101e185430780cb0146029c277418f8f821eec05087cb12421ef46db82f10b4e1ec43b740a38f761f041b1835d0c2a032c0968a97019a337430c836101ba02f44f88d6b0c92028c0e3804118ad05163dd87c10c320d841b180dd017a27c430a835d025a375c0148a9681ff1eec3e089210f7a36dc17885a70f7e36d43d886af0edd028e3dd87c10c320d841b180dd017a27c43de8db705e2169c0d7861506ba05cc6e480cb005204b454b40a18f761f040d780dd0f7e36d43d886190c2a183c1b183610ff624240508a970a6a0aa409181210196033c05e8d9f13e200a46b580a707b2028c27740a786fa4d3a051c6ad0c4a1c52050c0dd0f761f0430c836306c24ebc3dd87bf0f8236d41518da70a4e22fc40d87bd1b6e169c0d780dd0f62028419a829d0466040c5c485cb0bfe065405380a31b91028648487bb0f82028466e87bf1b6a0a8c6d3852703ce22fc431881b0f7a36dc17885a7035e03743d88357069e0d140a280ff0e221b8411981031712172c18685ff1a8a0b4409787cd031e029c6e441e78f821eec30a836306ba0cf4118822f17da315c09687bb0f7e1f046da87b101fe079c38a42a38f761f040508cdd1212218c3de8db705e206bc06e87bf1b6a1ec430c836306c204140838b8904660a741898345028a03fc07480bd1b3e27c42968231045e1c545f68c5703cf18949e241458c2a0d8c1ae812c8143218c40d87fb0f7a1eec3e08db705e206bc06e87bf1b6a1ec430c836306c20a8c0a28a9703ce17a42938da7020a041c5c4823306260d140ca8075017227c405088188507138c14140a18f821eec19b80a1032a04145c448198f761f043df8db503ce149c6d385e90ff6051454b82a310c6206c3de8db705e206bc06e87b1020a041c5c4823306260d140ca80a51b91079e3dd87c10f7e36d43fd8145152e18541b1835d03ce032c09647cd917e206c3de87bb0f8236dc2d381af01ba1efc6da87b10c320d8c1b086e10466040c5c485cb0bfe063c03a80a3017227c20f3c7bb0f7e1f046da82a30f7a36dc35887b112121c543fd8145152e22fc30a836306ba079c09642839b1e00320f3c6250f761efc3e08db505461ef46db86b104aa0bc42d381af02c203744d287b10c32183c303836306c20d7405f80bd13e24d3c0f38d6b275611e40fb85ff037a0054944800d04d6363c42784d30f9a2044492816f0ed604bc2ab93de83cf186430a83d9002e0df407c4145854606bc29a80cd024103763de87bb0f8236dc3df8db5007e037454b81b10a6a0aa40f38cdd10a239bc3dd87c105062e2406e8a9703622694307836306ae21940c0812f0066051441a800d1a8a247c0a3830d0faa36b440c85c5032121963dd87c11cde26940299292906b1ef43dd87c11b6e1efc6da81e719ba1ac41758e6f134a1ec40198145001a35140a38dad0b321ce43b5482f8362169c066937e8ffb4da473541e78f821efc41a86430f821eec41a861910ca18541eb81db03ba4db45f687fd037a1eec3df87c11b6a037454b82a90a6a06c44d28ee713e2009c118812303ce1ffc478882e9dcf18641b1836101763b9c930810d26891ff63dd87c1106a2fb41ae83570ffa09e29b6c83526da2192647c1b12775219606e86488ffb032c73787bb0f820a0c5c487bf1b6a037454b82a90a6a06c43de8db7134a1ec41ab834f017e048400687fd00661f3416888651a8a0b941868345046208b44f8804f18ad20d63dd87c105062e243df8db501ba2a5c154853503621ef46db87b106ba20d406593a325d6315c17780bf024204443fe81d70f9a323c4328317044a0d129d1c835269e1ab40658e6f0f761efc3e08db501ba2a5c154853503621ef46db89a5017e048400687fb00aa1f2c59d85a705e24f5a41ace6f0f761f041418b8901ba00fc307836306ba0d5c13c827d037a4e3c0e386ad18ae4e8c41a82330222001c0628181167601c420993e0a79f1efc3de84d10d461b4241ac7bd0f761f046db82ef05062e243df8db501ba2a5c15481b1007e1ec441a53a38f7a1eec3e08db718ae0bbc1418b890f7e36d406e8a97055206c401f89a50f62186430a83d91ad6378c1cf93a3106b075c6478317044a0d1443187cb106a07fa9d1c7bd0f761f046db82ef05062e243df8db501ba2a5c154853503621ec411981df06263b9c4f8822f00524a2e1a2812310ca3c4648687fc9dcf18641b18361011202ea737c7bb0f82037454b835d06ae004400780131cde3a8613c93969cdf1ef43dd87c11b6e) (q (ReplayFast.packedGroup 6 0x154062818e93e30dfc1c08d1493df1efc02787c10c81013e06e87bd0f761efc6dc89a701420d8c30a860f06ba0d5c0278181030a00cc0968a9b13de35c43138de9005227d402c8d1293df1ef43dd836301ba0d5c307804f030a060401989a726ae344a485d39b17e1013e3dd87bd13de338406e87bf1b72269c05083630c3218541b0835d009e04b41ec8a9b1ae24e9c3138de313ea242c6f48149017600b40188bf103ee031c0e5800c93c3010462c490b8f7a1eec30a860f09ce27846d1404f8f761ef44f78ce101ba4f3c0278d7101421ef43dd87bf1b72189c79089a706c6186430a860f0c0e0d841ae812d1bd22a6c016802917e227d40fb93c5017a02ec0e5939524c2104c06285539e321624742855b1b65013e9e7836f0f761ef44f78ce1167e06bc06e86ad0f7e36e44d380a10f620d8c30c86150c1e181c1ae812d07ae2a6c0a482a90a6a00fc00989f11afe4e5423985a5278a2fc4314939b1e421c544fa89091216013c491890d001a224446080c5080a17fc74283db0aa616246d949f1a79e03743df87bd0f76183c303837d0826368c36880cf0d42397c7398e590b0e15646d949ef8f7a1eec59f80dd06c618541ae89ef025a2a6a4f7c7bf0f7a095406e93970db21eec6dc80a1019a398c31380a71ae12796019935c93c3398c77b84b91e41271601a929290a31a8c93940dda75a27149a787bd0f76269c30c860f01ba138c212885125261ef43dd89c5269e186430780dd09c61094428814901ce2782428c7bd0f760d8c307860706ae0d3c01c83ed00760b440d481831a96214459f40dd938a1efc3de836106ae037436c49e1953627849be89f493c31ef43dd89a72526005c9d093a6938b4d3c02b800f137b1ef43dd89a72525269605087bd0f76186430a836106ba07dc1eb8bf112434ea46b848998c5207dc5f8484f835e0bc4411c5a726be4dfa40cc1af26c105260a493ac8e23144c089418f8f7e1ef41ae8357001a0e0c00c82790db105260a4818f06d20d841ab820f0e22205606092b68fab06c4154853502424f5438a47d1918e20523adc69f0c451c4668981cd839a00649cb4149a4d20522141c28316722c5409b8aba85071f445b981331a810526307818f06d21efc3de860702921c442c586a305061b4c36884a3001a07349d647118f7a1eec350875885070d5c1b08710829305243de87bb0d421d6a0a4c60f06ae0d8c0c187bb0c320d8414186e11a821f5405c814913c22dcc09988188fab1eec3708d410c1e0d5c1b181830506063c3ea8e8d07f23a042ac87cb1d050fe61b483f88fab01d43dd87bd1a960bc42d38d410d5a0e3c05087b10f96208c795876b0ab6154c48f8f1d0faa113444c8d2d08da10e2411c3690abe157478a83f9889a0fe23e5c369018e1a8c92646e19cf23b741638eaa85071ef43dd8b3f16722c5439c8edc831f1ab43dd860f06c60d5c1a7828303061f2c01c818f05a2218c43288230dc21924045884f16722c5455d81371cf1213e1ab834f05a2218c4328851109e4f3c3e646e186ae0d3c168860f06c6060c05087c10f76084434186e1134a34b43358e1312423a1a4d2c60f06ae0d8c0c1834f05a21b843e087bb04221a0c0508e79026a36243358e131243058c73246e18f821eec108868301421ef459f8b2516722c5433586e090470d5c1a782d10072218c43280750f7a1eec046808f0c92208c59f8abb16722c5439c81371d1921963de87bb0eb9218e3de87bb0c1e181c2c685890d521d62411c357069e0b4442881af0f7a1eec3d88d4b1a822dcc2d382f10ede171418b81331256064c3e9c7d3104521463dd87d11cf1213e3dd8d4116e604cc7408e830ab23a323e5c7cb275920d696086909033380c711809f1bb1203e05087bf0f7635243148bc48fa304d40988b868f9b18643078425269d1f2e14183690f821ef430c861506c20d5c01e820f256219641f5938f07b20e7a324c7bb0c922b92370c7391e6919263de87bb192a32247718c6885074d3c1ab860f06c600ec0c781850c320d8401b80b9025e00041b480a10f821efc3de87bb0c0e0d3c21293cf05064cbc32d820f0c9206f436986a10c820e842c382d302b2041408782330dc21f2c3138db919be27cc59e8a990b4e0bc406682970a6600a415147cb81421eec3d889e5163229dc6918cb9036608d406682648dc3181c30785870c320d841b180b90f76384478c8de91c723c84799809f0ab227ba324c6c7054f0da431142838c1e186421293cf06ae0d8c0c781850d5a0da43df87bd0f761854303835d069e1b649d6838b0da24bcc1e286a1025a161c1698283054e36e46d089f317de2a642d382f10a5e033c01382a505450a9e1b1835d0c2a04b405087bd0f761ec41538535055219244fa86e113890a9e05087bd0f761ec45458a25153614b415386e18c522ee2324c0a10f7a1eec9cd8beb17c62fc45e28739019e39ca141c0a10f7e1eec59e8acb137a4e6c507418f8f7e1ef430c860f06c20d5c9a7842509c61f2c36c40dd84ee083a050c64901ba02840c78e1681434d3c06e87bb0f82028459d936306ae183c1b181850f7a26943df86e10f9a0a0c36c47cd8f761f040508b3b06ae03743078363030a0d843e5c2770e23083c9d646e18f7e1ef407580ed0db1063e9a787bb0f8218641b0836301ba02f44f886490c1e) (ReplayFast.packedGroup 6 0x1eec5c5814500a618641b083630d0602ec4fa807b1b260e6c05183c5124202fc08c8079192a075c9bc47d581460d7402981450d060f14400804f06ae183c30a84e504f61f52400c7bd0f761efc6dc8a9b0a6a0aa40518053028a1a0c1e289210196028430c836106c602ec4fa847b046a06cc312838f0f62181c1a784910186144c9aa81211b52044c3fc8801035224bc46388b311e613ec34785bf0cc636cc2c084608fab1eec3de8ce11536028c02981450d060f1449080cb0c4a1efc6dc87b11b461acc3ea4921809e1ef43dd83630c2a183c1ae835704fe04b44f884ef19c22a6c73580d11b451a0e3de87bb0f7e36e405086830c522fc405193988d07028c2a9c04f1e5e3a743de87bb06ba0d5c13d8ee104ba33820a2c7bb0f7a02843df8db91ae2189c0a2936b1bd105163de87bb1ae2028c3df87c106c618641b0835d017627d40158bf10c8207da051c7bd0f761efc6dc89a701420d8c30c860f0c0e0d840a28015017627d449080bf001a028c6b8936b0c4e38e404f8e110d064e4401a85531e41028e05187bd0f76269c0a28015017e003449080a10c320d841b180bb13ea11ec0d980cb00a6013c3df8db90f621854303834f271e0f6454b839b1b52149c55d81a9027e0534081814f167e352c3828db305c6063c04f934895774e3c05187bd0f76269c0a28015017e0034490861906c20d8c05d89f5009e1efc6dc80a117160464149818f013e01e464a81d717e2074c0e8862901d2384402b838c952f4e3c02980a30f761ef430c836106c602ec4fa804f0f7e36e44d38d930746041428e8b8b00f6063e71f8e390e163902051c7bd0f76269c0a28015017e0034490861906c20d8c05d89f500a62a6c01480271ae22fc40f893a7152e0e6c0c781d7276a028a54bc0bf276e028e07980f106fa4f14051492180a64e3c49049a589ca12dc6d14921809e37c43de87bb0f7e36e46f4870b1bea14749cf468380a61ef43dd89a70742144c02941458f7a1eec1b1861906c2051416bc0bb13e90516029804f0f7a1eec3df8db90c2a183c1ae8357028a00fc00882d71ae21a0c73587fd078a13bc485cda3115b1acc13e8ce08ffb013c73587bd0f761efc6dc86150c1e0d741ab87fd04fa33843598da309d21fb635392568d071ef43dd803f05ae35c41b1835d0c2a04b454d809d00a6013c3df8db90142183c5658b3f019e368c27783c51576242a16bc7bb0f7a0d8c1ae8615025a2a6c02787bf1b72028401487ed1be21a0c6eb41458f761ef41b1835d0c2a04b454d81bd009e02843078357030a0b5c59f80cf019a368c67084ef028a01040218c591afe071c1be8bf126f224820a2c36f0f7a1eec3df8db901420d741a78dc90fda009c6b88bf106fa381405140538f7a1eec1b186190c2a183c1b0835d06ae02ec4fa8053028a04b40c28a9b167e0b5c0678da316764cd49a741458f761ef430c836106c602ec4fa87c10f7e2cf44d288ad028a1902456c361069e1eec3de861906c602ec4fa860708c6088c0c741458f821eec3de861906c20d8c05d89f5167a269454b87bf0c861894065836f00a6028423d8235036636e43d886150c0e198c792868f03ae23bc68b88f1053a051448787ff115a4cd46d1852d0e261c5436d93a50d66147c67084910242130454d85a101c62cfa59ec6190c2a2cec9c783d69677014c3dd87bd0c320d841b180bb13ea1efc6dc80a11ae2189c9b58e391bd2027c7084a978f761ef430c89c58f821efc30a83d11ae219046f142d79c02375c04f8e1e80a71ef43dd89a706c6181c1a78053171606a4752939105ae2a5a029c7bd0f76269c029800f138a1ef43dd861906c20d8c05d89f50f82181c22e8d9300f638cc718842b0cfa38ea572c413006a01aa029c7bd0f76014c59f803f0c320d841b180bb13ea1efc6dc80a10c2a181c1ae812d15362a5c572836f0fda35c459d802717e22aec70f807b1b264ab422e4b3b8f761ef430c836106c602ec4fa8053167e2b9430a80a10f7e36e401f835d025a2a6c1b787ed1ae20f5c54b87c11bae2aec32147ed8a6a11ec11a81b30c4e00a405983bf0fda2c96436888295cb1eec3de836306ba18540968a9b009e186430783d109de35c46d18029019e375a54bc04f0f7a1eec30c8615002600441e889f11c9e35c2029c7bd0f76269c5728053001a018c0308a9718b12b9605f80030f761ef41b189a70c1e0d5c9c94acb809e1ef43dd89a706c61854307835d06ae032c0968181153600cc00680c902b609f46d180d119c12aee065804f0f7a1eec1ae8357167e033c0668da319c20df413f81c700e52a6659f80cd19c12a5e3de87c103f2197a4f9c0cf0b42323a341c04f0f7a1eec30a860f06de12f434149f1809e1ef43dd87bf1b721854307835d06ae09fc27789ef99c21acc6d1468389de368a0c7c7bd0f76364c0508c950cd61ef43dd8d930f823254341807d1c75037647980a7918e1faa02ac23508f602ba027c04f0c4a037435687bd0f761efc6dc87b106c6186430a835d06ae04b454d89ef0faa01549cb83d10292029c0088278814f1eec3de8a9b134e0d8c30a860f06ae4e440c08b3f019e368c27380c70a260034752811280ab27bc05387bd0f76269c4f789f10f621ab4027862506c60d7406e8615025a2a6c3df8db90faa183c1ab8da3071a033c59f8181030a)))) (q (q (ReplayFast.packedGroup 6 0x2186430834495970d14436886a9233065c04a43a386d20e8a467c0c51a890e8e22c83a2914b187c93888d3119e22ec48088a512322b2c24c4b3b806e2cea6c3c4f51b0315646bfc3e711c34b5c24c44658c3e492c470445f88ca181422f4d6b8c9a0f8a339c64b0ce520f6497883c9acb007c6f64d6389e22e22477c47b0bfe230c47888ef2701357e1b686229aa304249be80929a9f0db46a6c6a90c45352e2a6925e81431efc3dd80a11b22189c6a8488d8e924b4c44642d78f7a1eec16b4d498cce35026a2c19726b534b63de87bb0b0a1a943ab4d158a9a344e15f928e967f1efc3de8d6d0e623592316c70b0dd118ae3e08b3f0c5618b43148d4c8c571f043df8d8b0c56353a5eec7bd0f7615fc3ab490391ca240a48dc8e512352f1e00680e702252e6e3df8b9a967f1f043df8b3e977f33b476b4ba18f7e2f745df4b9f9e163cc427a8f2097372e7c5e38ba10c4e2e6a676cec109ea3ad266fc64d24d5209630f9365104933763df87bb014236c43148bea9577183c303858d0192161a119cabb15321ef41198abb0e66343a64ac7c10f7a02846d587331a7531de2a68498938b1f043dd89c498eb1ef43dd8d851b0e1cc46c04c6f8f7a1eec6b18d5f0e623582635c90111c131a632587890aba1f1262cc64b0f121f1262bc7890e912fc6327855f07cd1f163a487c512312fbe0aa82bf24e12fb62ae8b88973f1f043df8b9e97bb18a468f4bdb8e924afc24c4bc78c5218ac6374b9f99162e7c3168c6c978b03140cb811897170a0493847378e6e1cf40274b8991a2126259fcbdb17ba189c5e346738f1219ca59ec7c10f7e31dc63a862718d52cee0cb809a91bf245c46f4b25884e0f9a46ac8d50c3d2b2e371874895771ef41198ceb0e6233b254cc73f0e72013a54bc3fb24e919b61d583768cd719b433580a093eb01ec03e8b5293e3157c4f7c64f24c527862108658938b31ac6a886691a99200e09283bd164a200a4dec029045e010474546c38d86188a490c0ed06020612473c241017119c6326867107c64994473490b8bae1eba456c5dd0a3d226633786290dcd0f56247824901750f4e1e9861307a9219624285ab0c391a3e3dc868e90c71b3c2d9878490031ef415b86cb0e4d06160db818481f70bc43b640f581f6000c07a47fd8a72176c23f861c8fd70dc423884088fd317fc9e181948f6304dc39c824b22391a0e0d782e3026a05ba2a9c65727790fb62948120870306cc02185a502e50d8e0d782ed008205ca06ec7b50b3e1ad43b740a3855214d4029c5ff0fd20482027c0dd009e0e0402980311379013e027835d06ae1eec3de86150146183c2778da30f7e36e445687bb0f7a0d8c1ae8615025a2a6c02780a30c1e13bc6d18381134e0d5c73580cf27262cfa1c0c0a30022003c49042d78d4a1d6206ec7bd0f82196430c83610146014c3de87bb134e1f0430a860f06ae109406e844d073e0f649c781e681bb1eec3de8619138a028e02980750f7a1eec05087b106c6186430a860f06c20d741ab80a30c4a063c1c082d7006200dc0c18b3f035e02f44fa823508f64e0447988c70fd602c402a80431afe03741f6812d153600a40678d71266a368a06ec7bb0f7a183c029838105ae00dc1ab83630062060c59f861906c21efc3e080a3017a27d405081af00ea1ec4312938111e6231c3f58055008231640218d7f000e063c30a80dd0c864cd497980f887db014c1c082d7006238040278e6b0f7a1eec307803706ae0d8c0c18b3f0146063c3df8db90c3218541b0835d017a04b46eb89f51536009c014804300822fc46b88d7f18b24cd497989ee8703013c3de87bb0f7e36e41b186190c2a183c1b0835d06ae004c00c8017030a02f413f812d167e27d46708a9b019a39ac6eb86b30052368c1c08d7085af1ef43dd89a7001a02fc1f6804f0f7a1eec3df8db906ba0d5c73582d712150fb63de87bb06c61854307835d06ae032c06e812d15360b5c6d180cf167e2b2c0c242d7809e185430780c709d103769b580a381461ef43dd87bf1b72028430c86151d8a189c1eb8d708147014c3de87bb134e0d5c1a780a300320374006803700720b446a586e1028b218c43240dd818a02fc02787bd0f760d8c30a860f06ba0d5c09687fd030209f454c8a9a81471ef43dd87bf1b7202841b0835d03ee2fc4314855280a71ef43dd87bf1b7202841b0835d00a6028c0a280dd031e226471c418f8f821efc94a40dd828a014c02787bd0f761efc6dc83630c320d8434187ed031e0b5c0a28dbf01421ec4312880113c20fb401f805501ba4e024f0c4b1014605147128e2f009e38fc4f887bd0f76003c07380ed1ba237f454d8b3f0052009c02089a5a7120de2400c04f028a38fc05187bd0f761efc6dc835d06ae368c359827b19c11a0e0a28e2f009e38fc3de87bb0c2a183c4d28e3687db1ef43dd804f028a38fc05189f10d062e2c4d39293028a37f405187bd0f760d8c30c860f06ae20040c18e23167e04cc0218db31afe0fb421248018f821ef430c860f06c20d5c01d87d5841e109432f4683828a028c3de87bb134e0d8c303836106ae0d3c0d480bf272200346fe813f167e083c4f041458146014c3de87bb134e1efc1b186190c0e0d841a781450d060f1405d89f512421f5440081a9020a040c68b8705274a37d404f8e191167003c9c848018f7a) (ReplayFast.packedGroup 6 0x4ac49d04d659aca3c326a8c36b06ae1f043de865b06c2196420b820f0c0e186498e84630072076c0e4800d1aa2077a9f4c3ab26cd4f9e33d87aea7cb0ac439453e38366230445f87cf1e2202c419e8124a7c3182c30185430a7a4ce29efc5a90b194f6e04893d4a7b300641c453d7844608e40ee53d5865606a29e8c2b902594f163548583019212b2318c70b0c614f0e04d93bd812a4eee11d80bca76f10ac1f153b5874a0e829d7c19d043a026a9d5c53d02594ea64c19328a74f0a040ee53a583e207729d1c01f1eb14e7e8f58fa9803e3ea29cdc58301924ba29ccc2f305a127961b689e4a6a70db49a9539585f608dc1b252df843e4b7a9c9c70b0c694e4635086cf0ebd4e2638586b8a703147c089537f822214f428f537d875a3dda9bcc481073d4db60f881daa6034c043ca5369a49e187c444929907c6125421384f10739398e2ad924f0c3e222494c8e62a6cb397c6da536389e24d129b0c367003203fa9afc01124a54d762788494a69712549a4c3a509e20e829a1c3fb071938ce71983e680e7144c9aa83a108fe0e8497483c90ad101be039800100dd4cf635484ad095614042b45335888a4af2997c75f0eb20ca44854e059c0a0f9a996c2b10e4d4c9e22283c7073d4c560ed863d0d014c4600f8fa4a61b144c1d04dfd874a37f22bad2eb095915a62b485750c394c0e0098388a5f7134425592eb80060e32974c6a9095d38de24a88a1113a222492c83e31c6e0dca973c1f525b70a240ee52d987ce4b5c24b4f89a2d6007c7c452d384364b1e0f981daa58312ec24a4e598ab6396295fc2a910d54af61e0839ea55b0f141cf4387802e0e1a94ac42b07314a064108344a4e7226c460526b878a0e82934c53b0e4d49861b38622a4b709741275257874a12c499252519c261e52926c49724970fec258838ca48f0a0479ac1e103b93cae1db8f729e4b1c2c35d4f1d8e16097c35d4ee39d1a3b8a78acdf50c3d3c2e0cb80929dcf156c9314e8d859a3a32771c6a10ec21d7c3d0877506c909be13792d89dc3109c93a4ea584be093a74ec48901753a3616783649d0f09c40ea4e858e96188a741c5bb060a0612740c79f0cf939ce10d8e6f83da076a20fc41f071939ae425824e9bfb37f41cf4e6583ca0702731cdb507ce397e2788e049cb30f9c96b8db49c9f07840ed4e41a53220aa71fc22103b538ee22c839e9c7312ec12f928c9c6f0e94719c427073d1dce35087730ebd38c61108b3a9c5f12e46ec4e2584ba4a041274e238066004c1b3800c9c3f0d9c99b4e198e16233447f86e89c2f0da499b4e13918a24da708c3a5073d381e00c838c9c0b109c9a24e038e1612ec35d4e0186d236e26fec42707c537d694c84949be323446da4de9803207526f2d25107c5376695384949baf00cc060817502b937461b493909b930f8c92d83729b7f212c4474db980224e426dbc55b07cd36d62ad84989b631a349c288c0978f08ec05d4bb989c63bb24f9c315260526f605f8bc6900714cc401492f835e4d0a0b6c1af02d9248e0d79348922f0c3c99e491588f226f2051c1b10145208e0d78822921b1ed45dc49018b364c4247cc36d264d23de06592bc91e314bc4f948e5835e4b1a2a9c3670aa50fb60d883ec8fd716743f540fb8f6a03ea46cc7b71bc9231e3dc93d091771efc9a5488185664ba2436c7bf1c0d1c563db87148e271edc3894171835e05c20b7c1af02dd05ce0d781728f271ecc3c947958f661e523c8c7b30f2102b60d980ac8ed31ed43b440b3836602ca057c1b3015d1a2e3dc868a8d231ee434841258362049208fc1b1023d04860d88120823b06c408e41238362048a3b5c7b50ed51dbe3da876e8ecf1ed43b3476d8f6a1db2346c7b90d192176436885c907721b441d481790da205a42fc8c71101208646388209097217c425480b90be202a3fbc85f0fed202645d88088feb22ec3fa47dd91761f7244dc8f11135224e4788892907f23c441f483791e220da45ac90d116922ae48688aa90ff243443f4855921a215245cc92311712246491889090b7248c42d48b7925e22da46bc8e511f1201e47288068fe723943f947e192021f82469c91711b11f5e48b87d69193245447b48c3922a235a30fc8d30c3d17fe46485fe9183230c2ff48bf918217fa45ec8bf0bfd21a645e85fe868b21a41a2486790ce0d12490c36724c106460d68190832706b40c940b1836602c20cac1ad03290186030892092171eec48548638f7a218a6d6c7bf25f5239e0dd88e695cb004c572438b80320e2a06ec2eb01b92f0600a8bc080ab06cc02a46838b361a0a6d5c7b92701369e1b3932c9b4314fc99a4d9f890a4cba6c8c2b325d5363e00a92da8e8319ac3a040bd837602f205bc1bb016d02ee0dd80ba830306dc0c0438986ce0e2205cc1bb0171060e0db818287eb0dac1fa469d8f821a721c3c367070d0e361b3838c89570db425544a986da12a2253c36d094d36263dc9246870b0d9c1c243a186d20e821cfc369073d12b61b684ac895f0db425743f186d60fc2096c1b902590fce1b583f287ef0dac1fb472b8f7e1caa3d7c7bb0f5d1ca63df87288e4f1efc39347258f7e1c92391c7bf0e4506a60da81a88f5b1eec3d647ab8f761eaa3d4c7bb0f511e9e3dd87a68f0b1ef43c243d583760f5206fc5af01bd3516180930c90d70d142ff931510d5)) (q (ReplayFast.packedGroup 6 0x1cd416987368f2303fc11147358e5a0d5c1a782d315321ef43dd87348e6f1ef43dd8d1b1ad21ccc6b347359a461cc4690470f8e1e1cb402787bf0f7a1eec1ab834f0e6e3b5c3858d6d1ade1ccc16987348e6f073439686150c1e181c76893cf0b0e147c5df8c6e8e1f07343968625009e0d5c1a7870f1dae3aec7578ed10c9e0b4c39a86e1275a1cdc1058e0d08024faa39bc357069e0b4c0e6860f0c0e1f544288b3d0b0e375a39ac7c10f7e1eec68f8d231a3a1b7c5d081d719c51c3e76b872d0f7e1ef43dd8357069e1c2c6b68d6f0e660b4c68f41cd8f7e1ef43dd86190c2a4ac40e687351e1a0f3c39b870f18e2378c7628ed70e1635b43978d6e8e1f1cdc63286150c324ac439a8f0d079e0734356860f0c0e316c3878f3317ba139428f8b9f1aca354a387c70f17ba3b72315c62b0d191c3e62d8c710e6e013c39a86150c324ac478683cf039a1ab43e087bf0f76183c30384e50a3e31f46a98d5d1ab2355c2e4870b0e1e19943148791179224cc0eb885519e20c541434c7d839a319425b8ec098b71cd478692b11bc51cde39a8f0d2562378c39b92b319111cde39a8357069e31f41698c710c2a18649588f0d079e1ef43dd8c5b0e6e348c3978d2098b73224229873518fa316a644cc711912192c7654c899dba31f61ab834f05ae34b41684c71a5621cd478687c10f7a19641fd93ea98cb4ac47574c638e161b925eec6a917b9318628984ae9737192c30f4735809e1cd495886190c2a0d841a78c61044611349c78b9a98c31f043de865b0cb2105c64447358f821eec225867c839b3184768872d06d6013c3e087bd0c1e181c1b08357069e4eb45c486590d46105c39a92b3041e088c01c92d10b1620540e680fe8e6b013c1b0834f0e6a112c22682228e6b1ef43e0865907d21cb41ab834f05a61cd41fd92b11e1a4faa630c36b1da24cdc76e4c5b9c8600847894b8986d6188a4f0c4b71e292716200927482a7054c99947ed821e026a3a0c983117919ae43783788c93156424c40a18ab22e22027c0a106d2013c311418f8dce015e4819284809f31c402787bd0f82196402b841107f649b433592751d75019693d824e80af015c757404f8f821ef432d865901421efc3dd81db00ca10840c7804f192605246328ed0831f063c0328c711da2387c34f8144831f019405081db03be1f043de865b0cb21efc356818f0df636441d0837d0c92324463186b318fd192632487ec831f1ab43de87c10cb2019420880a103be4c740c787408fdb271463e474186d2186430786070d5627849aa80c7074211841be837f01fe23e20c7c6ad0f7a1f0432c8065014210440ef828103b631c432d86a91b223b5c0c787c10f7e1ef43a08c8d1922318c33286dd0e161acc30f8df51e411d060c783fb0f7e19243a0870b0d623c647908c5b0c9a0df49b447418f7e19243e08c8b18fa19941be92850742240c27886e88c931abc3f640658142077c14081db00ae31c43e087bd0cb607e432c87bf0c2a183c03286491dfa1d0478087891bce3c0c64886a909ca364463e87ed8d6a31823a0cefd0f7a185430787ed0d4a1bec77a84e51e063b7c9a28d8b07d21d043988c83092631fa6f3c6491dfa1c2c77b938f1dbe389474c46498d421a7c78187891e01019605081db00ae1f043de865b0cb21efc3dd860f0c0e0d5c1a7804f1926319477e86a10d46052420b806500ce374416985870c91319635686b11b2231926c5cef50c1e181c77785870ab21d026c1c3e90b0d359679084b71e5d354628e9344998714741d049e18df6144c35540578142015c3de87c10cb2105c0ed836f0cb60da430c861506c20d5c0ef820f03924e3c1ec83a1073e04344f04c8986c20d5c10749c58d62316a0a2cedd0f123b5a02bd31d01420dbc3de87c10cb2186430784250cb6017c032805706d200344e28144990b193493a49c58f7e1eec30c86070a3a1c149a2810919090516050836f0f7a1f0432c86190c1e109432d806500ae32241b4800d138a0d5c1a786ab018a0b440a24c8986d24ad24e2c36f0f821ef432d865901420da430c860f138a1094105806500ae4a4c59e4c85812611824e2c7bd0f82196420b865b06c20d5c4e2820e967b0d741ab8ea0938b1ef43e08659082e1a7c3508c710cb6028459e89c497370f641cf4b3d86de18941b486190c2a076c0e481c707b24e5c1cf80bf13c30fac00649c5a71e052479987891e611d063df87bd0f7632246428c870cd31ccc94e4213907a084a0f3c8cd11a618d204cc10f013102863e080a10f7a0d841ab938f03ce1f0405087bd13c24e82050cb9b0c324c74303845b01423c6c7838f190c3218546f383d707622712315d3851269028698e8ecb1736186498e860708b6185405083d7138902865cd8619263a181c22d83a51d6a10ac0508b3d1d8902867628619263a181c5cd845b0e823ad421583a50c9a354431583b1014219a46618df90e62497a661c7bf0f82362c1b387bd0c2a181c32c865b1c3e188c21086a90d4a4bcc28f8cc31b061ac436e8f3a9aa331c430a8619079e4c743038b9b08b6378c4e24c71a63a3b2a3eac7c10f7a1864307836106ae1f52636c035082e0fd25cdcf0d1aa24ac498e8c6c8c572e6c335862a98db185430c83cf1bc635944e2c7c10f7627143358c6d0cce31c29f5c61f10ea3abc6f183769e1b) (q (ReplayFast.packedGroup 6 0x13a0e5c1cb03b54ad615781dca56707c4958c2b103b94a7e2a2854107154a762f0929386521eaa936c5d306ca14e429b838a8ffb1ff42ed838b0a6e0d928eec019071a0fdc9ec853f0baa16a423f83649e770e7c9a28ebb8ba63aea799c48901793cc605f92b69e5f10041bb4f2d8bbe4f52790c55925b13c6e3a0876a9e3316e40c24f1383aa0acc0e84f0d876e0dda447c80b111d3c1e01c83f50cb6103434e4f0389161a72780c22103bd3bf68f483ad23b93bde2d883649deb074417d81d29ddf147408a4ee388fa1182770c7010e0e14ec3954edf8bc21eb276ec5e127cd3b5e15c81109da30eac1bc4ecb89ea3962762c30305b53b062bf92e89d7714e44324eb588620f9a6c8cd9127c93abe2d584249d57103c1e183649d43178c22f846108fe043c1d04e998bc617943424e91847e0bd416d4e8d897a0de273cc1f10c8d393624b8e438fee229a716c8a70929218e00c82ff0ca2218c1c64e118cb6197417f85b70f0938362408679047a1a726fcc6610cb637d6243869c9bdb14dc6f3c5db06c9378e2bf83f69bbf00e41fb4dafa65a364637886229b171bdc9964d6d8a761ca26b4c0c70a2a1a9c255486d857621b26b3c0cd07d9359618482972651356698781fc9aaf177419486fd0f55351e20883f49a87152415e812c9a5b092405e4d218a72151c08a4d1f801e03c268ed387024133b62a4872a99bb286c5d380cf157d335e1e68646992b15fc35483f7000e12b2649c421260532463498680991b16ac2d884ac991701c4035824101753226349865c98fb07d414581dc809f013c9ca4073809e01ca63ac04f1dc531c6027933c8ad3013c2b44c6f809e3a32432c04f10c91ff602787fc98cb013c9984881809e220262dc04f26751876027932086cb013c30e42db809e0d9216cc2d9068e0b6a35cc1450d712fa625892968f231e445c24af5999a292c0678af4962704cc5894bdd90ea23ea5edd29911f52f0e9bb8378977f02ec0344ba189764a5a5cfc31b0f292d2612f8064967f0a042788e38967b4bfc3ca4abb963e2ddc0988d26953f2a7c5a6813516912a6624d858892330154487c7cf102523de0f0863490a3234c47f8635248e1ba2407c2a90a6a1c4c34787d5a70a243a3e6c01903a11f0694c84968f7f4a641f38427253e4d123dec4f125764d123ddc03712311e4669f8131166d1cee2ad84968e6f4c4c45f4735896e0de202bc05703991c3e423824e8dc300cc0ba80708cd3003c0ba80c101f1186601c809a8c1f1e245ed4607807616041fb449f8e622dca24ec03508260fd21b9c3d907410d8643a837886bb18cc46988cc86af13d478a434f8db61e4a16bc017071108ce0c887d30bfd07363c486e4828b2324465404f839a3aec3708145009e4d3c1fd8ee10c9a3b2a027ce11009d051675a82332566051402781cd05ae3cb421583b11bd90b5e11992b3028a013c1d28de30e6e0fec6428eca8467073430c86072795051602783a526d5013e3e087bd06c20d5c0a2804f0cb61964210938f041d052613181c2809f013c7624145809e3b149a783fb271e1f043df864303c21ef432d81f91d5e4e2c748404f839a3aec0a2835d069e0b5c027849d04660dcc76e81d702910dce1a782d706e61f043df87bd0f761c04353865b1dba05246c88ed11d821efc3de85590c1e34f43588d3e846712740a2835d069e0b5c1b987c10f7e1ef43dd8ed1093e1c04353865b1dba2a641198ec10496183c6c881488c1f1efc3de87bb19ae33643348cda893f013c0eb835d028a0d3c16b849d02923b7224ec14506ba0d3c16b81cd0c1e181c39d8586869f1efc3de87bb06ae0d3c15f82d305a21a943ab86ff0e0215342c184f105024a3c760435d86c20d741ab834f25c10dce34f8d5f0f7e1ef434f86d109623b049d88eaa828b1efc3de87bb093e05141b986a10eb21d5c36886d3057e1534258825525363aaa1b9c49d093e0dcc3268ecb0dc3013c1108e2d003a377a1b9c04f0f821ef41b08357069e196c32c83fb06e60d9c210820f003249d493184270ab64acc3c88e7886e73b4475784b710de0dca0a2c1451db918563518d5e893f051476e8ec10d521eec3de875906ae0d3c3ab858305a112760e68eba82a74e9c12741498292203c54c8cdc82931f043df87bd02922a643988d431a8e18a45e141498f7a32540a4862917d21ccc5de41498f7e1ef46d787331a7905160a9872d0c4a0734027821106c20d3c75d8ed70c9e1274768870f04463b2c0a2861506d205249ab8031001a2aec24f9345084e11962328672893f1cb439a87bf0f7a1b84351849f0da11b8639687bb1d8203fc2ac86e11a811cd61ab834f05a5185639686190c2a183c30383cf1d6a116c9e7842b0b0e147c6768c748e1f4d3c1fd87bb0f8219f421381cd1d76193c93a449d839a3aec32787c10f7612743c48ecb0cfa109c0e68ebb0c9e1f043de93c724e912763859285119a240c46986e7248e18d20a9c49d1d5e127439a870f06d21cb40e687bf0f7a1eec307860706c20d741ab834f1dae1f343858d6d1ade23dc3998b3f1c9a347c2c6800f02a51f360e687cc893b1cd438783690e5a1f043de83a10cb61cdc21086ad06c20d5c10786230716127435547378f821ef41b083570cbe4f641c48013041d1cd6768870f06d24dcc39681cd0c1e181c1ab834f0b0e) (ReplayFast.packedGroup 6 0x1b2c07a8b6716aa14bc06782a111512e06a3b884d13fe509435681bb036a06ac0db81b9128a26dc5538d3d0b8a0a0c3d98b810d921b2c07a8b0b15d2165429782a101a222a6738855f0aba395c2619455116222a46ff936f117a02ac0924b81836a06dc553831b0b8a06ec4db89ff0c2e0d6c209849d0b321d9c48f892725fe4e143c987950db6198c39486251b562c3c31d947315812136a1286ad28ee185c1ad81bb036a06dc0dc8135026e26cc4a089f71a7a0a0c39f85c3061e213455c82e50ed2247c49392ff270a1e4c3ca86db0cc61ca43128dab156a18eca398a9c909b06d40dc81b713ee1b2436580f5155e2a8c0688e7084d306d40db9477284a254469e828315660c3450b86ad03560b0458982c70d921b2c5948af305420344994884d04d12cce0da81b7166604c45c049e3836a06dca3b8609069a1eac141861706b61ca450b81bb0d2618ec31c94871be6009c01689e2a90f06d40db8ac902622d0aa41c75b2905521601382a5016605a456554838c2e0d6c39481bb13be06e453386930c762ef4a39c0271be737dc6f987891bd534f6304834d28e52e0ea3b8b831a791e46a3b81b5036e1e42a40c30f0f25329e30b835b06aa184406580cf019a09f42748ca6a8ff04c45794b83836a06dc5c14b5ba8ee06d40db8ceb16b604cc57c547d88c60fc235ec25d0d7a1252a3dc1b50372000c0895479806a0fda428c70b10a13b763af875d0d4a3b72a3bc1b5036e056473b44658c961192a3ac6a70a2a12baa39c75b0f5551c6349867ea8df08d43464db1846a11ec6d852bf8a6a4afaa36c7890dd5515601a841707ed243e48780b2a80300a460d4e2180ee38829a3c2a52801238647083e4970f15649314739855214d49a3449f893e1ce43998b86893f127c5b54f17a6de4e74a2a4b9f836a0e6c2258b610c4e3c5a59bc5d1173d059e59b847b046a21ac1a2816727a6048259bc235166d51ae11a853505520bc4a358b37831a062c1a280a727a62cdaa35c2f10b4e11ec11a8535055221ac2ff8189273a01540b180a2862726240da8b6b036e0c6c189828328c233aaa34d3d3014e14cca2b54678c2e06d415282a116862d64366886ca8b3185c1ad81b5127224ac3c986db0e4e1ab43649458a8cb185c304835b069a1bcca1ed43d0e4d518e0da895f036e0c241878b5f28a751841414f3d854a08c401383452802029ca29478f836a06dc098895f28c20a0c0dd89c308f60b8c30b835b03562004394932d288a2e143ae86250d5a3cf43b5892712524e14462878f2759518630b8609069a1bd4a1e932ca8bf18241a6945d8f5e1eb4a2dc6a50ebd51663b58b84a8af00a423c9455824a514e0b180b2a803009c1189401024951461cd83d6a89f1b3459453dda7ba0a12a26c1b5036e04dc09a87391571512e0dd81b5137e08d45b65449836a06dc5b781331621104e0da81b70825511e0dd81b5137e11ec2378b6d0cea2d924ffc1b5036e06e44ff813314252cde02a816302412cd60dd81ab036e06e45868b37166a26ec5048b3305820b143da82a9046a11ec56588f50d192e0e59a81311705511609885a71709285e0da81b70372285c0988a088e6f1edc15485350e6e1c4aa21c29b25034a040ca4b718a3a0a4c08b4b13836a06dc39f87330f2112760da81b70e62104e5898b708027104c009849d07ee4ccc6328388a88313d4960488d8c9a0b1c2af8bf10f1222326f2c42b264a0e341d283fb1bca4a528b1d38f06c91dce2d58772a1330e7c9a283a509e24d5a848d091213212e48b15091896e12ec8484373a85a0dcaa1fc805027103a615a80e91dcb150c0964ea39dca0974751543da66e1eaaa1dc5250b8e17faa1cc0671e3150de15b86cd0e5550d612080bca867135c26e8364a86310441fb542f85263c02a16c3a108fe4d12a15c2fb04f108de1818237041d50a63528760a84f0fdc23e92d0a84b1a843b8875e904f234c413542389021a72a10c20b27da1084431c65d10c61982a0fc4d31dd9507609a8250a837000c0009358a83317943d5441f8026107a6f6c3c32649323623e86a9191a1aa49748ded0959505e25c84968997132c28284a887170d9c1c554159a8e17541fb541383e21912a08c281251d503e27881128c1f192c307540d836a06e4062940b85260442323c1e10c8d50260dd81b5089a0252a03c25b04a11c460da81b9018e1c42a02c7170da5500e0b78191277e2032a00cf1127054ffe199833527fb34740b953fb85e21daa9fcc1b5037204426e2c0271b894fde06780cd17854fd615982ab03b94fce17d82ff0cc14fc625e93ef876e1c2c1bc933b0c694fb6008820b03a92a662d485d315314fae2ae8498a7cf00dc0cb88cf018a4f3e0aa93cb8b5e06129e3c643056e1b0413e53b78556074a9d8c64d276d4eb611a847b0d1d4e861b4836b0cea120422d48af855214d409188af01614e5e29c851e87ff0ff41ff88bea72b157424b538f8a7e14dc1d0538b8e0e1c04283872aa6ef18043068460a6d7082410182daa6d3080410382daa6af1254952d2a506f14d3e22384570ffa0d9499ec3c307414cee43a88daa66700e422683f48ffb0da41cd87fd27b216c41c553319e064de434e5321873e4d1429c83d8a63b08f47068f03073d154e2a986d8a607114c1fa52e1851a077a96cc7f710ed4aee0ee83250556))))) (q (q (q (ReplayFast.packedGroup 6 0x14a429785350a662dfc5bd8b8316ea5194a338283159651643968b130d921e120b3c1b528ee0594098895f142e06dc0b3829b05520a845af8b8316b2518414181690f2251143ae8b1301f624a448f92ff02d617245bf86f713c61e3c599416b837606d4a3b81650262270c0d588c508f61e4c59986db13c505a630b83550c22200436594290f09059e0dd81b528ee059409889c305c6285c30b81ab036e186c4338acb26520d1441b8893270a24ac962946916ea059c79e816902d621aca2285a50b422aec5bd865106fa2ccc1ec8625106905aea3b8165026206d45a18b750376270c171861b06be179c0b5868d166618f434e818d0f221db424f86750cee27d45bc418d837606d4a3b81650262270c1718a17036e194c3288a9f16ee01040ff836327ee10220b5c075036a51dc0b2813112be18240db861b069a198c21a8b7908c60e6c5bf85c905061eb43d786a51d0a1d7a0b4c1ab02ca0b8c9948167159624ac43393850f9e06ec0da94770262270c30481b7069a05ac05785e70082010c54f8abb0cae19543c88b330eda51bc396849f0cc61eb20b3c1bb036a51dc0b2813113860b8c0db847508f62aec5998655153e01046ac4165a8ee06ec0da81ab036e186c1af81b913122dac53389df02ca063419c831317061edc29a8169284a34f4141831b02ce34ec35786250d3a198c3a08d2b1c1a319c114807910ce20fc10a4741835651dc0da8b6b0376277c0dc8a6706262e0c3db8535067205940db81691312509469e82830636059c69d85d1031a11bc03d816b045e308432987910b4e2314494876e82d7219c43587cf02d602ba0b4c1b914ce0c4c5c185350f6e0ce40b281bb13be06d45b5898928ee06ac0db83550c2205a469d946b02ce34fc18d87850e2b3a141414169836a2dac4c494770c1206dc1a6816906360c5c1418c670cee1b363d692ed0f5d05a60dc8a6706262e0c29a87b7067206340b281bb13be06ac0db861b06be1abc312869d02d22b2c417892b1842010470a806f0ca21e44358c5a70edd05a60dc8a6706262e0c29a87b7031a05940dd89df036a2daca3b81ab036e08bc1148c2118ce05a432a86770f22349c14185a70ede11d42e887408d5f1edc48687151a7e244c3298acb045e3082189c339031a05940dd89df0372299ca3b861706b606ac18986af1b821cac31288351a7622ec5de80271bdd1abea3b8313067206340b281bb13be06e453381b516d626240d581b7284a34f414187b30d5e34ec11a8167159617bc297892b1a621dbc3648d3e8d5f06d40db94771312509469e948305050ce60c681650376277c0dc8a67036a2dac4c49477035606dc1a0829b05520a845ad8b831956518414185d106721b2c36687911a62169c29780cf0ede208c4948041008623146108abb08f6195469d43398372299c1548b8305362d6c4c486171b5d06360dc8a671312185c356818d05360aa45ad8daf170506361aa86110d5a063469f87850372299c4c486170672032c0678d311a9a13a219cc1bb13be50dc610822f02ca06e4533947703560ce42fc85ef0a6a0d8c5c187d106260d1219cc3550c221ab40c68d3f0f0a06ec4ef9437184206e4533898928ee185c0da81b7122a346c19c85a50b422aec698837d1a9a139219cc1bb13be06e45339437184234741b1418d8376277ca1b8c21008208bc0dc8a670b4e0ce45c185350552063406593ff11c9063619c8b830d5e34c43588cab0372299c154818d0376277ca1b8c21008208bc356816528ee185c1ad83550c2209fc27781bd06fa07fc68d946910710ce635681bb13be50dc610822f067234ec3da81650372299ca3b861706b606ac3958313117618e45de8d1b054a51a41a2418d8d5a06ec4ef9437184208bc19c8d3b008206e4533861706b606dc693806f031a2e0c45d8dc5177906360dd89df08ea50dc6108041045e1ab40b281b914ce06d45b594770c2e0d6c1aa86110d621abc29a82a9195634c40c680cb04fe13bc0de836f260906362d387b511ca063449754378d5a05940dd89df0372299c30b835b06aa05a43c885a7105e0cf41188235177a34ec45d86551706349c3588535008632ac0e3827f01964ff2417c1690f22169c0dd89df036a2dac304861b067234ec32a8d2708ea010c41787cf112602bc203807500f201ec1ed8c671a563a2e33c8460905f06ec4ef81690f220ce469d86551a4e010c0b281b914ce0d6c1aa8813070220bc065827d19550ce62d387b502ca06ec4ef81b914ce06d45b5898928ee185c1ad81ab036e51ac23d8b830e560c4c3128dab11e623d49c280a71596521414d8bbd16b621b4a308d1b050614cc2e888c082d305940dd89df0372299c32986571a76349c02185a502d2204c0b980cb06720334655433986b60d5413e41698376277c23d82350c12186c3e78893270a0154203868d00ea10c41ed866308c234aa0b2d47706720cec176816905d205941788c21195634fc3298d3b28e606ec4ef847b0372299c30b80b31d16029c297853511e634c45c186910c4a50daa39c1bb13be06e40118a669ce31dbc23a8740906b08d423d88349bff06dc0dd89bb161a51dc117823515b6194c5994df38ca21272448c475008622f44488406915306d40db9477284a21345c0813312aa34f414185c30f6606ec4df859b13fe1ab40d581b90d92) (ReplayFast.packedGroup 6 0x1bbc08b411d88f611e45b6863916c1029603c94770c2e0d6c0dd81b703162e040b2872b014a07a44ff89b7023a062423d8479161e18e45824189837606dc4db8ac1004e08c416280b0823b06ec0db89b71582009c11882a5036a2a9c1ad86170e5618940d5835500ea01ec0c48b0906722c3c3dc8dab106a23cc47a93d3106604740f580cb037a098413f8ae88673182430d86390d26330c23142c5837606dc4db8ac1004e08c415281b5154e17141ad86170e5618940d586110fce029c9ce8f1110fe23cc3488b0f0c722c146dd8533077e17fc092836f0b2a032c2778b0a83d30d6c30b807917021cac3129477037606d40db81b9026e26cc4fb8a9d054a08c401382c5156a18e43498aa91bd60ce441881e8867306dc0dd81b5136611e40dc89f70a66182430d80a710be02c41de8075071e10cc2318aac858b06d40dc81b728ee01e409b89f7037626cc0138231054a36ac47a883303d10b0639f9480814b51dc03c818b06b6185c5c0872b0c4a029443682c1037606d40db89ff136e2a9c5878b05046a11ec6d5802911e6029c03b80b085830d6c30b807917021cac3129477037606d40db81b9026e26cc4fb8ab5155208d423d8dab0a6600a447980a710be02c401083bc831706d40db9449026e2ada0b2c0790c2e0d6c5c08726814b01e430b835b036e02945888b811175029603c94770c2e0d6c0da81b7026e2adc42688ba80f351dc30b835b037606dc0b28951161a26ec03c8231046a2b2459980a5170622ec31d816b8eb61ca2052c16500f251dc0db8b0d037626ec11a8b33014a0cf40dc8a090a6a048c0b280791bfe1e440db81bb137608bc56d9477161a08d45998655163e168c23a833b068606d455981ab0ff63c444c188bf0eda173c0b58b228153062c9e08122814b06dc0dd89bb04622b241148ae3045e2b6c0dc8a0906b6186c1af80290152029458b863d03ee1a7410582211bf509a629a82a925150636304834d0cf605a674287ac80f306dc0dd8165137606d4559807700f206dc0b28b0d28ee06d4559830d037228244a881ab06aa18440b4872d05821e1469e82830f661744134843482d306dc0b281b9141206ec4dd802300f206340db8165161a06d4559830d037626ec30b835b035602c4053816906722e0c39382c5100250945798dc305be0d1219cc1b7037605944dd818d037222bc5044169836e06ec0b289bb031a02c405381b9141205a44578b8282d301e40db8165161a06d4559830d12a206ac1628339068a0b7c579831302d10ce60db816512a251dc0da87b30e2a370a162c1b9036e0594504895105360a845808af328c205a203cc18d036e05945869477036a2acc18681bb13760b142f38339080e0a0c03c85fb01621f8c24f92ff069d17ee0dc81b7141206ec01189ba893f0b1419c81b702ca2c343c882e50f6a06d4559830d0372282430b835b03561f940538983068a1da415486ad0e4e2e0a03cc1b5036e059455981bb13760d7c1a6807500f22b8c1118165036e06d455981bb137601ec591807915c651dc2038283058a0ce40c68b0d0cc619e459b862b1665101e0db81b502ca2acc0dd89bb080e2c8c24f807915c619eca2f449f82ca06dc3c882c5036a179c58682e50f6a2acc18681b9141225440d594431602518421acb8305524a02217c8210329101e0db81650f220b142cf8b29036a51dc2d18abb0bce2c3417287b5031a2acc18681b9141206ec4dd8951035601eca218b0128c22e0c15488670f9e226c05880af005200fc58b8d9f1b420f6c1c7843886731e440da81b702ca2c344a894770c120d3439687330eca0a0c3d5875b1d9d0b160db8165161a1e4417287b5031a06d4559830d037228240dd89bb12a251dc0d582c50e660a0c0b58b2300f6173ca2192bf160251845c1416b8e5a18241a681b5036e51dc3c88165161a1ccc14187ab0f5a198c4a8816b166a0c4e3768622858b06dc0b28b0d05ca1ed40c681b515660c340dc8a0912a251dc30b835b03561db448f892912564bfc565829b05520a845808b8315e6518414185d10f26231436d852f289e1c9a0c6c1b702ca2c340da8ab3061a06e450481bb13762544a3b8617035617ec2f8847508f611bc55d8b3316461954328879115ba05ac3b6892b15960a9414d82a915922c045c1863b1b2105aea3b8609036a06dc1a6872d0e66059e14186750f590596a3b81b502ca285c098816b031a059c19a82c528c62e0c29a83130f22511407d89251e22048ca3b8165026206d40dd89c3142e05ac0c6816706162d4c184843516bd0c4ea3b8165142e04c40b5818d02ce518c5c18535036a06dc187828306162d4c1848b5f0376270c17186090356186c1898b3308f6127c54f865716ee010c2d2833911e6029c44a88c5015e101c217807507b62de433d8460867306ec0da89c308f61a443148338893f11ec02081fd1072029c0598435804e0ce60eb8b42862706d40dd89c3036e19443298b7700de010c705418d837606d4a3b81650262270c0db87b90f6a2ccc5c286510ca62ddc03780431b7905ae0dd81b528ee059409889c30c1206dc1a6822f045208d454f8b531666194c0b5867728b905ae0dd81b528ee059409889c3046a2ccc0db822f153e194c3c8875d093e3b6a0b3c1b528ee0594098895f05c6285c0d581b706aa18440b385e90bde)) (q (ReplayFast.packedGroup 6 0x189c49c8aa90f2a1e4c1be86670dba0f3c556839b156102a6a3b8079004e04d409b807d0b8602940da81b9036e27dc15485350f6e06ac2ff936f036a06e40db89f7037626cc011812280fb06dc0dd81b5136611d423d8aab0ca22ad2013c079036a06dca3b8027284a01f409989551a7a0a0c2e181bb137e166c05289ff0a6a1edc0d580a91122157c2ad93731e5102a603c947700fa04cc0da81b7004e50944aa8d3d0506170c0dd89bf0b3602944ff82a90a6a1edc5b180a901f6195454f82ed0082323c0668b5511e2188c3638b6681f706d40dd89bf03562db4a25847b02c902a60da81bb004626fa03ed47700f227fc0dd81b7136e008c0da81b728ee009ca1289451a7a0a0c03c8aa70b8a06ec4db86ad014a27fc15485350f6e06ac03e80a9161e03ec19d822f15a219543298b071ce2104a07dc1b7035627fc0dd89b7036a2a9c2e280a9161e0c6c08e847501f637cc58340a9846a11ec08e407d836a06dc5539477004e50944a28d3d05060c6c03c81bb136e27fc05287b7035616642cb859503d6104c5838b0b161e195c367823515a22ba41738268804f01e4a3b807d026627fc0c5947700f202a403e8133036e165c5838595161606ec4db8027161e02944ff807702cd062e0db81bb004626da0b3c1bb036e26dc23d8235055214d430b861101621f9c0538f1111e604946d580cb0c4e13bc1be8b04815306ec0db807928ee01f409989b7004e2c3c23d82350b8a02944ff82a90a6a1edc0d585ff273a008c05480b0804f06ec0db807928ee01f409989b70b8a02944ff82a90a6a1edc30481b503560d340f580271582059c2ff88c1118a4e749b7889312520984568822f03d22c1c328818b08262b74396873110d60a0c18b87ad0cee2b82130c1eb037606dc4db89ff055214d41ad835506be194c20988d915d2071c13f80cb024a00a40fb863d160907a60dd81b7136e185c30d822f008a02cc204802906de2c1431e83d8831707ac0db86550ca22b743b6841282cf01e4a3b807d026606dc0138ac1037626dc05289ff05521edc0da847508de11e45838b09160a195431e8ad1031608bc141831b04c203ea013d47700f204cc0f581bb036e26dc2e280a513fe0aa429a87b70c1206d40d5834d03d211d42378b071612194420980270e5a1cc40b34027826606dc0dd89b7035627fc2e281eb03d211d458386510826195456e80270eda2494162cf11024507ae0db85990b2e104c3288b0683d3009c118811d815217fc9ce80b081f706ec0db89b7035617c423a8b070caa194456e8413159624ac3b6407d814a51dc03c89ff055214d430b81bb036a06dc30889bf154e166c03e8b41004e047414180fb04c211d423d8b6316da19543288a9f0eba0bb40208e1b11e2323c210937516cd04760da807d168206ec4df80a500f251dc304834d023a11d423d944716c62db43d787ad0ca2516a08ec9ff036a06ec4df8027046206dc553859b12aa0aa429a87b703560d543088f17125617fc2ab811c831b18a46d5407d836a25540dd89bf28ee06dc30d835f00fa512c1178229153e2d3c32a8b6308ea03ec0c686770d3901f603c81b5036e2a9c2cd81bb137e0294a3b89ff055214d43db81ab00fa0a0c2e181eb16c207a413080fb08ea11ec2378b6316da2d9432a86511c1a2a7c2098b4f05da1db418c93a881f751dc03c81b5036e0a0c13085c3154e166c05289ff0a6a1edc0d583550c22231449480fb08261e143b086a9194e028a130c3550c221cb43c2849c83d306d40dd89bf0356189431e81e883d700a423c81659e2e17fa03ec079036a06dc553859b12aa06ec4df80a528ee27fc15485350f6e06ac0b2807d0c4a06340f4c8ef16d90636304834d0d261b3203ec1b512aa06dc55381bb137e185c0d5861b06be06345b6869d0316198ca23867716ca21a42ff8b4f0f8e4e749b7807d087a515c1c781e8831b18240d5834d1b62198c3664165836a2554a3b807913fe0294304834d0bd615542e085bf16ca2da40b2818b16da07ac3d787ad0df21bf43af818d03bd07ae0da81b7154e06ec4df82a90c2e186c3318b9f28de23cca3481e987ae2d820c5c61b06be19d434e4165836a16fc5b485eb12aa18241a6862502ca1a445b686930f5e062637c862282cb06d42ab81b7154e166c4aa83550c2223ac4c1811d81f6104c7428784814b01e4a3b861706b606ec0da81ab036e06e405281330b3604d44df8a1312aa2dbc0b2818910da1cac45d8b610c4a04745b6944b0a661ee46d588f328d2231414d85c328a62d6a0c4c16500f251dc0528133036a04d45b789550b3606dc30d835f0d5a509469e88a90506104c2e1849d05e21dbc48f92ff03120cdca2587950c76198c34e41898d5a0294a3b8079026a04cc0da8b6f1152104c178859b0ede249c9c2891f25fe06dca1289551a7a0a0c24e85c302ca06ec4df861706b6062419a87930db61ca4312863b023a1a445b641898d5a0294a3b8079026a04cc0da8b6f1152104c178859b0ede24ac49481b7284a255469e82830f6605940d58acb03120c545ad4189836a25540dc8a13037626fc30b946916c218fc6c8416580f251dc0528133036a04d45b789550372284c0dd89bf036e2d040138165284a34f44548283093a37da0b2d47700f2029409a81b9036a04cc5b789550c2e0d6c39386230de2) (q (ReplayFast.packedGroup 6 0x2fc8524b65818a42125b1c28b03bd2d8606290e896bf031488b4b5b817e42e25acc3ab1f4d2d561d58f8696a703148784b4f83b62d0e0ef828903ed2d060638fa4966b12e425b80bf21752cce00f8f5680db007c7a7405d8006001ca3c83f500da120c05d8c8b06a6051c02e4ae98526077243cc879073101b60018007166601b4035830115d12cce001800728f2051c0354b23914e125a58bce4102912c4e1d68e8c962323543e48148961f1804306845a961b4b641bd4b09897a4e32583c23b05b52c0625b84b9219d2ba60c0806715d101760c0805d15d316bca3c4ae38a6e139a570c42306c92b762ea93de95a321d49328dfd06ed2b0643a929915774d2c1bc4ab980d23a740384ab5876e2ad255bc86f04fd208e411903a956b07945e14ab382c204ea550c2fd05f62a841a982fd05f62efa558c53709dd2ab60f081c281bf037c0384aab8a8e0f62554c01f1ea92a9e4858758954b0a3c551c21f03bd2a86038848900d11d9618e82da8e731ce43b24945863a251250bca1715422a8c09a8b58954304dca3f4a1795d232ac0998b5494271f241088e4f038527d63069377264127ce093810703ba278e0ef823903ed270e0f293ee937f40ec326904093774b44a138de6936f0a2476b81dc92ab4b741688945863e077a4a0c6010c0613ba493c60d0c2613ba48bc7990ead245622286950d01244e0dc81b701e1243628083c9074123be0e1870f8e1e20a2106c32d0f590816106820505b5054e3e4884b02a523ae12e815291cb0eb41d58f5691b3156c1f248bb905621240a9c1c303c2054a457c501074122a61d68378906320c41d048958792224628483a090db13942a180f090cf1934276485f8b5216c41fb484d8ab6505a40cc8191e4920fe22593449077112c9aa48378a0a12aa276c61f10ea20c427648359e764b42419c57f1bc63234968483189e23c52417d27f108649e2276d3b506f113ae276860b09d5208e32790469033235c4144803875619aa400c5590c9e4a5a3fdc25d20851f9e14087870e0d1f96163855d251d1f8e2c580268f2309743c7c2c70aba4a6a3b6c44b0ed30e7c9a283f51d764b423b2d01b097a41e23b0c6030b151d061fa92d107f615349544739896e12e48104737a52e4e3438ac54d07f60fda37ec64d1bc9015e32580568def1ecc4f946e18f7223ba367c1b10e711b360d993468d8f06c440146af8b86245a346c1b10e6d004e01a80128c5711aca1d462985be35922fdc36724d917ae1e08eaa8b4f47741fa45a38a662452051c7b7014507ae23e81ea83d31a8c0f44591855a4eda2c7c4112829155e1508d668aab1ed440c41698d9605a208ec2bb023901e629a80788997169c9fd449f802e138c992449d817e132a23ac00f0dc110f60638c60886b1a949674413857622ea204c3012871101e01c9408877f17849d0434f865e506219cc54510d90cde15e8cec866b0d9c94f43338a76362a185c48f1a590a0e2a393d080c316d4030427f876e0de2134c6930c85098613981ce83d711fc1c441e989a212ac001932483571644300858e831b0a4c0ef418b8a62189c389416985fe0adc0b3c7850c161caa0b2c5ad0f0904762a088ba81f70be43a887848153004410581d0814b08ac347407da0ce41f4215907080f30aa438940278c1206d40db834d28ee01e40138135026e02a414180fb00fa179c2f585c1155a029455c82e50eda249c9c2945d036e06ec0da89b30cc619d4a378ab4814b06d40db947701520a0c03c8027026e04d44a08e8506aa184405240fb836a06dc09a813712820d54308872d289a029669e878480fb06d40db947701520a0c0528079004e04d40dc813713ee14d40dd89b30f6e18240d5834d01f60ccc1858aa102d201f455c876d1252231423d846f156a2ab433b8edd0f5901f605287b728ee01e40138135026e06d40dc81b713ee14d407d833301520a0c1848aa506162a840b4816710760cdc0dd89b3035601f4460938502ca2aac0c58a9f0ca6047455a418b808a07f20b2c1b5036e19440b28ab482d306d40db894106aa18442cc859515722abc74286c30f0905960db81bb036a26cc08ec18d03ae2a7207dc1b5036e51dc0548283014a01e40138135037204dc4fb8535037626cc4a087b70c120d3407d88f5023a2a7c170822f02ce17c42cc859715722aac3288ab502ca1a320b3c92b036a06ac0db85ff0eda01f455c411d836e06ec0da89b3035604742ff847508f62aac32a8ab4823b06d40db816681f70294a3b8079004e04d40da81b9036e04dc4fb82a9037626cc3db81ab023a2a7c07d81678b32165c55c8657155503eea3b81b7036a01e40138137035602943db8135037626cc0dc89f70552047454f80a9050614d44a08609069a03ec55c8653156a36c40b2c66302d10476170822f159503ee052947700f2009c09a81b5037206dc09b89f7055214d40dd89b30f6e06ac172876d159624a411a822f118a2ad454f84750caa2aaa054c0a528ee01e40138135036a06e40db813713ee0aa429a81bb13661edc0d5873f0b860c3c0548ab90b320b943b6892912562314565847508f608bc5558ab50caa2a7a054c027061e01e42e1873f014a51dc09a81b5037206dc09b89f7055206ec4d987b70c2e06ac30d80a90b2e16545558aaf0ca2195c55a8a9f046a0b8441a8acb0c4a) (ReplayFast.packedGroup 6 0x1fb49b9805d237201740038835288e3e4c755c01d205920d6001943700ba491c75581e1237e4a0475f8f9327e200748de903d1c9620d48e0934723591fb63f6805d25ad4dce02e9372a893105c33054478c9a46eaa1bc05d16f544ee062913aa6eb03148845365865e1eba982c64d253d4bde327945e98af192c62b526d8efe1b628eec64b286d40ae34993649c97002c99b405da056392c02e91dd1f4e2da478e51dd9f4e451c79d914ca057392c02e8fa70fda3c76818801d1f01392e78e8bbd00ba491c00594451c96188ca148eb9260a36c435094469e3b01749239445177a002c31180bf1e3a34fca23855b0c9e49b278ec6a1211e36c475cc4b711d639c26ffd2f725411ef63b8937528490f8625c83f525a20fec2a683e086bf1dc436b410d8e9e198202ec10d1d722da43de91dd2132112c3fb84b90196491c005800306be40ac6ff864b28923c7400e8f9d266e3e6412f928700ba3cfa78ed03f208e3d2c99b827f20863c7443954499f364a9e00e90449bff001c7cb801d1bfd40ae005902b0c96031488491031ede442c13f933710e6441c78ec8d71e391ef63de810c9d73043441887bd96d252321f0d2a7282d04363de9247291e12e4086800b0c46000c8da8eb91f22007495d903b235e1fb413f946f10e61cb446b8f1d289104363de948f0f7a193484c84270972524c2ad941711422274444925907c20de41fd8401074a0e8408681dd03be07c4706865d04163cfc13f8ff6a9274fdc22c80c529233dbc00e9026a91f34fc326929f0fda52369f7801d291702fc7b054898d8a196a3dec8310f79521e2c48026a90b07c40e847bd817e2ef430f9299214236d42ad87bca907096c0a954818c963e72721ce43092951fe9f681d303e23fda9e3c0030d264f1a630cc6101b151e68e0864b23753b4630b8ed0a8ef46b432791c09da318442728ed0a8e716b432c546fa36e192c8d8546b887e11241b2841528d315bc1fb405d882e01723dfd2650f7d2aee25b8abaa8cf201409d546584ba514aa31cd8d09fd1e4625b8790a8c3096c25c878ea8bf15643de80a0a54b12dc9528d3c8fc70d34308835505aa1f8a923c0bf018a491aa2ece1103a9516600592eca87712e4a1d54578bba1eb2387c70f16ed514e0a988d4a89f02fc84d544d889a4d12a25d1cf0d42472aa24d1b70d4246ca9efcd8b0d424f7aa23c0bf2159511605f90aaa887116471f809926ca18f41cf50bd817e42f2a1dc0070e6d50e69b78938a1af02fc86b511b818a446a25ac4b5096621aa982c55d260943d606290f4a86f4a14481946ca85302fc84753c7a57607c41aa93c703a50d7e95d936d069a0d7c111502ba05600740628f78906b001c41a5419818a02fc7af5415818a43faa04c01d207544e606291389caf4aec05f8e56a7ff031487346d58d3e1b529fdc2c704a54fde06291049c97001c94f876d017e392a84cc4b921314476062911ca7df02fc809502b818a40aa36ac7170da94f7e05f90d8a7a3157c1f253b79d7e4aea9d9c56f07e54aee9b681f103a64aec0e853a9890a4c829d0d3f5009d4dd63ab83230f5d4dce0629100a6cb11641108680a5cb1b5c36882b71ad9491e923818d25ca35442f193d49d57074c75581dca6971d8c12a86d6a68f157c982c2c718b14be642188c91e494b966a892470122063296cc32d0cf63b7a79ec4b92132109c79e52d7a07a4b3e00e8f92a57f224c3ff529f817e429a940c0c7237549b616388a4a48f0a4c28e8cc303ba0a0c08b51dd897239c288bc8d30c654456179827ca2233c5c8dd4ae188362b82586c401161923ae3e4884b11d543c625e9286a1d3193446a50d3897a428a85cc457088e0d92842c51720fb115c9a2507995a2187a816d03d1d3a46b2810c58528a9349e12d8d26a03740b400e8f7a9f0f156c3268f8697032e041294fa79c9e2db27c3cf1725324d9492f4f3d8ab60f9c96b94169e7719344184f2988aa4d1278bc64d0c3d3b6e2c283f69daf157494b4ed183720d540db835b04f603d25b4c0071d3902661d1845904423c0471f8b69013138de84f80c121f9372671b84f107424d141d284271b913b3e94c89049d934be424b4eab850209540324e9d880e20d2738c8a710ee2aea727c4b9158120c625c88311b55386e003887525321c561bd8715092d20c61d288308fdb001c1d182211e0211643f64e0ba5ca0e026ffcec9106a41026fec2c7235537ee44e81e1276520d6999844d1069213643988a310992d9605f8b649bef12ec24b4df3803e3e8a6f5c0c52221379e158872a9bcb031487c4dc5818a44526e1c0c521d5370644988c09a4f235403287c91a4d2dee0638b7a977b02fc5de4dbd817e42726ddc0c7237936c605f90a89b5f491c1264bbfa4b22efa6d5c4b90cd503560d781b101a9362e05f90d49acf156c30f925f253235961cb8db491774a6445d4d599156130a69fc0bf214134f625b873a961b2c349434d2d817e4252693d24716ed346e05f90d299db097c1284cab8fea4a1a653c0c52231322e943825118c31fbc4214b8389722e0a5e1c25d04b642a25dfc4b71da12ef60629082973f031487d4b85923e22dc2b24b83896e42a25c0c13d16ff20244244b7b817e428a5bcc58525a12dde12d81c296eb0aac13c4b6f803e3e325b6c25b11752dae0ef82ad03b52da61228b4e96cf)))) (q (q (ReplayFast.packedGroup 6 0x2d6c9fb911b09ea2db48168dea87bf213468d93b911760f7ca4184b91c5922ee42684b911764ee468d8b6d004a44e45df913a9177213425c86252772346c5b68025001622ec3118b5307be520c4684b53819644ec27a8495114e520c9e38dc2917721340658b6d004a0f840058003282a0f7ca4188bb2772346c01290f516a613d4816c64d0856187c78a887d252a0dc493a4b6d96b600945b693f716ca12e41f0800728b2446c27a93571bb20eb41fd8edb1ee13dce06291329daf007c7ad4e598016000c45d4e2f818a44ba5b6cb6d037a213425c83e10016346c9768e2d804a4dd45df88d09c3700747b94d2d8d2619025b6c02527fe213425c8b6c9a370094a51484d804a2d6c76b8e3681bf000c00380de804b00945ad86bda2fe071600f8f8a804b000c00583e1038a032c01288bb25da1af425c8d1b1a5a213400f837907563e52696d1b5177e46ba68dc003038a009435e84b916b6467c2ad9417113a496494f46bd838a0f84001800b0196009445d92ed0d7a12e44758bbf16ef007c7ca48eb803e3e6a45dd2bb03e24b9c1aa81d3266e09f2414c01d1f1d1af600583e125da00940e284b916b6000c8d48eb32576468c70d88fb10521af48d348299c960f8235ec25f205903663b8865a804b03640128395803e3e0206cc02516b64512012c0d9038a096c0128b5b1052467a06cc025038a12e41f080d909ea22ec426839481b3071412d80d909721af245dc00b25da46d2414c55b0f2322eca0b46bd9c5e12549ab889d075a1fbc85e40d9897220ac41487f52532211c06d941d282d00960e2825b0972386c3c8882b10921fdc5bb825101b6036409a8025282e227492c90bd06f50716a5081c5295623ac68d8021295e0f84005930527de38fc99b81f10d79346e47594ab038a52841f0872d001638b468d8bbf096e4f7c31148eba94252ac27a8d2d1b6a229c1f094291c9623ac6d84d2da94252ac27a81c51a59395e3268e589c5b000c72b4d2d9a5a0f84396800b0c464f7c25b88eb1c5952bea508d671a7d52b63268d66838b0f84005933703892efe1d58b6789ea4d5a0e2d4a12956071435ec4f51b621af45b341c5838a000c95d81f1017e4b9c1aa827d03a507160e294288d7b12dc24a8bbf113907161f08e4b038a12dc6d841c5a94252ac27a87911bb21f241fd8db104ba1af40e28763287552ae1f0800b25da5112a54c8a710ee529625b8714a12702fc849543b83f219829dcc00b25da0f82374c6d70da20954384824f27721ba2397c7710cc10f8639783e116b650ec00f80c51efd50ee062913696db386c5b64ca78016188c34986450c8207840a481c1194e07e435f865aa7ef03148874e77835e06c406b48d1a7fe000c0628e772576440a1f0c3e111a212e4397880128290f86a52872f000e23441f080c52876192c9fb8453294f008481354a58e5e528e5ad948b818a43f2a3fc1d303aa07bc9b45461851e08740ef529f9d663e3c95d827f234542f61fd8003000e096c0e280db03f2011c0b080711e7d2346468872f1daf007ca0c4b3591d6229a468cb5b0e5e38da3c7c4f509291cbe397878f114b007c7ce479190ee229c00387148f1f1cbc5ad91aa8e5f1e3c3978007114a193c3258790914b1e3c397855d00162344a0b849727d62cd427a875b21791e46a279181230e0f84229802120691e3e3c882c70e5e15740058003114a192c76b80cb0972505c3c788a1113a229c12a880524b2212c01092a106f2094c1d58281253e3c043119031278e40fa94fd47f22993b5e397801f2915229676b88a5253d4d2e27a860e914b0b1c2ae88a5292a511294fced70aba20b46d847918e5e002ca3087912696192c6d8875b288a4a7c27a87e50502008478093eea697157416388a50f2251846d8934b28893b5e25c8ed6a6334c64964472f8e5e52865ad949f817e427aa4ac69f292a4a5a9a5c69f26964a5aa4ec69f0e2e1b428b4c69f22d15256258928522d3211c48d916904a14d2e258928511aa246c0a99169a6961d1a397cb5b0aba505c451949f0aba505c5ad949d025e0b6425c889d24b245a41bd83fb0c4a228c24880cb000e0dbc1f083f70baa52542c5860d0b5a198432c8d3304861a7433a8d350e5e4a128b4c55d282e2d6c4519169293f5264942549d858e45fa8b4c4b90aba505c44e925906f60fec8b488a3025e2d6c003849107c20fdc2ea858b0b5a19643499497250945a62ae94171142201425c8b5b23d20b1ca30878f254245a412a93ed201952562d49494a937232c78a9259072952668d5864f233d525e8d5864b2349396627a842b1cb148b62ae922ca92b1d84273549389ea4fac32788d096b712445ad548f8ee219623a1c7890e850f7e25c88a710ee2354a0b83df06f55236365865ea8bf082c5e040dfa8aa105c10580df27d950de12280baa76f17743d34f3d88b20e8c110839f0a7224541ec4b698e161ada5adc05d16b646045b493729d570d2c4854b5b80ba3aac84c8b5b1e7a379284cc64d230d2d6e755805d16b601747c38b649d573aac02e909896c3002c3118b61278e371284cd09908b24dce81a92f9803a3e2a755c05d289d1fb6349864480bb50dc02e87ed04b6054c0de80071f264be446a94471d554be6a219281803a40f2816c4bd1e4920d697c8ea48fdb01743f6914900064eda3f6c05d2292) (q (ReplayFast.packedGroup 6 0x1c0dd809512aa008c1c7809f037206d430b86090a3e045c42280c50fc602fc003828106b6009430d8e5907ea4b442a68407114e212c1278411026d186e011838f299a211204fc023071e06ec0da86170c12147c4228007012a18441ad80bf09d251ec30d8913013e00944aac0211c69244e1eb9324880f126424b84f51e7212ec736435b80460e3c1ad80c5108a50341adc7e300460e3c1ad88450fc60d6c0da81b928150d6e5b094cc813f007c6f040238046027c0628e4b0fc5027e0da81b902220d6c1b5840700463afc0da81b90502044c278809f266e1f8a422c6170c1206d40dc938086b74fe4140835b080e3afc0da81b9281e3c143048611013e39ec2c4855b1a26009a203c35b0046185c30481b503720024089875b0a3d0d6ea678022826f394c12d8e96813f06d40db81551a2a055a03bd4c70221008e75f81b70372008c05f8ed1002e03cc48984b104aa06d40dc811102260a04278928c80473afc0118e5500ee374c00e8e1d080e521a03bce6906aa0d6c13e81b503720314088811316e20a0427883331cda01dc723825d1d72093c729884511fe18b473088ef078a191a03bce6d036a06dc03b84990a9a055ca698ddc80ef06d40db889f114e23fc425862d04a6398415f81f102aa00040e940239d7e06d41aa81b90046031403b825b04be3a7c7878e0106d238540888113050213c46f7809f092a229c4258253057e4f9c09b409f837606dc0dc84b901a2034c77d89a90032027c07f8e3c80ef031475f81b5036e06e403b8f0f0222044c14084f1049e212494c84990a9a055ca698def026f007471e4077818a06d40dc8111167e044a011c35506b609f4308861709d23afc0dd81b5004639ec744825f0976275c5ab9487080e3882011c6110c2e13a475f81b506aa0d340dc802304be3c3c03b80cd01a6285409882d114c501de12f825b1d3e184430b84e906aa0d3409b807702c71534a614077836e06d455781bb137218243088b290b12101c03b8e3c826f184430b84e90c1206ec0da81b7037212e40688efb135227dc7038137141216241f48407140601ec71e4137837206dc0da89f706aa04dc4aa89fe80470d541ad827d0c22185c27481bb036e06e4a6a84b909763bec6f7816313fa008c4da41638c1206ec0da81b70c2206e40678163142238540998ae50b122922a6ac1b5036e2bbc5ab813302624a6aa69c407006e521a768c6170c2213940db81b901e6005476854cf9c2e1f8c0da81b706aa0d34a6782d3007605523f1c6090fc5532635386229c5353249764b71836a06e45b84ddd9c5200746ee4dcd8042007c6e654d18012188aa66c0c72999533e30483550c220d341698587004d521e30483550c220d34a4354cd8c120d54308834d018a521aa65c0050c45521e1689486a993185c30481b503720da4005836d0222044ca63c2930a3d245e3528916a98b153415f8026a9870b4401354c189b2137c1b24bdd84fe2f7479254bf8b760612a5ec5b109d152ee0f781dc9d8b0064a5981d503da3b12a5cc3350e5152de11c81df06560b6a11cc1dd0472077a922c539248952d612280bca8a311fca2854a38a6e16cc1b2543f806600d42c6522d864e045289bc2ff0f0944ae23e8f23884a16dc32d4ef99df244ac91692249df33be491a855f22593be62ad8559226d23b61b588ec960f0f742cb88bd117215920a5c325160d051e0a5814700193bc624985629ccf031c2544e5b891e528a728ce511de2396c25e8f229ca3399c72884bb1df1399e25b84b91ccd4a1e17e8278a44750fc450521588020122894c2fd03091d96155876498c312ec12f8c611d4939be10c8e6e9c9b12ec7269286a2431dc4a1287590bae16a42c448e38ce61e244714183843e4b82078c0f101ee16d40c1511f8b52175c1b250eda1da447c2ad855d243d447e911855f242943b689491210ab2447a875d17b21ee43b42ac90eaa2f745ec2af855d22d9458e8b18462a96700640e954b18b560fa42c654af8b561632471c7491236238a46fc8df0ce51d862d4876109d152ae15a8110853f0b7c14f485990b224e214fc29f10c1528e12480b8a9431a8c2565483864a08f416d547f8a8a1c8aa35c6a10dae1b442a282b70e513a0622a8e80a83b14240968110a80b1a4c9fbc65d0cb24fbe18185b30f094f7e35184d109554f1e2d485370ba60d929dcd2f30c893aee75d9324a6f30ac408a537588020f92982c48b0cb12dd61798b74a5f70aac15886d2a53f0b4c1908156a52b04140794ebb871a3aec256527f8bb6118277bd325071214dc77b513b878e4de432050d3896e434a89cc27703a544ce2268b7881d7018c0758f18a23700ec87346f78b921bda87ac01128fd42f601d946a8dc306cc3704d4d86d6353276dc36b25d9213e3da884e9d3b1a8c97d4e7180763b6a5bcc03b16f138b60ba81549bd70da49294dc59c2e472a68dceb92365329e17a82d096db1dc43ab4b65891614e41e84b6186d64cda5afc1531ce12d6e00292ba96a7410c468c01d1f311c5645388770e2922ee1b593cc909b007482343e180723a721efc69f2809009601283df16ca12e45ad93f707c2002c4268dc507560de443988a325da1e3c88d484d804a0f7c5b284b901962d6c9fb83e10c4a516488d84f5092a227493f925906f20e944268b5f194e2d82426c02507be) (ReplayFast.packedGroup 6 0xc0c17f84b1245a032c1a88353025a184c05e52bb97f20c340988190a51b11c445e92c502e200fc02180b9138d48b66ba8a27019e30026bac0d3019a28ba58fcd75245a2c6c2ca8b1ea45b165c2ce8b289aeb16842d2859b1ae91fa60d6846f00f61fa28bbc12d06ca0abc2ed81188fd3173c3f4405f8c26016c02f830b0cb5458ea0d80fea24b12141b2511f8b6236841be848506ca143457150f58912017a869c549057a1c9a85ec6e30f253c6e3da85990b861cc478d50b9836214d446250919bde16a424d84870b16161c0a783f4a1170e4427f4f858b96500a363c6f30a761774a1e447b88f61b1a54fc2a1153d3e0e31f83390e521a7c36b4f398b321dba787c2f3063e0b6a782c01903b60774a598efd83a238f61928e3c9df71a4c33e4ef79a8e50c459f81369dcf131c1b24ed1890652d2762d4270a261db422684490952217c6f04ec18a8a3afe23f83649d7712149824eb38a320d92722cf9f07563e825aacf8516aa3e0a6acc2c71f392d666ac8f9f16b23e826accefd18ab0ec41db91d685c70b8c0989402989f14649a24c4385c60bb41748bf8987b2f7c2ce8bd4888b11141b24c318a9a0572617c4931de64c2a611d22d0351308617c82d297eb42448b09177097a425a5cbd0d3232612ec84e4b4d970646625a5d21b0ab644925a2d08b04b6446254fc0d1024910ee23483dd0875275617a866093a70d143e8816e93a3065c0aa49cb8b7e124c2918d59117d27262e08469160d1d5e33a8756924714a445e44f781760d061a0808701122d121a0cb4b010a2fd208dc5210c2606c4278811b019a033c6028bf91802301c2df81350a821ee42ff8c09102e4dbc1548171007e272c091411b8a42184c27b83410236313c75d87b9017602f401f892f0b96171c5a680871879046e2908613036216fc08d89230bfe00fc40b80bd0d0650044e4411b8c26046c3dc8c2318aa30bc09a8541005a00a407a8c43172e274c7228493296a00cc72e80c902b90d0629081b113a216fc4ea85ff0f720d0461182a3826a0a8a4eac81726de1a0c09282a117f127462908603036230846028c2d189e0a843dc82a3024a04bc09887ff26de2a7c3e7862b035230f403a808713a21b1e11a80b089ef14840d887b70552275409293d31e22244445f85bf185a313c313818b09ee1b1a4eac7b70e1213c42908613139600fc49789230b96171c5a68ebb187a021c05d49cb817a3acc4e58ebb0b3616fc4ea80a3019a2fec01489c693ab30c401489d49d7730b401489d093973aec617847b13953aee014847713a53ace6158029139d3aa61a9835904f93a7e061801709a6008a073c36d0d4e0a4c28a8d69022a046425780e726e13a5e2ea93449d23044c08c85430c353a260cb81129cf7055c17b82d295bb4d5421e851300e622542ea8add285a15ac1b24e6d852614749a283a103be077473683730c7e06ec96c87049cdb180c2a281bb0e0a19ec10641818b760c140c04e6988fa39861e5838895bb12ac56e84ae9cb31a8c268802281e30d4415980f09cab14dc28f4e538ab2497a011c0230955391e00380969317262c311402380463aea71ec0232741052e011814a9c6b008c77b4e2980465302710c0231d89387601194a29c2b008ca4149bb804626ea700c023223d37be01193c68ecb008c3b24de18046458a6eec023296d2d6e0118b5a9ba7008c87a4ae180462b826e6c0232575360601190bc8ed3008c3b44d5f804642e2419c02310651db6011876c840b008c1024d31804650ca009c02300253456011934e991b008c9b44c7580464daa3fec0230ff931c60118c8c98df008c74845fb804617ea2f5c0230bd5169e01185a6809f008c0274073804601ca632c02318e92dc60118c708ad3008c2b44b57804631ba432c02310c92cfe0118c64920b008c9a648818046220230ec0230c390d96011836485b7008c16d4665920a236c3858b3f0cca18c431781e1074a07741d0828109e218b259fc70b120a236c63186e709e20a041d081dd074a23da557c0230892112c1b285b3155d2b960118411071a0e1400083c507860f042c7876d28620d942d68aaf8cb21984501c2431e0527fe2268d4693fb193c2ac88e0939b1ecc18a938280bf017ca1a49b59b3636743998d3092ab00640e893d90caa1912489c203048e074243dc0390b1d211601b819f27851f8e3268ee68e23065c5e2870f8226186e157812c8c2f0d9c3ad4611802e4caa304c4111a8e00041c444079d8215fc00392d086b710ac5f8409f8006027a1aac03926050d363278d8083771a9438141b984ba23ba0dbc4b926ad06d656b80431399008e0118ea8804f2b344fd80d115ad008e01380230e223aca013c023004e06d4a3d84a51abd06d60138023018e0db430481b5036e0d54308834d037206ec089849b01e60034a1f82d31b9a18241aa861127ce22ec2c641bb9a9e008a013c355004e0d3416881b50046031c0db8157006e37320b1c25b0e1d04de2088388813f0e0c2564023804650340118e290fc5008e1ad8023071e185c30481b50c2206e428f947b022e0a0442280c5017e13a404f84271d7e009409b8f391df613d499283a5073221ec42388a304a6531420341379d7e184430b84e90c1204dc1298ea5057e394c01392fd071904de1aa834d10924a640b18406813f008c1c781b5108a))) (q (ReplayFast.packedGroup 6 0x300c2db85b30b5a1494152cbfd1802301423886ae83270c0c17c82ff17f20c3c1828acd06a20b7439390d30a421504513922d180200b415286cd11e2271c01f830a80f70d1c0c9807a84670bfc181896d068e1ecc3db8c0d181201ec05881938e363a143d540b186a21dfc31186ed0e4901ee1a383650ef60c4c3d5404b86060bfc0518bfb060a2b3417c8bf905ba0d4c30086031b42012c5fe80b100f61ecc60685e5120a175c5ff8c0502b20f741f88e7e8163180c18182ff06a214ac298852518023024601851b269d01ee2388da10b7a06bc94685ff00ea1f4c8428b470bb217942f18c05181a2ffc39f8b0680970bfc18182f917f20c145668da10b7a028c5fd81af05ba0fec03d89c700962d1c18680b11272064c11985ff08ee048a119c2ff06060be45fc8305159a3684301860117f61ecc60689050bae17745ff815918060e441ce8e7c8327180c2de830305f20bfc5fc83510a5614c42928c011812300c9a785d30bba1b6c6028c0d0e7e1e4a058c2dd06a6205c3e98171210a00fc03a80b8809736842de81af0bb217942f185df180a30345ff8c030e7e1ecc187846b0c561494462885d102e24dc1648171217a093c0259277108501ee17f830305f22fe41828acd1b42028c5fd81af06a20b7423c84a308f6289c299807b168e17642f285e30bbe30146068bff18061cfc3d9830f0c562174165407b8c0616f4300830d016201ec5ff8905181a1ecc11940b18326207c9df87cf10d20d0c058447b85ba0c1418182ff159a0be45fc80a317f60d4425184790b7a06bc27f8b47257613cc23d881e89ff16f42ec85e50bbe040c6028c0d18062fdc39f87b3061e149470990bc89e711e430185bd0c0206bc03d92bb17fe4efc48285db181a300c3d9852510d1128e5fc8acd1b42180c2de8029144e04b406584a302dd028e182830305fe2b3417c8bf906a20b743c184ff138e028c1b28da109e605bc0b880cb00862ff4096922d06fa1dfc4a044f397f22b341b28da10b7a128e40692ff277e22dc25184f3142e2d1a279c5bd0bb217942f18c05181a2ffc18785648947203445b93bf25fe205c5fc8acd1b4216f40d7911f180642145a385d90bca178c6028c0d17fe1ecc187873f0f2611bc2b184f30bfd028e17f830309fe271c1828acd05f22fe416e83470a4215142a384a31812289c1548d1d00ea028c647812500861ffc5fe847b8f9e11ec0914d1d81560fb668e816e815704bc98240a385fe0c0c2a38a270a8a3024154853918060c1456684a30c060be45fc82dd2606010c0558bfd07da05bc341812f180a028c2e385c917fe30343a694b0a607151c513854518120aa4251852127f913fe182830305fe2b344b682dd06a64c0c51384ff0a8a14e42518c0918060aa405e803f02e60fb64088f1107d913fe1a984ff017936860988135168e17646024a17861a064227fc78306ca0bfc181896d26060c1417c835105ba0d4c05d84ff1b4201d41b28acd12420f4483e85df0ba6143488f8a1709ce206c962881c9b431e0c1b284ff006201d401f82ff06060c1456682f905ba000c0388da1245a05cc40693bf223e108483ed07d07a1447e2de8bf90bbe174c5a38a17210b0c340c94da1a23e41f46d044ff806216f418182ff060a0d4407a800f00e236848428457269e2ffc9a28c0909fe177c5a3530386a20d4c2a380bd025a02ec965c0bf24a7003c929481d82de17be065812d2459128e29f85472459048e3288c0680a30c0c17f886509fe2ffc17c8bf9061a0c14566813112da0d4c2c985ef0b4216942cd8c0117fa30142ea83e906ca150c29f8a2717f60aa40c8881d1e22048c01489c7017a016c028800d09461de42c3486586060be417f8bf9061a0c145668131068e181430992cb0b4a166c5fe8c0510ca1224243847d17f6271c6038bff0c4e01ec0c9881f270a4eb43318667181a1d343d652cb88ce0c0c17c82ff17f20c1456681310f6e06bc3f492bb277e21a42988bfb090a4d345fe47e98f6e06bc600852d26d513fe18182f905fe2fe41868305159a04c41a984ff0fd220349df819300ea01ec05d89c68acb1cfc3ca84310ac913fe17f830309fe300c1828acd0b424b2c29b8c008fd30bfc18182f917f20c341828acd02621edc16e816f26ae300429692bb26061fa44e3535785fe0c0c27f8c0305f22fe41868305159a04c41a882dd0b6614dc70e850f26ad13fe18182f905fe2fe41868305159a04c43db81af05ba0d4c293819110364efc96284ff02e221a401f846f26e302f44e344ff85fe0c0c1828acd05f22fe4098830d0322207445a8527068e16842cd8c01180a4b2c301853f17f60e4427f86db0dba30343a687aaa5970c0c17f8305159a166c602859306ca0c0c17c82ff17f20c341828acd0262174c2eb8c03181a149c36e9371259624dc4108190a6e30c0c17c82ff060a2b343db81af0cce301c3288bfd0b4a11a49b5c869277e4aea9abc191277e1edc0d794030196139c9ab88690a6a4da60968a26a6af11ac2348bfb06fa2ff29a7c6c90e4d4d3618182f905fe2fe4186819110364b143e993bf0c26119c3068305159a06bc16e85a5280605c40658043138e123c2468483180e2fec5ff87b90c5621a460185310a66302451386c921a64cae28a84e8a60b04c409a8b47180a17640d4530385ba206c9628171007e) (q (ReplayFast.packedGroup 6 0x198c6048627014a02c45ff407986060bfc08f8c0d01462fec0298c0708ee012c1828acd05f22fe416e8353068e148418680790a7615246018a27245a046c3a687ad0f561bd45fb829b1e02347203cc30305fe0c346008521023e303416580a317f6014c6038477009608cc1828acd035e0d1c604862700f623142ff8869122223cc40b88b700f2300c18887ad0f56198c36d868f067a1c4a188c30506060bfc56682f917f21cb43a68c05026a3bc203cc30506060bfc56682f917f20b741a3853d144e48b407a868300f21d34602407b86060bfc08f8c0d00960d1c18886630f5a1ebc3a6807a86230c0c17f80a317f6014c6038c090c4e0c3408f8c0d0596012c1198305159a0be45fc82dd06a60d1c1888c030a7a289c91680f500f21d3460285c1077101e63d590e50db601e448490b7258a0b1c0b7431186060bfc5fd8c090c4e0c1456681af05ba0d1c27885bf0b8e172c2a58c0517fe2d1c3a687ad0cf62fcc115831102062fda186c30305fe047c60680a317f6014c603847700960d1c70e85410626150c6018c090e9a289c31387ad0f56198c36d880f0d1a08ac2e38bf30cf62ffa08fc30305fe014c603804b01462fec1868365023e150460486270805047e025830d06ca1484165830305fe028c5fd8053180e11dc1198305159a0be416e8353023e3024313877906821724601853d144e48b407a90e50f161e3403c847b8faa1a2a1a0c1af06a60d1c46287e90dc223cc4e3868b118e198c3338bf30682088a08fc521035e14ec2a48c03144e48b42e488bf125e3c4401f811f00524dc2165c30305fe028c5fd8053180e11dc0258233060a2b3417c8bf905ba0d4c1a3862505961de43c187ad06ca303432085410a4206bc29d8549180648b42e488c50bfe24bc37088f3102e00fc4e3868b118e05bc05c866702620d02186c04b04660c0c17f80a317f60c1456682f917f20b741a985b70b6616b45fe8c01180a14ac186407b980a16fc03d440386060bfc0518bfb00a6301c23b804b0b6638741b28c030a86172436e868d144d0b2e18182ff0146014c603804b04660b2c2d683650a42198c312830305fe2fec23b8305159a06bc1a387791a5a1a2c38d853b11e61eac60188c50b923032165c2cb084e198c3128053009608cc051830305fe0be41828353180a029418983b90a9234b2052c66306060bfc0518bfb00a6301c23b804b04660c1456682f917f20d4416e835306ca16dc2d98bfd180214ac1868c0d0cf62fcc05288f30fa217bc34143b98a422fe45668c0517f6301c23b81af245a1a0c40992c5270a22f49d680a50b8a13dc4e3431386060bfc0518bfb00a6301c23b804b060a2b3417c82dd06a60d1c70e831285970c0c17f80a3009625b416543139806150c08d8a2685970d1c3bc8efb0c4634b437687aa816330042958477035e04d42e088c50bfe23cc40b8d89275a05c45c689c7007e52d2029c04b06060bfc05180b1181a0b2c33a805306060bfc6008bff17f625b41a387790ca21eac5fe83850c460dc437c8c03073a0e448c7405386060bfc0518bfb0162303402582cb0cea2ffc2358053181214c41198305159a06bc1a38e1d1806171c3bc88bf0f5622d436d908a85970d1c3bc87ac81630c0c17f80b10ca22ff2058c04b0f060d94058830305fe014c60480a317f60c1456683fb059617442e48b471806387429e8c01245a03d41b8810f17ee1b7c1c290c685970c0c17f80a317f611c402582f917f20c3c0298c090a6208cc1828acd035e21a497f82cb0cc64b2436e86df18062fdc70e87e9021e2d1a165c47b060a0c0c17f8acd035e012c11980a317f6014c604853108e221a497f83fb0f060d9417c8bf9061e0d4c34e862506264b2436e82ca86270c0c17c82ff17f21cf43968305159a06bc025823301462fec29884711182224c45f887f06a60b7418683fb0f121a341898a271806150c60083710772100c1c8925e88f70c1418182ff159a06bc025823301462fec0298c090a6211c443492ff07f61e0c1b282f917f20c3c3c986dd1806387429e8779180248b407a838506e24322186c471035e04d439f89c90b864a345ff85ff00ea205c3e9908502e22d1c0218087138d0a962e1925081630c0c17f80a317f6014c604853100960c1456681af05f22fe436d80b106ca16dc2d985ad054902c602980a3016234b405886250c161b6c18182f905fe2fe418780a317f6014c6048531009608cc1828acd035e25b43bc865117fa188c23886a7061a0c4c60185c910d2230434692ff1126289c3c985430e7e300460283710b0e0f6c201431386060bfc0518bfb17fa11c40258305159a387429e8c01070a289c91680f506e21a343c690c8861b0c0c17f80a317f62ff423882f917f20c3c0258233060a2b340d7933f0b920b2e6018e1d0a7a30041c2922d01ea0dc486240b18db60c0c17c82ff17f20c3c0518bfb00a63024298804b04660c1456681af06a61a74331865117fa11c499f85c900f7142c6014053809608cc18182ff01462fec1828acd035e25b41a8807b01621dfc3288c0d0e560cdc3928bfd0a42150429d8a27245a188c378847118062fdc2e4829b00a501ee18182ff12da01ec31141938e3e0d9203dc30305fe25b4025807b181a18ec5c6823301462fec1828acd035e0be45fc86bf03261b6c38d86ef06ca) (ReplayFast.packedGroup 6 0x1b1c08787ab18122fdc36d829d031502b616e830506060bfc56680531802168417c804b01460d1c5fc809d015605bc4098893090e02965fe80430fd502761a382dd06a20c1417f830305f22fe40258053014601442f6860508ce183456681af12da01d404e8bff0b9a171c2e08c0d180630143a686c71aae1eb46048bf70cc60a7418480a5180e121c33b8bfd06aa2fcc021858d045204bc0b640a5846a189c961409d88fa12045fe8c07008624641c04051959a01ec60085a10c0a119c30681af12da029407a809d180e1ee449788690bfe010c3e3881717fa05bc3418485025e04c40558c0517f62d1c03a80fd020a4ce460183db00a20e4421c409d813a2b3460085a108ce122c2438bfb17fa01bc1b88043125e0e1c70740a5959a01ec60085a10c2604b451380a50f723754603802909162fea052c61308ce06bc49785ff0086205c5fe816f090a02ac5fd807501624f8a051c351159a184c2f7407b98021684309896d0bd214ac296852f0a462fec6048a27180611fc246848b0d8e2ffc4e38c07181a0c3c333807b103a04c4051407b901a204c97f938525924eb436d86250e51014e025830506060bfc56681af05f22fe41a882dd00a6301c245848f090e2fec4e38bfd00f617e429885250a6630246018a270d920ccc08e8ee517ee2e34065830904620a64705407b860a0c0c17f8acd0096014c603848717fa16942408bff091e271c2458bfb0c0a119c0d782dd00f6032c1c08813102e1f3c05285ff0c5617342e085cf180630346028b470e9a4242052c30506060bfc566804b00a6301c2438bfd091e271c021848b17f6119c3db8343181202cc364811d00562e3203dc30506060bfc566804b00a6301c2438bfd0b4a123c4e3804309022ffc037848b17f6184c23381af05f22fe41a882dd068e02c403d8897014a220c1b783bb080a10a46e385fe814b0d1c16e82ff06060be45fc8305159a012c2338053180e123c4e3848717fa010c2d283510c26122c5fd80b100f612045ff860d035e249c27386c918121edc2ff862b0b82300c24d8c0480f7205c9ce8171015a01d405540538096184c233830506060bfc56681af05f22fe41a887b900a630142cd807b0912121423e89c717f62ffc2e080a5180618ac2928391102e22fc341887f019602c41dd83bd06de189c49386c9181102c60149368814b0c0c17f8053180a012c03d847d17fe17042428bfb0912271c17c8bf9060a2b3409a859b0f72184c30284670c1a06bc1a380a50d06032c08d8c090a62189c462886911e622dc9d686630cce30343d6872d0eea02c42b1411b86060be417f8bf9060a2b340298c05014a1a0c065804b0c2618341a886c926564d3a052c30305fe014c602804b00f611f45ff85c1090a2fec1828acd0b361ee43098467035e0be45fc896d06a20d1c40692c525fe22f42988c09269e1b1c36d82c1181901ee18182f905fe2fe41828acd00a6301409a859b0096119c16e8bfd00f616fc2e085c518062ffc5a3848308fe271c5fd8043046a05c440987cf020a02cc0148a2680f70c0c17f8bfd05f22fe41828acd00a6301409a859b0f72012c23381af05ba01ec6048865168e02944e38043023605c498b8c02814b0bfc18182f917f20c14566804b08ce184c3dc8053180a21945a380a5026a166c30681af12da12342418bfb17fe14c41ee8869116e158424886c309d1046e3dc81af008605c496288bd020a14d451340a58b3606bc0658683258a22f42938535014901ee18182ff00f6303417c8bf9060a2b340298c05026a166c3dc804b0c26119c30681af12da0d4416e83470d924d3c36386f50e561bb46018bf70612046c06586831f0a4b145a388bd0a4a14a45fd8a27079603f425784e48237184c30684e909de12bc1e58003071101ee18182f905fe2fe41828acd00a6301409a859b0096184c3068351061e1cfc2e1807b18121b249a786db0f2624c496288b90d06158c06580b1892213a203dc5c306060be417f8bf90e7e0c3c1828acd0b361ee40258467035e21945a3807b126e231485c8527014b289c0828c0280f71e4c36e86df00f6300a029c77900a501ee0878bf680a70c0c17f80531812012c30284670c1a0d1c03d8489090a11f44e38bfb17fe08d42988627081a1a442c388e90922126c6c68c030722171c27c86db0dba1eac60640a3820a2d1a03dc30300f31a1c32e40538d0e012c17f830312da014c32e86050c1a10342c384a10c45014e1a8804b0c264d3c18182ff12da4bb2028c47d17fd012e17f8303060a2b3417c8bf906a2012c2c985e70be216842d2859b18022ff46028079181a0c3c0288c090a821b241b2934f0e56175436d862517fe194460386672592014c49a405186060be417f8079181a0c14566804b0b3630142d08c011bde16945fe85f30bce164c16e8353068e01445a385d906ca14fc2a18a2702460aa45fd8c030dba2fe4187862703161b3c483823504564bfc4e38bf325920214331822280f30c0c17f8305159a012c2cd8c050b4a2ff42d08c011c0214fc2a0854317f63024513812305520d1c18182ff060a2b342cd8c050bae1d343d687ab0db6198c2f8862708f6062a029d3850d15012e182830305fe2b3417c8bf906a20b741a380a317f6012c1198053180e0b2c08f8c0d00f20d943bd85b30f0216b43d6872b180a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc0d689ab1ba24f2405b81078782122416b40d780923ab4044801702fd022627880491d5a035c08781071cea1abc75b868f000202244ff8e26820f10a406bce490a3a3b4c278810500923ab41b381b1035e06b44fb81110502041c06b80891c4e03fc00c8e8f1d4e096c9438a1081af06b40d881af13ee392473a81811d4e035c71c87e509623b3476c86a10dd1041e0d881ad05560ab45088ea72966096c747410580923ab4083861b020a1162345c5b106c9186e08380491d5a0e8414183c30c360772083c68b1cea01247568017020e1a3e6ed868f02ff13c43578eb7117605fa357c1af035a156c9118db48d1f01247568367001a046400e8e27011a4d12083cddb00923ab400b868b1cea041c1f981af035a22ec1d18eb71d8e156c3268139100e222c702468b80923ab434580171bb60124756836701fe0fca345c0491d5a10a422cc459020e507415c81dc88b30464157933d0259035e0d881af1c86035a214c19702ff389c044c01d1bb501266ed80491c9212e434587f10fe61fbc4448873113a09fc7618089003e3ac2044c17f112a376c973812d003a0224713417fa6ba4d12044c427036206bc0d68459089a357c7638eb70d5e36dc73a819713ee16d450a40499bb600940d881af036606b4024868d1d620da41d09345074a109c0448ecd02fe00bc3ec8889003a389ca2683a31d6e3b1c3578db71cea03fc0cb8e89116603844d98ed1153905fe6ed81e103ba076c20f8289051a10a474781e51d8622540bf83f3803a389a0bfc1af036606b404882191abe26cc0bf82da811306c40d981ad096e0de443887d7005e00740f08e2703b6023c0488089137a2702024c4f10d1a3ac41b48ddb004a0dbc0d781b3003a389c3478ec70d5e493c30f87e1253212642a680491d6e36d473a88b3242a3822024c1af036622ec226803907e6003c1fd80491c111a3e3478f3c8853120c21446af8c9a0f8475b468fa5ce1464284932725a6060c1b282db02fe40ac0d881af036606b405d89a9020a26ca346c01f1bb51a2e25c8e768c8343d44d4462b896e2efa314c1dd03a63bf40ed4627a8c208e416d45f9843a4b822fbc5d30b1917ce18e832702a917c61b492b68bdf09c416d45ed80de19849a0818087ab0f5405d84890cb917a6088850b0259179e2168a970719173e30993068b8b17642ba858b035600e404885ab07e9166e3268eb48aeb17649ea4565830e13c408c43f980720fe22b1c0030ac31444257853589564d14a1685d50b524e3c1b242c985be092c314885b059114ce2a385430a63184c3059325084914b614d8120826704cc0b745278ed61f7c26145258362248a27fc2f30ec913ee2e38529036211ac1c888691b1a13ea27cc5d508fa0d92279c7a70bae177425444cb8a8a1c9a260c5db1c69128e5ad8622894307ac95e439d8a3211241ce448f91422224719447ba4d64ab41e284778bb60f72233c003000e27fc77b443982be055c17b8f18885302245e341e78e16079a1f1c4310c9a10041f1441f802a44e2202c13f2529100e1cf934507863aca1f6c8b512650f7600b8389264a11f471443bd873e0e8423e87fc87774fcc0ea43b98ada1d4c1b2848b0cf90e1e1d0811302520f621c0c293031a4f5408c43638cba19843bf82368687024c768809a86834b84146832b02210cf619e83ab26f90cf6795912e862727cc07b80f327ea0bf413d4311904e18d2186c64f23a50bc62788850859714741498115066e1c0a160c3ab076e3ef2154c1450d750a762fb85f127f90a669c38172846f091c15682da846b033c2d083ec84670d8c020890e84631e6433f419185e20644a01881b0196260c27586ad099508ae29c945084531ecc16f873f2601062e1a38353044505b62ea846082471a8c2ba411b865a1eaa07ec4cd070a03f4703860d0c160e6c20f838d0aea02cc00086a90d4e0fdc587811b0cf2047e32c82370cb9046e306839b0c022c3c22e811b061602f433f834b0f55046e049834f28e103f697584a881670f5c1c240b1a9a21db2056c53906c902ae18e8c6e814b0db40058367000a21b407c40a3801600240aa836d06d643ac4c4895f12a204c4873409d85e21ac2040c5cd00f711ac4624055848e18f478140538a560dc498440518c7236b2025c30305fe0c141a88acd0096184c02985ef06060bfc0258051138e12345fd8053180212245fe8371091e301c3dc8483068e0b741a882f917f20c14566807b0b421814233860d035e01542ff88bf102e22ac0b78683098204bc09880ab180a12445a3808107ea162202ac30305fe012c02889c709062ffc2468bfb091e301c1828acd00a630042d0860508ce06bc17c8bf912da0d4416e83470b9a171c2e085cf181a300c6028b470e9a1b1c6ab87ad0f5630245fb86630db60a74313830903164b0c484822b258a2fcc0b7808501550146029804b05fe0c0c1828acd05f22fe44b6835105ba0d1c05180510bda02745fd848508fe122c5fe8bff180e010c1c085cd0b8e170411a8813181a300c60287cf0e9a1b1c02a8d57181201d45fb829d01560c240b6409d868e0b741a8830505fe0c0c17c8bf90096014c0518051159a30042d0809d015605bc40888132626224c0568c0701622ffc23e80a48163012c30282ff060625b41a883470b9a171c2e085cf181a300c6028b470e9a) (ReplayFast.packedGroup 6 0x7fc41c87d102e6034c0668a8a82cf073c07a81671af62f645908cbf187635f46bb81bf04c9059e14a81cf0cc606040b383f11c1a2d8a0c0c0f517fa2b5461a8c39172235d461b8c11035e0ba424986f7212e078c86d416781ea059c0c0829f15da2c745008afd05ce1b8214fc1af05da0a7c65e8c9b1976290c4e68523019e3c44296429f85da06bc3d981bf053e33fc6b98d79062a034c8bd89d2853f06bc37b8d0119fa09960698493212d06065ea8ba517662b0c17381af0ded059e07a833b045a2f545d28bd717a62b0c50f80d30a46124c11a90d10abe4382092c35306b2059a016c02d0e4a1afc311402d8ec61c241ac8351052a0af415b82bb05621a7432886530cc6188c0e786bf28fe1c8c30585210a7615043c280fb070a1cb43a586a90e9e0494016829f030232bc5d68cb9197e336c6518ccf19aa0b84184822d08e2165c1b885bf09263bcc43541818546060467c8d031a22342452f82651a190a8e5ec8beb17c62f3c5f38a2504cb11c41b880d1185d060611681bf0546060469a8d231a8234e4694849306e245820c0c24b06123a548aa915b0592099425e812f019603340c08b2c854729dc53e8a6b1516092c1b89154853f06c452f8a4d144a29ac0df824b1d2500b615182a5005a0a7c16286e31d463cda162c1b1143a295c52d81bf09263a6a14fc2e70b921ecc162822d0dee0a7c6758ce519ce293c238837101a24c2a14fc7b3061e2cf414f42c58f660b143ca893712722b2c11285f50bfa165c2ce8be08bfb2f5c2ca8bd28beb1ecc462808108e22f447068b9c858b0c3c18a8bae805b17243d987010f2a24dc162802d17562e942cb847111890b160d885f50bfa28f45218a4506e21cf2016c22d0b921c043ca89390f662b2c1708a3f005a0b12380c30f062a325a162c5c90f2a0b1449942a58f660a94116870119a232f45238ca90b86165c23881b1061e0b8443542a58f662edc5ea8c3d14462f9418a847103620a92380c2e7045a06fc3808ce91a16296418785c3036208a2380c7b3062a1c0469b8d2514ca170c2cb8471036221aa380c24b22aa456c8ac84b7092a2f6c35b42a38f660a8c6798cb31aa629c468c8bcb0362034411681bf04c90a8e3d985c9054632646528ba314820c54170822d03624c02151c2a317762ec45e4871317990a8e173822d037e1c041518cf10dc229ba380ccf514e61b860d886f68547172424991791d361b8c671830f045104963b28701163e1b84381922d188606bc0928a31172a312460f802d054504963d985c90e3611c43a988bf145e2e4c788802d02491d9660c8c0d18a6313461d8c271866311c125849306e2476a380c7010e07303c6148bfb1856306c3898c2c8e031ecc3808a31187e2e5461b8c49180606c4016859d08e2170c9e08a9e8e031ecc2e4871b08e21c0c06587010ea711c43d983710b3a1cf45148c1703624c2a39ec5c90f660c543718eff267d1c0ea5f803f0e051c6e61a8c39182230745fe871389261b8c12592008e0717243d984710df21c066098a2f18820c5437181b10b2e4cfa37cc4711ca21fac2ce8dc08dc32b3c56a8ad301ea2b7c58f8ad915ae0c542388e510f661724371933e81d70bf407546df80323732346c68d06c91b761e086cf88320e12346c6030c0a15a4354868c8817102c1b246c787563a3235dc3ab036d0d7e350835e8d631dfc9f986d88d5f1a845b6468f87e237bc9a2468d8a1e031c257464189a2528230dc43f2579130643d80391a62110c6a34459a9023e5a222c7030e020c8ca2b442982ea347a204c039106508ce28684cd06c905160a28f24845f08bc119440580423d2a011c0c700450fce23f848d012905fe0108f8e8273110c1fa410787420e7c73484c0816f041c3468eb100923af40d881af0366031c0bf9355285a02dc6b484ab09523b4c3518e971d9a04e47608365112a151c76181130e16282c4d88143010e308a09cc0491d7a031c3468eb1020e50b405b8b711db212a42a69355084e06bc0d685670ad63adc73a864f07ce223c09c40b782fe0e943468eb100923af406380b71d5a376c08384b1271e0dcc0398ed906f221d45cd8ec7003a0e8c713417f8d1a3ac408383a0816f041c3468eb100923af46ed80c7268a02dc08c81df01220fca05bc68d1d62376c08383a1016e1f7446d87db108e0e949358ec300923af406393df1d9a0a041498ea71da63a943858e490c6a005c0f081e50c523a3a04fc4d10d460e1404f9324820f1a3475880490a263af2082d163119e03de17b818481af193c729404980921a3475840d5822a350c381408988aa1112024c0891d4e02fc72480491d5a06c40d781b31bb6035c3ed87f301aa39dc12a825b09623a3ca59838b1c0e37a414184090c81035e0248ead016e02240628e75003a389c1d0839f09e211343578eb6816f06c40d983a5078a00bc07b8ec28113012475681b103660414044926b022a044c7618281064e376c05b83a1074a0f0c9a282890526178c753872906ca035c3ed802f01ef07840f28f051d1d035e0248ead108e093c12a80f701ae392207bc01709be03da06bc847049e09543f980491d5a06c46308e7704b63b342588e8f1c421b6205bc3c10741022608280491d5a022406b8e75016e005c28c8367036206bc0d9800d080a04fc7148107135102de00b83670362)) (q (ReplayFast.packedGroup 6 0x7fe3d286210d0a176c147870683c70c0455282da837f001412382bb046905a64a3884f1321059e3108ee10e49009e01382f902ce0aec123894505b5059e01382f903ba0ac470a81da804f05a413380270efa0d92013c16904ce1ab401383670ca20db411381bf03c6194c0ff8167000a07541b4824b04f60a141328b54850b16f41b38f8d06ce0da40f283b112d2258c4b38ee91dd6096c029427b9f66007c906426782d2078c958872a844f1b242d984e4837f05a40f192b10e56089c0b4877d06ca1dc43bf869d004e059c0ff81e30ca606fc00281d506da002c004836b0e5206043d282671c2a0c9c34285d502be43ac4c983711335099e0b481dd03c70aec12384130e52060434e821f03c6077a0dfc26704f606fc4be837112f509ee4b9837112e1099e4b4837112cd09961b3836907620edc8ae424b86ce0da45ac41ff82d207fc125841303b9092e013836906ce05a41e7816712f226140ff897f04960b7c364898f04ca0aec123818115461a72132c6ad06d20d9c1e7897912fe0a5c1b68621000a0dac0e989650ca2194c3be898b12de0d940df85bd22aa3a4c133915922ae3a5425992ef07fd07fe0b482b127ca1cac0f181ff044f08f40ed41ff856207fa0f1c2b1048e07fa0b4c169004e152429d826503c61c84113426582d21c840b38027000a091c329823583aa07da113c1db047a0c940c041e3801604520b4c169004e002c2a4853b26f21c920b4c0270016152429d87190e3a078c31082931dc1059e013800505fe0adc0b486cb02ce1cac29d8653044e074413d4227848e1a7416d8291086907fe148818083c71bd408a41818efe0b6a0b9c7b30b9a17fa0b8c52f153d014e238859d00a505be3d9930082cf0adc3658724826b152415e8728824b031408a40cfa292453c25b9142819b07440e780151d51012e12e86b8805b2e5c5a691bc804f00b4976802d0db605a4311869f0d4e1bbc37686f1066e194432981250d3a198c01382dd06a20be418287830e56180c29085410a8a03d41c280cd0096033c09a80d301a2281a09ac133026a092c68c81671a4904d667f816719e504ce85a90bb096e42ba067ce51019e034c099813502cf0dc486183a11ec60ec485f41358b4204d46198a7719f2011c14c852c826b16842e48135181e338c023830f263205ca09ac5a1045a24c449992c51e2205cc0b38047145504ce0698135026629b40f18cee826b29f46818d29054214b4184824b27ba1fe2099c5a101a61ecc2e481331822294c67282a1061e168c964933f05c6276c498846b16ba4b1467d808702e600fc72d41338f661684069822d0dee24c44998937258a3c44040816f02ce29e40978a2d14c238342c582250d0631ca067c133019e2c845008afd01a2078a099cb1915f6060458240cf8b3a11c41b880cf141e2c0c58a80d1049642ba067c7b30b924cfc187831515f1012e728830505f20b7402580cf026a05c465f8a4d194632e40238167257e1faa067ccbd15e2291c659859d008e033c3f592cd02e5033607a8663019a04cc66440cd8cc6033457f8b27165a2c2c0c0c297045a0c54125893310aa0a12066c6630302089c06681ff0469089e0d78a6f151629ec53184710f6617242d2830f267d07fe33180cd03fe35dc0f18cfc83ff03342d2804702e620447888556830330fc6b98a851aa6341c69785a5008e0a84066824b191e42dc1db90ae826b2bdc5768aeb0f661724380813482e316843d985c90e024b244988933258a3c440b880cf02ce05cc0238c9a82e3290c52080470df1059e067852c8267291465d8aef193e333c65881b10b4a0c543d985c9026504d62ce813388e24cfa013c1250d3a198c3298651066e05a436d878502ca164c30585b30b76104c39580f5039e0d2414a816702e2099401389fb144e28c45178a33245a07fa013c1b1004e313456c8c03187e312460a87b3062a0ba4916852f0b864b2499f86cd126224e423489cf258a2b2c099822709ed009e2948027181a2b345fb822d245a0602013c0f5026a2b5c56d802703ff124c0ff41358a520ba491681ff026a08d660981e3188d04d609a8493182d04d6294852d046a1fe409792ff05aa08b46298135184d09965c68b99171e2e5455e8a19172635d429181e3845a0606a1c852c82e3194432981650f0a164c2d985bb02ce0a540e780f50db605c40c08bad157e2ea45d38cdd14361ecc17680470b92148c0f1418183022b245638ac513f2124c06881ffa12e437c12e90b483030b9c33180470302034c0b9880d10224bfc78881ff143a288c512822d862a1e5a0ffc52f024106060d78be1176a2f7c5f18a210b860c5429487b3019a0a7499f41718ca2194c0b287850b2616cc2dd8167052a073c07a8663045a06043d9817105ce06fc13281af008e07fc41c930f0fa24ca40b9831501a6033452b4265837e0b9c116866304ca2fd457f8a050dc22c9a132c38d000604520b8c6db02e22bcc5788aef15ce170c2918493062a4b241f684fc82e31ecc14a83490db606bc176804704ca05c40b9812f05aa1c0414f8acb019e24e466585c325910a7e5248135147d09963d9829506921f441a28c210e01060607a818119b6333c66a8af7149a148c24985bf05da011c0678e5d03c70a744974181845a06fc0c08b39165a2cc4507849301a2425a0c0c2e7008e) (q (ReplayFast.packedGroup 6 0x3bb416b847f1c5100d601a801101be0032069c36900ba0032068c175263502e66a8851d03763b7c38240a3890a02762a283d0810f112421f80171c520f742f5838c810b0f1408340818ee20e243978a030cb101ee1b694c88053001c0008e58804f091c34e808502d6180c29d8549004e00a40eb821f0442045c08a80c5035100a615d818d0e49009e123869d010a05ac2a285490a8214ec29086030262198c15d80270d5a1c6436b835f0cc21a8c0c8802900f6021c0518a4714e22a3c06e859f123e24a497f80811c1a017c51b809d151902063d9868514fe088404081b3178e26ba051c2470d5a021c33085210c06182c33180d31896334c6b080d101461a146c281d7017216542d08da5165e162c0a18116817311ac15081b1017205ca051c2a101a20b9c0d887b30a42383402f8c831b4a028c18c82250b2a2b2c1a2886b11624f4c26283b502e1034e0d887b30a42091c2cf8167180632cc177816f123e24a497f80811982383402f8c5d19a2027618c85c30e621e52043cda919aa059c548407b804e0aec0428131048e1a740b5853b0a8215242a287190052180c1af86d7032219841fd83a10d461ab4290860b0cc61c2434380871c1a075c10f82db05ba027407a80d3024a01ec6b88db319c2364c2c380d10b8e0f6c0df852c80f706c43da859f02de059c0808929198e171c03d41259946059c68b40d385b60b742e480d3024a06bc6508d051a1e0344150858702420f6c0dfc7f90f8e06fa0d7c7b30362167c0b781671252020464e412599ee059c64c40d38dc60c5414d80d310b20a1a07ac0f5024a294453a80d3125a05ba092c5c9024a247c0b78a5d1526034c2c3893507b6226c0df8a8082df167c3b741258b924bfc3e380d314aa296c1c8846b0b0e0f6c21b40f5952a2a6c0808a830b0e167c3b785c7072211ac1ed891f0f8e10da069c6e30459027616d82dd0b2a124c04e80d30f6603d453a8a5d15021b8c1c8923281eb049465b84fb1989034e6708125153502762df84930b2a07843da8f39124a24a44c188ab097e03d4080816f118a149478483911505021e33083fb0a42198c0f0868503be017c0438595092616fc04e80d30f6a3ce44928929115612fc07a810102de23141608f1e82df0e9c1d9922e820332e40b38a7681eb1ed42df87311e4e48d492188c5075e18dc99d866c81a7124c2ca80d3196e338452587b30362040462d80f515ea06ba080c1e31959034e0b7809d0b7e124c2ca8125153629d43d98101067e034c62d8a6903c71cfc8e040d38926165407a8a0d01a606be4e590db075e432a080c595024a28ec11283190f66078c62d8a0d035e034c080834483c728ec112831914d202dc114416f8926165451a812581a20a8426188b101734dbc090409d85ba0b6c18e809d01720b9c16f8c248173027460582e11959027617782eb05ca2fe2043c087013a0bbc1758c04813b31441738cd8810f021c6438a931b66314466c8319044a06c415087b304262182043c5210f6a167c3b7891f13064bfc41e8087196a292462f8cdb180a06c418c82250b9222f410a847900ea27642e784170171021e0b38a39152a0c642e487950e66299c16c8c5b025e021c5044029848e1a74301835f0dae064435186610d5a198c09281d70d0a017c0f181ff005231045438d9b1996367463d81b10f6a0a842e48319044a2b2c0b7892b136a027462d8b2883ff07fc62282e7199907fe17782eb180100a60ff81b1005107fe54581ff151100a63568227188e368c6678c810f6a3ce4150822512562b2c18b802916f9089e2df82470d3a198c3d981ff188a333463f82a1063208941a2822927a634cc62d8557165507fe2df82470d5a1a7433187311e72247c97f8b370f2a0c640148b5083c7365c61f8cc91b322a1463c8d9505de06c41508319044a170c398816e80bf180c3058d828053091c19382db05ba1a7434286610d5a1484301860b03ee37a40ea93ed00be10941ed83e908a606a40978029036606c44d6402983c608d42e48227049607fc5438d55005227a2125cd5b151200a44f542359b4636744f687b50b7e166479c89831aba11e445e42278f66172411a81ff18822a1c1138c7a846b1ecc6228a8918fe089e1508319044a4a2a0ffc5990e622e1479c41e3999a32c46678ccb13ae11e478d4125848e1a7478081df022e04949ea41bf872211ac21b41918cee4a4c0ef416b857605ac209416781a20a8406e82eb124a4bbc0fb81bd04d504c612382bb0d3a092c0c182da823b0fc41fa803b0b15028e2e185c91b49021e35a80d30aa90216123869d0576009c31080850dae1c94132829302cd021615d85410e520a4c123869d037e0aec2a0872904ca04740ff84e10c02002c051812d0222021c342832b010a0814473408786d20dac043845c814707fc15d85410e52091c34e81bf04ca009c2d489170c02164c0f18aa50caa002400584b103f20db41b3836906d6091c0f08c7505b631bc16e815d03be3c040d48e0d0146089c09890ed1df226941d483a70726266449d894b12b61ed4021890082630db41b389a1131225444d1899712be08d439985cd02620642132c6f50cee077a0ffc2bb048e1a740df85410e520d9412382bb03fe092e10481f6846b262418789a283ff091c16d821f03fd089e4bd899512b2264c4c387b11301) (ReplayFast.packedGroup 6 0x112c77d836b031220fa113c227107d13160f681ef05b5130e0f681ef1ba609cc16d44bf81320f1471d4333807210440929431071a369c26084e885630ccc15884cb074111e60f393491c3111de35087750da511c681d8047803a3e42022d325297a0e22020c0411372011458d40418082011c4f343d596020f54918446f85ea0b6a236c5191d2d11ae25b8b66887703ac0ae443789ea2fb221ace8302b910a601d80c91065106e00b84d30bcd104e01d858502bd0ffe25b949a87db0eb439a43dd806e026a1eac4bd21950f467de801d20c90f3e417830e877f00cc71643b586d627720c7c70b031d0ebe1cf847707410ea63bc865a874f509c1fb841506c90e4e228836487230f0c457414982923904960435f85724ad21acc3592406157c8f943598ab615748fd434583162d3a19fc34903ed0cee0629126866f00747d84321962e37da18dc56706c90c66258802b00590bc69a283a505e10c3e12e82e086131b4c36b854127c90c16a0e811885df001c08a42ed8f5a1a943d742eb9fce3fb41638ffe85d308640b3862685cb0a4c08c42e3802e134c99242e183ca070a16fc60520f90b760638ec485af448401541e38d5a078a16ac64f170d0b2662a8e44858b031438842bd8c0a211215bc64f1e410ab64318de8854b192c3a142a3818e2b72073c0c101cd0a861b5875a853f0c7c63a429d8c9e361a0cac31b0329013e159804e82d703040b5429b818210a201ac36b006902e692380b880bf017c13540278c76009a068c00f01a1048e2688122853303147444297807227fa14ac01912250a4623f9244850b1754a584073818e01ca055c2ad015509ee353856284d716ac27c42678bca4d92024c0491d79099635087bc84971c5c34f86d105fe1b52124cc930842082c05480550cb908ee2469436846b4c740ed422f86ce4a8a0d6c0030109025600180070136025411781ad277508be00383f3278508b60038221013508a6001915f1b9a485a113c5db0bba19f2112c4810d0908563cc8ee0832b17440ca41ff9d0619820f1c133097612f48ed41af8b8206ba0dfc4db285506ee3bc8758835f10ec2cb9272835b12241c44193a1fa13d488041738c3e0eb41b041698ad24ba20a8d46310d105063fd9034805700ac99b40f38bb20c840a881a880cf1d7c2eb875880a711b4348404f847e4c8a015c35f00561a843b886d1056e0dac1b4836706da013c03380f300a605020a1c60b0c2610920a0c75f0eb2175c2c4860b0c1a16ac39486590f3204d6121869c81e73aec0ff40538056013c0298321194d014e350877106be1b44015804f00a603cc32c824309fe350c005811081e70adc079836d00160d9c1b581350d5e0c8c63a8b751a86044209ac5ab0b12181421240f385f6082c13c405380ce1a843b8835f0da200ac027836d00160da400282fb0d5a1cb413b82d125ba0d2c191820f007e014c6a2841b01e60854383813480a7032c0058143035a04440718169028226744d389950f6617440294141909e25340a08948828725744b0895912ae050629583710375019e35087710da2019c349871f293a0db4005836902821d7c3ac932f0bae22b49b28118828300ac0338771009e0d7c17d86a10da20adc12182db0e3e52741b6800b06d60c8c19084ff0d5e05040f1858882830db400583690c02147c08c40678ee21a84368871f00560d7c32c80670c8a22049798ae1128a1e8c3ac406786ce0da424283d0809f0d7c01582fb0d421dc436882b7028219640a18173009e076c17d8881038e019a027c32d009d019e005800906960c8c197820f00ce05520b9c36706d61dc435087590d5e0b3c2d582050849050e3b886a10da20d7c15b802b05f6050432c841b02861d6416792f302e5050e32c84850836184c15b8143110205ce02781da82870adc3ce93b90e5105063b886a104862d5c16d875f0eb21e843d1879d0ae201a430986990e5101a60c9869c80571a843b886d10e5e196c243933706d60024002836906ce002c1b6821502e606bc2f2832f00561d7c3b9842506ca16242a487191d12050c48580690d2e0f52015c1730e5e4cdc1b5836d035e0cbc2f287710cb60efc35086d1090e0da410a800b06ce00241af82b70d5a1cb4179875505b61a6c34b8247047a09240ff9365012e1c6437a81a906ca045409781410b26350c06581bf005625444a6894312a6251c249852b05de149a015c555132226644bb896b127e11bc015822e837f25d44cf893d037e253a0d7c7710d421d6435785ab0bb205442c441738d421dc4368872f0cb6121c99b836906da0854005835f090e1dc43508119022615240b987590d5e0bcc27f85ab0d361a5c1b2857d035d05ce15b83290dea01449f281730d261eba10ac53b042a1abc37988ac842b16ac2e983648427002404d809504763c3a0ffc545079d078e2e98118837f010442741bb8b3e13143ef876683673aac34e41b18b56175497e41af8d3a0d2c16841738ee21a840b9857d0bae1d640c8c2f325b905ce30186af284a1e6c27f93e50d3607cc32241718baa15b421f836482df15dc1b2416b8ad6133c25440b99986354428e8293031a2ba408c863f06561c1433d80b882cf0a3c14582da826315fc1f84125882204dc29f838c820f192c47140df8822351c2c780de820321d494c8aba81eb15746ff939481bf)))) (q (q (ReplayFast.packedGroup 6 0x63435c835f1dc103ce3cc86a505ae00ac3578a9901e60b9210dc7990d4a51c43498aa5043631f416d87790eb2329c32d42d1a1fe1a94248833d05a2251416b44a7a8c250bc168d0ff0d4a124419e82d701331dc404c8ca705a2198432d83531be90cf638182a307fe44f2126c0511cda43f2028c04b00a243ec87f824d067a44fc87f85590c9e187c1cbd25f25320e5c324433d8dda1c8a16ac219258d093687f824d0bad0a8e215902d2936124c92f424d89ea0934381870103062efc8818dd925ce4b4c34983fb05b61de432c424d89ea007c1ab89e1096200ac7bd4051a1ce43f487d804b054643fc36e833d094e13541268183004a0b5406b83fb084e0e7c9a283a50a3219ac3d581a9096219f434289b700a21ac427d44d5a20a1b7430f9265094e15642cd9026894f40bc00e8f7e867b1b74012861f25322b442008ac109721bdc7f5868321190a8e0258e1721f23ae4883424d8c3e040430f8ad10802009488c8fe928a62d140078deb2035012e025910081331a9438b82d70ee21b4c4a29398809701ec880910921f60a8c6a790e70132031c87f86dd250a211c46a87c92206140419e86a3220e1c2c12e804b255e070c3b181f903c219840ee83fb05024fa42bc824c867b43fc36e9285108e440c2538743096212ac278833d220d129e87f86dd094e12c426a8803211215e4a0344a78956143c25340998546353c87f90e70dba23543e4861f10ea031c21e8513261a1a8ca1683a5220e1ccc7469105210602640c18f2903520e1a3a1c66b10063caa19ec8cd067a214231dc42b0c750a8e15186e08e7f20ac4248daf03851cf600f8f788e47007c7bf42a3a2024424873872321fe0a8c39e91052886524239ec6dd11aa1f24399d10b220e43e4345825d15591c8e3918d4f225a007c7ba47319c3640a2391c07322011c86969869325ce060c063851305b616543c186588df34a5c25886f88e3f1a94930471d8856035a38dc4211dd91c66412830e8e2702fc117471184ba12dc94d470f84b6093a381c64d22091c0625884b70056441a37cd26f0719167e1e2930c8a43138c2908eec8a730b54925880083d3507c1b385130b3e4d5204fc4d1013e07a41c285d3295d0a161e284d10a724ab41428384853b10ac14e45f789a24f7c32081230bed1406887801f1ee109ae280826a8def035c21393630c911bb632786ec8deb324494e94708de31bc41d046f388022b42378c4f10c911bb627a80a08dc719ac25884328dc343f400f8f6e8dbb193c88546cd8a2618fa365c58d005514d6354843d8a2610f406385348d9312ec12f88348d7f0da497646b982223cb408a438198ea38446f4408f83be491c6a8851d0b76003404785e307010ef61de93d88aa709dc5e084e30aa51ad605f80f88d231a7c153468b83b60774108828108ca397c8ee4683801e37aa33dc1e103b6077410882811131163625883568a231cd499d939288d70eb4235450d90de2c4a13cc1f10c862d9473c424b849609e436a44a78d464b94256802b0b1909ae2538e9d072209ac9a245018a22143428084d102461b741b2466d818e23e231fc6a3018e14d43e5463b8c96119450988d485471a8c151458d8b5a16322b0c6a70ac118de04881a88c1312c42a684328bff11f4345449b89362b8a219c5131ccd10b67e080211eb101f603e8433248210b491b4433886610c491340ad8ba602b22fec42b138917d673d815e8bcb0bcc16945e18bc21e9a2eed1350baf007c7be45d1803e35622e6d027085a43fa2e4c50506c9171e61181128b871abc2f082648b8349ac95684f1084e0d32154c4b7055116f637f8de70e0d168e28980c706f90abe09682af0b4516ee28e81188b6f1d8c32c45638902122c3044393858e09420b2d2912862059432e430388860e4a0b2c30302c914a62b185288b4b508c30441a5818e143c0d28e908b47031c95c452d8c02180c27444af899a04741b283f70a5a001c25745a1818e3a442f193548ac7131c1e183848a53186c2b1811d089214a21bec70f023105be0648595090a0df41e1816f0951167e2bb84d3018616ac2ea93388b3b1e2490e4599818e3a422cbc5b11dcd16562d585b10951164e122848900b602f22bcd17f1bfa43f22bbc4d3018612a2253c4d10d46129a2b4c4af09521a8c4a045579bd23c4c88a443fa5e24b92119c5570a1a1404205843f073608cc1c24557a57a1434280840b0aad158e30d8557823a0fc2091c6a325ca16dc2d681228aab2acc07c4549881613340988ebf071114e61e2809e8817103c20541ffa3c61e248ef406180c207fa297cae50822186c6f7943107e200041cd81368a5b174c2ed83f0827300e409c452b98ea0eec262452981fa0d92293c037277a2cea292d2ad112a357a291c3c107860d946af8519034a0254089452187f60b5227cc6a924c1112e20c8e6086371a9c74f41899e7e00747ef40b1907602c208ec573063502c6058844b09f20fc41cf883f0a72174c08e860d0b52062457283d889fb1054206836489ef467497a90fa8773404c00e8f608163112c1cf883f0a7202c41dc84f707e10ee6225839f107e14e42bc83b889f7086c4db82da89f3112c9a2850909ef1054272c39f268a146489244e1a06e089e00e8f8c8313112c6488efb0d26089c0c4811b01621d2c32c840d082a0e7c1e483648313) (q (ReplayFast.packedGroup 6 0x14d40e180c706d20e3c476800d239e13ec1638513285a4d54366844907d60fbc8e58433250637842d9943a83870cfc29a80c706d21584476800d05b21d9c3c081c322120b1c98693550d9a0e941f791d10866097425883610e7d070e325868b11aa07843e481c304ba1e2c36691068f17192c3c482c724e20a040ef821127ae1194195832d00fe2dca3c0c4f70c9649f436691988b0751948394379a432487c366864b058e49f490d433f818e14d4039851307424d14a1683a502da12a4258919106f221d48d88b9b236d06a611c81dd067e4f5a072d3c50b062d5c072815882df06a40b7477da4ca1daa3bdc2c70abe2e020d4c5131e5206a20b7c0c70a2650b4986935503520e440b793770bc607a48bb81128eeb193c8ce476f8c9e4722157c64d0c9e473a0d4d355261a031c289839102de171c0f482af035204b2393cf9723ba3e721a2c353068917be2f781d48b43151c2e34549880241e223cc1df03b60a040f0847880e714d403985490b4240d202bd24f18d61c2c3c480570cf613c49da93928b431c9c36683db0ede208c2d0827b20c11dbe32783db0a26031ca16930d0b420f6430586030a8e34849c788f902260a04733814f0be20194821825f20251c9e1ed88230d9a410ca3290308a930f6c00e876f0e4e16842a48f9e8e4f00743b9827b26aa109c98683db1f5e3e7c927816f11121c9a3b9c64f231915262a48fae8edf00741ed876f0ee63e342d0d355261a031c289839100323c140b78b3f03de07a4219812d0b42171a3b9c01d1f3a193c3668f8128ca3e623b7c01d0a923e72393cbf10095008e35184d10045182615993f304f91526327827b8c3e499443a851307424d541d2842706f218241f3407387b601cc0f8890d274a076c6e6801504f64b9c9aa86cd0b461c9c75086790c8512be2138bf081f7007481b407380e603ea076c4c70a910186076806088d3131c25741af88d206ba1c3d42d070d04ce1b78132811f0da404745a18a261682091c4d1024505962088164859702e416542df8c060b7a078c2b901e10b7616e93548eab03143aa45a59e061692240c4811d15126e2d4849a8edb104433043bf81820efa3b5c64f27a118fe23f8aae85770aec7c14387817e0e1a30ed03f003a3e5207dc59f07b603ec025851307420e949a280b9285a187421383db02da10cc258863f239e4674326866a8c7f2fc4442925906f245f48cd888d232d03ee30e80c907b60db4289843d268a0e84a16863f01f51d9e00e8f9c8e4300747cb461d8a261c849a2416f8a260e440b7941f0b46178c30e476583b62d0c123867e899f180c1b940fba6ee05b42308433033615a495c811311660a340728d9f02b203ec4ea82d2849b133c126461d8c3a15ac07e4721921a1c840444755806e14746618299285a151c555822f05891d4e7678db4888f111c95e45258d2a1092082c52502091d0e00186f88e7b156c37c473384b612e455a4713896212ec015921a8e0f398c0254701a34201748c946e98c9a465a03cc1f900f11b76062804a826704cc0f184b923fd16d60aa93cb26b5149607f80ed22c504168b185b502090f1671183c506ce00dc0cb85250ae210e48b185b50709149e0cb8526833f00dc2be819f02ad16c62d884e68ce312c43e0464789ea37c231bd2ed1eb517769768fc48b9b003c4f245bb80563e622cdd3cf02bd15de34386708acb10c46b5455586da4cda112c799044a08c2290c2810ac914065f4802a85af1a8416b4409897212dc86a4407818e1022098c4070262141428784fc80c703fc031916289f743f4058910489ab1c4c08244c1818223b2253c8292071123e20585eb112110fe8a280b12299106e208865c8797031c41941a9869206a219ec4b109261552199c02b1ff50c4e284933c862312dc8e5430f801e0ed2142c3a5272503ce260838481bf00e406f833280a3138c015404b809601ec87f910100a2442c07980d684d7007c87e40f3814243f487f85cd085650bc88240a1831a0a4c9238d510b76178c9ed40518d4a1b840c68293248e354428e85bb0e0e0cbc2f18636809703cc2ee80f321fe0144050826b00a203cc87f86dd050a012a178c41d06c90a16873910121fa43e4063861f1a4e4994841801709a63bb420d932507f6409c93192752762153421391050aee088498a831284d7014407990ff01420144025910121f21a8c06393df09a2027c2fb864109e20f2c05685ad0dd210fc9d340f3a21243fc028804b01e60bc4142805104d50bc6079805121fe012c87386dd221643e429081939a4e420a079c0510096064c07990e6849b352c21940f3a202144c986926b01e5064e12691008143124436e81930142442a168c6930cb50a1636e910b220e3dbc2ac8285220607945d081e721060e941d74285a20e11ec5d0908284d7124487f86dd009643dc87590f304d643bc5d080d7119a420421382f1075d09ae1e2847b2102123c6fb424d850a09aa028c6e12212012c70b805121ce093487c9083220e2f0c7b784bb05a2440c40c830e85a349ac97383c509e249a43238148849b012c23d83af01e70e94079421b8e16079431a40f3a1f2441c7b791030e160c3c0f2831080a3012c27c9100809743ec87f80f30096093402894a7285e1b74151873c81e70934028804b0d4a009424884a705a21e6410d80f30526) (ReplayFast.packedGroup 6 0x8e41d2876303ee0e841cf834909e231dc76e42e1823a01e40a0c14104f7387c854414187b6005c0a0864d1c3e472c25f801d06e105061d183db06d2514c731801d00964f2470b81408243193c7ce411d823a0e8c97b8f9c823b01e408e812100f20e8c12d85b302a612ec45388fd092a3c94278926b1f2904863268f611f2e11ec2d99335075e3e5412e870b074a0f0c0a988dd11fa18bc792868709623a041788eec823b349c03c811d08f63d8208ec0791ec251947cc80af893e138c3b8946a80ff0f241624079874601fc75c8369015e01e4327864d0c46512c08e94431099047603c83a300fe3ae4326864f06d2188ca2580af1c2e510c053c01d208501e603c807f015e0e8c7d383db1cc6012c00e811d02420e8c30f801d07b6398c0258ad108024a647ef80a71ffd08ce213852682430da4459861f253204820fec8cf032e11b42ca4121a15a404c324889509e20b1208ec3a30c3e2b041ed8e63009601cc1b4811d11660c6208ec3a31d72187c56084b115a2100419940af87463ae47d383db06d216cc731804b0bc222cc7b0407f9f1a01fca2180fa80ff3e3403c86e90746187c00e929907b6398c0258d2706d201fc84e88b3206e4674053c0d70de2109c1e3852680ff519470b9198805f0edc39981e50c9a3c5c87488cd0cd61f7443a801d0f92234c2598f0d1e5e3994170863307fa0b9c12b868903fa20e405393d3015e048401740798746047475c807900fe0f6c1b4838728a609ec5e1933704650e1e1ed864d003a0dc479e8dc509f509ee1d183db1cc6187c025801d25322b0456884b108020ccc7ef8fff032e09ec324411d80fe18241c3811c8c1319348cb8f3d01f50e1e8ca83a307b61c6430f8e63003a466494c804b206e065c1c38e1709e219248ce4079874618e475c8fa700e60174304807f07b601e432683711e7a1a0c85343719046385c821407987463e9c1ed83690c3e398c46a88cd15822b4402587c911a60fec1b888b3214a079473280790c6518e63048369206e3cf48cb864d25960472304c01d00ff0e8c304807f074601cc7c68f4b00ba3e9c3418f6080ff0e8c03f86099f1a3ae42f085b38c9e16ca2f0c61f15a2100479f407f87460f6c1b4807f009622cc7c68fa71ec101fe7c6807f1d7216ce7ce8e171f31168e3498f23191116562c385af02a91586060822e8a6b0d0c0ed43a380e60e8c8a44513806e10ca1d1c0731f260e8c2899447097e4a02289c3a300e63e4c22b807306d2349c00e90a3207a005c9e4445788ae01cc8a4445787460f6c0258073086240f425f807308ae02848df445780e6511c8dd836928ca46f499b934723810e8e039838f0e020e8a219c197068510c603992ce87470e8c0398f9308623fd4200801d207a510c039944720f110c60399149003a40f434190a304b6510ca239452874701cc8c941e9897607a21c8c4f11a2502362ac808c81fb2e0c07e423384660de46938fe286f315642009267269227f213dc4f1070d09363ad91ca83d3097c0a240f589720b1c07a416b8862321203fc2c70c9e156c942925f100e01fc09e40fd97862d7a046c401255101ce2898073289a03f4126808d21fd03f6289807305324d141d0942d08ae151c0b58364811b031c1b4812f01fa0de40f4801904f6023400643798b2a03f6097824d0a6a01cc063851307460de49ef926b03d203f48fd915723f247dc8fa8fa32166192c0f28b1081fb04bc0f4827b06d2031c039808d001a061c289824d0a6a4d141d083911abe02441bf91b703be03f416382810a9a2e021bcc24d23020de429a80730a260e8c126946f261a0e9406385610cd612c4219854d236e167e1638599a36231648da4379849a14d4039851307460de48af408d80e602349aa427b818e144c1b481130b4616649f08432849b093428980730a6a0e8c157827a8b2b144c03993450b66373444a936d002a02442d1424d8b2a167c44a917d25ce09320b5c16b058909369aa842700e6357c29a851307460abc126853500e6144c1d182af018e0b1409684f7171604522cac3db0b6601cc06385350a260e8c15793450722109c6af85951a9603f22d9c0c70a2601cc9a283a106e6115c305938f0a8e0a6447c458384be2f722b4c6390cbd14a60be815c89f73cf415740c3818608ba029cacb11ea014a252cc9102363bea21fd3b70bc24d121b0c76f235d0c3618691b2846746dc2a48ffe838710044f8416d8cc61934a37411da2864274693917c80e701cc119807302da144c0638361023a50b49aa930d0c0e37341ec84490b4101ce03981c3207510f6850825f236505be9f68609015105b60b6823302de05b2119c23305ba14a21b0c0c7268a04741f5931e85bb0e849a284490bd505b6039816d01624604039816d01620b7481985350d9a208c2c142dd82da02c40e1c073008d05b60e1811d00060004289836902d9047600180010a2650b4986935508920b742c085a1023905b621e942d26aa05b423084330bc626f42b4416d894a4d14a16816c867f096c1c941c3867e14d40e18361230d0fbe265864286c3031c1b4800d231a192c8be930d26aa0e941f786e28387070c81881c32082070c19f8535018e23b482390270c960b1c366927d2085070e19f838f038610fc06381c3067e14d41b4856111da003416c915322361e2c8a841c3867e))) (q (ReplayFast.packedGroup 6 0x31dca2a440b830201641e4c039016506061e485f925ce22ec0c0835487df007c7b04181882e06021e4c05907910fa68518d2723050f2649080392862163c208858b0a3e16b42d485c525220e1431e81da836f06dc8b543c78c9642b48e486bb233901a61f7864480b322ec0798059234a16bc02c9187072a016403490dd28f2349a034c069072a016401c9197039a429a034c069007224842c784110792102c1e3844286ab006c45d41cd84b612e40a9871481e700e422982210b260d52034c5af117603cc636841708a24b9c27d828d030101662d7805880b7525ca29405980d224841b5827f117601642a6857b09f60a0402d84d7039a0fa48f38d2721950fa694288a30b6a0fa485845b59a4e427a0e6c27f039a135e33194790c963e748c690ad233a1ccc8e443e9a82e475a0e6c3e9039a4c421f4c8cd11fe0fa436683cf003e3eba1f4d2851146349c24c84f5003e3daa02dc28d05120dac02c805b07d2060610286610cba532c34d81810d550f1e9cb83c680b700e43dd805b07e903ce01c81970bfe4b9c45d801b0b5e1a9c205926107d20f3407986aa8887135c1c2440b8072110c2288303081651a2221c039057a102c1fa41cd9a4e428a08fc60d0c2613a203bc4f5039901a601c81970bfe15bc2bd86631176006c2d784fb05120a3435380770b6a110c1f48353017a024c0eb80691c1a047a366c01f1f5901a693083cd0c8a335c03486aa8d4f16bc293861300ed1a26335835707563f5a324c64b2215164e04b859303b5180663a865c8bff057c2bac57502ad17a60af8c5b02ad16d616985b48a3f0df41e2858a86630a3410e833082570a240958110878b00e4302845127850b1618f85870c060b1207bc197006e233c07b815686fb1804305851f06f909fe33181b6812b1134009809481ab031c06a41b784fe353c0db42478822020211ac235048e4cc213fcf1d228217ac1f083c5009609fc7c39146878b45042f583c507c209fc84791471e76450a1e2c5eb036e0f8413f812f0bd24ffc847864d078a452c38f8e1722a207a48a745e987c204bc6e183e1212a0f140cb8755136e45bc8b9830505021b2470b91708b5f065c14982e5136e17a20dbc395036e01cc8a24507a71e17fa0dbcf1d036e450213fc3a322d906de8a9827f036e17ac14bd0eb03560b6422341b78bd60a5c226839f289a0e9427881b6897f4a8496a8c56852f09fc16c91530bd60a5c0d590eb088f012c16380a1087e35043c4915087cf1d8c152439182ce141c382435f86be14241448114866717542c3427f9e3a450419985eb097e0f6c1d1908f22a63e048a181050ab212e4a0b889d24b209fc8a5803706d2065c17b92e7112a153423685870b5e0c14162815505020e42199d1410bd612fc19983a322a615642238037018a24840cb85350a4e084421385c107ce1d5444388df22a112fe25f8f1c8c7336043b4452f8a5e49aa319c03b06d60314006861b268a0e7c284851906fe4ecc1b244bf897e18e48b6909522be12e41ca91650c6645d231cc5eb089a4d141cf80c5015906de8479149036e450a056c36b006e065c17b83f30ade02b2319cac1173517ae1ca9144897f451c0628037072a4514226839f097e17ac9d9844d0c360e7c1e183648c13150437f460786da031c9e640638192018a2f0c6030bb6178c1be45b38ab227bc925929689931574163934a863f174c2c3860b0a3d092e63e824a820b450c012914880c70db49e68063020a0c7a18ec6a3099220da17bc0ff032e233c8b1805905ee0b4c00d831d01c204422c0c36d119e458c2bac2f70a2b251416944a98a2a0634a3a857505c90c7e01c8581032e10e43034059832e00c4467916305ee0164169831f0125018e1b6858100c5041601c836d0b020414a0d849d095205e44dd406380c6181a2d2c64d06ad1486290813c8b2b00ec7388585087113ee0cb937f1789135625883fb1dd912fe71182bc81ab1a9c149851501a911a61b3803709aa1834587852681db10443548de3192a11a4000860501d90ff61498bc480ef065c096837d00ee114428f4077832e0b1415e8076879f13d4a3643c9807650c40b2856f0ac6169409a83530f0a1db21e3c54705310e1e1b588b286e3000c00380df1ded05a6263816881671044a18858f0b16182c306885f01650cce8a9864b22990bc601c830309fa0fd2119c11d046609ea173cf1705c34a6437b427ba48e0a4c777423386be0a4c4f18ae882834d0c1f2411d823a02bc0a080790c9a4a9c25f91cc828304740a08233028202bc08e801d00f20e8c1ed8e63009609ec01b8561215509ee97b907e8283349c03c811d28ca050208ec0af1f35035e00b93c90e0d02be057811d01ae08ce03c83db1a4e007411940d7815e01e41ed827b01ae08ce41184bf055d035e057807907460f6c731804b05c242b45de901301ae388c223823285c30da400b93c925ee411a13dc01d023902be08e80af04b601e41d1945302a6193445388fd1c3e007413d84bb25823c94278926b05cd09ee82184bf239502be08e8079015e11ec13d801d28ca404c32684bf214d09ee03c847b04f502be08e807905c202bca32864d003a0b9e81f84bf238502be17080af1c2e438a057c2e1238a02bc03c42e1823a0e8c0f282e104ba0f3c0a988ef057e229c46e88fd05024e4c9c481dd03be) (q (ReplayFast.packedGroup 6 0x8ba041cf172349010e2ae818d0116020c17289df09e24fac4fe88a10086519a06ec6db058e157403a85751092247412882530e921d1c12b8315050e215c42988211306065406e8ec88533464493e8617236502ce163855d01f20a6414e91a5016646a214ec2b7232e0a748cd42b7858e15d4424825104aa005c15b864723990ade163855d08560d6c6bf82b71116201c19e4299a33e46c426491b4840b016402f81b72356442c8db918d0ab6147c780942f0502475427a85d1251d00c616c81ab00622484007800d09ee43b44c441b79176005c5b7918e82db017c02c85eb02da06ac875944305b245048a98447229905b645d8017228502ce3c4860f1a8213c41a787a9051a0462038c0f31175017e03880b300bd041e8c183a32359017e038805f03f9029620591a080bf016401b8197040a02941108e3103062dac22b816d00be0b541df846f08e9029602c8205032e01c40839477057a06dc05283bf063e0afc5c58bc4836f06dc14c410780e2041c0fed31123cd041e02c803706d608142b788b3032e0f1403888bb01e626dc2fc816d04320b6c0bb8155057e041c17382e4820f51e45c584fa815b0e548b3407180b200dc2b0807128861a0c7368197040a14d4056854d08da08440fe8587057e1834293842705d246348c3810723150ba6a2182e900f216648db42e9a2a64534083915082af1dcc8c040e1880227f2052c0a5040901c603880e102ae0ba4a1791ea85d350bc7d4415781c2055c0388197040a0b942a68d6280e3038402c82e900e24e7c110819316d60b540cb82050bf238c41df82db00be0bd423a407180b20ba4459836b02ea003c01b856101c2055c0cb82050bf20efc2a682bf05a60bcc17a866900e212c41fd833323de31648f84333a71a478c8f0829d23b10ba60708333273e08140db84fb01c245fc14086cd09ea007c8ee8fae82af192c8c640e182ae081428d80e0814b22cc3108175001e065c4db818d052650bc1df850b05d2111417987170149146e2a68059006e065c4db8293285e0b94285862709e205dc24c8155114e0afc17982f910960f7c7c4927923950386102854d00b20384459836b063e065c2fc8bc5077e0a0415f82d305e6094c3348671109103860ab8333234a0ccc1028157036e016427d80e1057a0a662c3860d0a4d03861468289032e153401b85611176146c15f815502ee038416d829904320b542788b3b238612642139197075621e228dc281251e13d48e6433384420bde0cb816c81f30abca3740a581f216a405242bd961e0cca0dbc5d5057905b601b83dd01263b440ed415780b2065c0db82f70a1601640db82f7032e00dc2fc89b708ae086416d817702aa055c15f816c88af2d3c04980b50a690bde0cb8663006e0b5497385f905b605dc0aa8157057e0bd40b682e50a36161c3068b0f0b5611d4293416d863e2f14140816d24e106de0cb866300b200dc2b0836b05ee15342b781b70a16115c3258593914a525a285c18d15d226dc10c81f688af00dc02c836b0ac20bdc2a6819711660f1445d84fb05020a3422b82d302aa03846b1829888af065c01b817717dd06de0cb805906d622cc01b83c505aa4b9c2fc82db02ee055415f81b709f62f14173c50b05e106de140928f09e20a6409482f081ef0e540db40af9be6479202cc059015e03dc8c1845707c246b207bc059015e02ce8c183a3015a46b2057c0590166028405740b38b5e02be07b80b300b20b9c85590a1015e426a173c05901ee02cca2185932302463417391868b27510c08e946f1a4d03de1f0805881670164a21827f229902b6226839f289a18cc0564059816646840598059228a46ac84f919f22fe15642c9918f12423fc407b804b0af20cfc5bf92a08b27096c3c840b380b203dc059804b0b2645248d690a32382460c19f884924ca0d6ca1791ba8b2703dc02c80b300960e54a1782c58a3e1574162859319be429a2c9c57510920cfc78b91868aeb499494c8d6517e1147e8db94ad239d135e6b391fb1a4e4362059c05909ae51dc05944d780b203dc0258395086623ac26b8f010a2b13d46da88a710960a04a4990ad0e1e463226bc2af11d63b2c2158451803e3e5a219c01f1f210fa66b3804a87931b34765842b1f510df627a87e4858b51bc8508d27230108160cb80370aea233a07bc5af032e00dc02c837d058a233c07b815702f614520e6c01f1f95064e71f8221006e2d3c1228f0a830338fc1108037124210ca02cc8bb01e601640db9497213e349c8bf4059917603cc02c947901670fa41ca4059917603cc1ca818100b200e41028193230e429c0e680b3232d064e01c84510c964a140c988a30aba4e549f584f1079200b434f84d72136505c8be44d7a50a211c16382530fce1f12228d0ad231a0734059919c8327064c87c4443a15a349c8c642058302518463e82d505b6016445d8443003651546368205289211443c1858a888700e4a188411054205943b083850c7a2ba21aac01f1f6d060602c818106aa468445d80f3292e110c91d90cd226215741e492970972483a221c8bb01e6525c8d590fd23521e242ae85790f890d561aa840b803e3e4a1e3c01f1fa10d5645d80f30302102c1aa91cd09ea465c8e186bb214d0d56205818106aa0f1c32591d4878f007c7dc8f6b09721a221aac4f5078e13d494288a306aa) (ReplayFast.packedGroup 6 0x6c025813928c250bc35292610356026604c82d68357156c66f919723962cd469e41398062012c0d582211e0238fc14081e1015606ec09c81570f0e1d920ddd4710f0e055c09c41ab8096156c66f8450820b1a5c11b8b570375006e0188105006e00c400d82211e0238fc0cb8b6b033f024c12285e9032601e6a3886930e9a196c87a8658803708141ca80430062006c03c819f096200ac0d586e90c9a0c420d5c03108a2187c9328197006e115c10c81ab2491067e0cf86e90c9a47345df91c2833f0d5c8cd8803238d01e601b8031124215840308bc300f205de326845080f3019414080cb08d1006e018822d00f200dc00d4079806e15845e1808328ca054c32688a7239a5104853401b80f2188400682d5006e065c97385f916ae0b6c0aa817702f6006a03cc2d525ce17e403c8b5705b6242c0dd40618ee200ac350803706ce2484006838300c21cbca47819f0486083c1328347059a2a9a116c7710d420b5411681df03ba08740fa8b57154e5092116c7710d424bec5ab932e81571a8416b87710156064432d86930611085e25882d518fa0f7c5ab82552722054c2a68b22840b010c21941ff896200ac2048713218106ae2a6807882db007c7e4415789ea1d4c37541398372474209ac2d5032e4b9c5ab83be80f3065c03c88ce820b0414085c1970a15041616a8c7d16ae0b54a308c7d05b600dc2d7817713a103de00f8fb8819715f427d40438086032c8d040f382a621dc4548f928197010c20540958eda04d494840438bd6010c01880cb22fe00e41b5918f012a4cdc8d340cb8196071206ec01f1f3d032e2f58043007200c41b5933716de007c7cc809584ba054ca544083803e3e6203cc9b716ad017e00f8faa808717ac01888bb01e600e493094310822163c3a7854d0ada04e43b6929105e207e409a83cd070a12c42a084971bf6335a018c079071e017c02180310e02460a03cc043006201e47808e3f050207848a4918302c62dea03cc043006202b48e0947923064a144238b7b018a0cfc880405f808600c402f8083020d017e021803100be479c00f8b4080bf00c4021805f0196012c04a80dd1e020a048e091ad058e01e412940dda30602fc85191c1234246ec8d6833f1b7e0d6a04ac043015901e63bd8849030e4994257822c8087025402194430062017c07b802521da06ac27b82d9248e009421f8d41020a037408580790b3a4862085c1ff23c103de1f0804281bb487c03c91e2812b00c40218083288603e404a80c50e0d025604a80310086020ca219247087e03140d5804b05b246048d8855d058e35043c491b4812b00c402180832886491c07c91b722a60474731911c8107513408580948087010c0188025010617ac8c78031004a46448be919d0c9e031427b80f71b79020e02180310bd6020c7808e3f0502078406e9499233e45fc8d58559028237f43bd8253030e21241169265164905060b18e3681bb020c2f5804300621b7406e815706b21d0c8c040dd80621b747808281000603742ae87e5058e13d4129884924ca4a6424b84b1071a0fec3b5942f236903767808031236e02fc149851523a9020e2f580430062000c07c80dd02da467c8bf8559040a0b1c0a0825b04ba427c8d384e3071a020c1fd877c840b45fc6938e368283000c128929b109212c4932814082db17ac021803102da02fc162416d81ba010c018941501f2000c2d940f78ab2096c1288397109103768d5804301f217ac01886dd017e135a021c0430062016401280cb232e45f48ce918f0c96031427b90fb24fa15742649199292a466a065c0310167000c06f405f818a00c2021c031008601661108f0108a6042430c404381ee0e540659092806300c4021810707c2010e05280318062037402f804301660164341804b02da02842ae944301f2081408e83791fd908162cf918082db0dbc8c68079236d037602f8043288602cc8a9914d052e4502059c3e10087017c02181ab006201640598f0105b20a0406e94991df215e44c49253233e45fc7f882531b7e4dd206ec04300be02cc0258f0105022294a1780dd0dda15d442493fb231503768c0837d236902ce02f8043035600c402c82d901663be40258579131246ac929919f03863fc2059c0310bd6010c07c805f0166012c0b68205230e03748d842058e3a10ca0b6c437236a0a8c8e640b38086017c28f804a808722ec079836b0062017c2f5816d008602cc2ae82050c9609348c382c70e21081645d80f301661574102857922fe1c4415091a6840b07142ae82c70e22493c94b9453100a007c2588255027a3e6436a81870a1502ce05990f928ca0a84883416d80861b840b69497036f192c228416d8aba05b42bc91a918b246920b6c43711d502ce3249104808722948d5403180be01640b6803107c2010c025944301f202cc73191808167012c2ae9443058e02cc8c8819581420472059c47b046646c47c891af0e324a5c62c9285236612c48b491b48087017c018805902da510c1f0804b01f2010c73191fa808746748db847b046500c6102805f00b206dc0d5807505b200c433182211e02012c140804322fe46040ab818d0c8e462a021c55d058e1f945c08c670b960c5c10b842f108100c602c805f02da06dc01882d9040a012c021918722fe1c748c04043858e03e40d580b3053203748c78ff10086))))) (q (q (q (ReplayFast.packedGroup 6 0x123c1fb831302e102b600e8f6e813f00ac16b84b1057e322a009c09f015e129c23d80ad0166004c70f8ffa816708cca0480b2815b02b40098188815b11ec059801d015a40ec7118194816708cc7c840af813e00fc25380ad015e387c82140af9c3e2342056c25d045e11ec00b80af003a40fc0f288ef0502077411c80ad03ee26dc09382b3027e1842057c47b002e08cc7c880b111da08d405682811c4a07e420d40ad83ba08e407881f681570074831409f9a9e129c270809f1c2e2d4a04fceb925ad026e00e816b1f810266039882880e3006c03d802880b750bc014c01b1a9e00a400d807322fe00a40e2405980e645fa014c01b018e00a471f81e11e020a04038805907b6006c02d81930096185404c81b90619026693882c7013d016e0148f0104421bd2014c059055e01c41ed801b00e60db402d91ab234a2e6c9428d2724ca211c84f92531fe200a48c7840126ea27c42a68581009500a600d8073235600a406191a7006e09741c9804a80b70164157807107b6006c1b6861f250a349c40492651236016c025809b01320b1c2af835b0ed61d1c93e813b232e1004427409b855e187c93283db06de00a404f82c706b649f4055405b855e493c635861f10ea349c1b6805b0132026c8cb90a724a63fe47cb83ad1e5d026e1b683ef24a60bdc108809b1ffa17f48cd4099a15a494c04c405b806e0f6c01480c300b502ae8e58029232d027ea3291d2813710ac3394099855e473c7ff85fd2339016e1578d2708862f0c853863b2155016602d801b00e60162014c64127be174c26880290a0a02642fb8123032e0d941f986ce813313440148e590d460b5497385f905b61dfc36b86d105f60bcc17e89d1013e0dfc2b4405b8036101c00d805b010701cc35e405b80e2020c12e801b006201cc04c805b04ba00c40db94528133097400d803100e6164ca2940838036185403980798106469a038c01b00e617aa02cc433233d00c602c80708037006c1f08031020d019e4378f0c8063006c0338079013200c400d83e11c2e510c04d811d2132462c8c48f8b096e270c731861f230a012c3798fed026a006ca2180311c2e01e404c809b023a426409984ec8137385c1f08d1b2301026600d8067013201e4018801b07c2385ca218369023a42648be91891cc6235402587f7006e158484d826309762e8406d854d02c2458a04cc03100360f8404c871f2321026603c803100360f8470b91b5232246047c891b304ba054c45388dd11fa026c850847b075e02648d7409b89764b0479284f124d646ba04cc3a5043501e6018801b07c2510c70b8079228e0dbc8a680cf10cd01e603c801b28860f841b4914d228609fc32680d680f3006c1f0914680cf028428e83fc80c315c45ab8528804f1ba48c8401b80c207f400d803100ce392c71f81e11e020a0403080272291019e030801b015a46840188067235a511c6938b7a80cf392c8de837123262dec12e84bd01e5018600d803100c2019c8bf8e3f03c2002c9768e4b228246248c584f50292513a033c01b006201847258e3f03c23c04140805900ce45148cf91a70282156c190949e80cf00c400592ed1c9638fc0f08f010502016403380790096058c69f944509ea36d4453884b24b636c203cce3f03c23c041408e4b01822f0c4774067a29e454427a8e392851018600d800b006201848bf918725da019c8c59181213210ac7658de480cf00941b8917c80c3006c2f5807900c246948cf864d004a463c001873d0bd6006c03c948b00c30094005803100c2465c8c8842b0c9a4bb48cd8ecb173d018601886dd00164bb4030817708650186097924f0c3e222494c8067236a34fc0309441057e0b5c8d9407980360094001807901be463a03cc01b016600945b74067800623642ad924c80c3235493e884b04a2096c86b86cb1b15010e350802b0ee2019c6984027837246f200dc01b004e4682017c2c1245d009e205801b8086006c017942f22fe009c030917d2312462c2358f8a80c33c0414082210302012c8c091892316156c27a815709321e1c44f947111fe18b48c2402784422dac71f8f0100621a84311802b0ee2009c0048105032e024c04d824509062d5c632875900f219d47008309037e0362017c01b22fe006c0558043005e018484c809923be0ffc9034099a1320a8c06e402f8086006c055803106ce4bb484c802f015d0186018806128c202642d7813902150186030909907d200c401584b1045a032c1ab88032409032e1ab91e080c300c484c861700c202be1e4804a8157006c02180ae805f24847d48cdf0a9a11a200dc0430062006c01780cb04423c0471f828103c2009c8a281b9234d009e35082d70ee202ac0c882310da61a5401340cb8062010c017804b0196156c00d91a50c9a052c8d3882d17421f8c94b918f09aa427a0a5d1a50c9a156c28040cb8086006c8cf402f8062032c017410584422dac71f8f010d4a518411887990209032e780822116d638fc01b8197033d00be00d80430062467c8a280cb234a19340179465234d00be3529261231e00ac3b88217234600bc7c740cb8062006c021919f228a4694326814b234e097493e8065057e0a0406588ce829700ac25892971e2a153427881970b8650945e287bb07ba0b34144814a8273518416a8c7d0e2e0b6c13a84768037010c0188395040a) (ReplayFast.packedGroup 6 0xafc2c2815c837702c40dd42639f363e547c78f991f2618ac7c641219f22193418481211f2e3e2c7b080711a9e3e4c18b8f9504c63e3c70b86bf1f323e6c06988fb05ea0b2a131c64d1f2e0c5c7ca8d4f1f26098c185431789461a9410d42639ec20c5c2dd8f990962387c3b886a11f1a098c5df8f9a862f0a0436482931f350c562c88313851a31d2188c4c518ea3a1a185c64d1f2e3c04202430980e219347cb83079b1e0bee00a81fd9ce6060c0fe42f79a9e006a17ac18300323c140dc81ef083a1ddc63a86608437128c0f886a104d24acc10d41698d5205a425542f1802a18a2174c01904de31d43e68de904e61312173c1f129660d9c311895504d24acc36084ca85cb23dca5941af875613d4942861f1e2a228c43e8875004212cc24c8399035e0dda171c14524ae079a161c54d05850b5e802900307da3d0216ac03905e2159c1d342cb80e63e347278f92858f1abc1919424858b444c012910c85870b1c25f429996ae0a62160c0c72941008e00c8022857b0ae40e740cf802202a41058421019e324a15dd2ed20d90ade1b680c726bd0ace31b8f5c855f0b6c34b8600854b007c8d042178022085a151c79d1dc106d62ad8e4c80833a0c1858041036907ae0f5845a81d303a4096853307190a869d58118853b007c7b14095882202541c693ef0559056e1c4815b07190a660cc859a82cb00640b284110896037c1c6852d0ec251f20cecc571ecd024e0ce8092852f12f433582c11f9a48bc2869220850f106463a82ac850b40340a2901084ff46d432691cc84c701ec131405381be10440928137071a13a4296860d1b4e1ddc1eb83f100a64a42116c22d226106ee00c8411024a059409b81bb071909d606288ec84cb107426e838c83ef07dc81c4263922e1e642d4849b0c12139a12ec6a12995096e20885a684b30004001883284af050c2d84107912a041a126d0ad0c9e4282125c03b25a215ec2524237875608da11fc073047d09163ba919084872394335423f80f648fa11dc015098103c600a826d01e2074a0b9c4b702e504e600e8138846f0eb47ca423380664d62118c17500664a7c6eb422f802a09c410381d4845b03fc834422585b62d5c0ce83be84371fb42658268842f32340e8420f83ae083a10ad11710e1083e3528214840b1e6435282250d0a173c22e85db0b7908063d0874b18ea196a0fecc750bdd07ee83784b720ad07de07f90fc83eb08046468b5703320efa037c0ef047601ba0f9c76b1b7e0e4a023c073008e0b8a0f2c67f0d0a121c22e41c1806e17d20dfc5df268906ee9fb856307ad064e2718bc1093e107c5dc82770aa6195c0c941b9a66a02249c78dec836f0cd4395406186a201820d6c0190aad06ae0d18330835303144e8408f8526023a0cfd2470595065601b93ae80e301c400940298052004a02ec07300b9006e00d80128327151415d4191883a137c7764181889e1a4c13487ed0a8a3b0427e9473074d05962088693280a0594000838c82ef042c81c41719a9234ea0b1c65d02af1a5433c932082a70edc0f3414b803e3f72090c1211f21052600e8fc4812b4a442b180948283031c254413f8d2a0f5a09dcff30c9a3fe209cd0410c96411a09ac1e12725048e84c918081cf039c06a411d8f0a1962024c01f1e99004e00980490217007c7a540fd803e3d4a079c01f1eb9012601080139e3a004c0249038819f08ec2f640538d26118a024c0131051011e2a383d68027004c81a92f90027004c023804901fa014c0678eb92076410c348811c819f03f482390370b8240ea029c049046640ea024c0b1208201cc067805d016203cc823903d1f4e3ae48099043061e3f7c02482a120890126039903d1d72410c3258e2b009218943c48b9b0d16235492788cd28a62b040f081f303ea1f2463588ff04aa095c12c84b1038207ec02981df25c20a0416d86e70e1249b2029c7890c96084411184650cde0c1c02940f380e601740588235208e012481f903d1c56192c7d38eb90c3e235492788cd28a6404c821887515821f24635925511fe095c12c830f1fbe0a8482287890cf607040fc81fb0cba196c1fd876306ee1d1415283b30586154425a40cfa06e14bc08540b9858e15749f5852104a5011e02380b9003a03cc7c840b9826a011e21880470162004c3908767003a033c05c8f9a819f22540678f6f020f00ec31c40cf9ab231a2023c073259e011c00980b10e4202c40678345044e02c411a87670c960a04927861f24aa2b0400e8e6d051a0a247cd82db0d161c9c11f849307ce196a023c0730026048c09c926b255a13c42138107008e0d343b34139824604d61198046824714bc009810b816208d41b4841115ca4a4436193f6811302242014105882239c207ec073074641ba079c0b90239035e0f0828481a7097c70140cf8352077a065d04f004a4122061cfa5004a3e7a059c1010cca187a009d3731e3a004c2538003000e01cc06984e1035a119c05940139e3a004c06584a700e6041c06783b91f4e03ec06140cf87720da4067903b25da0472067c0b324d613c412d8073020e054c00e88a71f221254960811d0962092c7cc40cb8026129c03980af019e032c81e8fa7206d033e03990a3213a385c07e40cb815e0074061c0731f1a3e9c7c940af8a5e186c0578001082204dc57281250c7e1a3a057c7690892)) (q (ReplayFast.packedGroup 6 0x40c1048660812f03b4018809681db025c05882d0812f025c0598139012e02cc0968097020e03ec20a82cb292e0fe4076858a81f7025c0599333023503b62248c4e815f044408c93ab056a0af204bc0af16c2025c208876d01da19743bc801b0ac60a5408186df0d39025e057836b0166025c05880310306053400992ed062e03ec798810d003a02cc00f9054821b02cc00f830920da41ac825873920ce160c80b41039ce6060c16d8289029d03ee01880131ce60c5c1b592ed016202cc0008f1303aa074416d81e106221de49f9865b07f61a1c07d8103003a1ce2081c0b3003e0dec438801d11a641b4835863120cd03ee059801f003a415204bc0af06d6025c248801b020604340878d8f002a4adc0e88dcd06220a3407d410f8206025c248801b015e043c0aa8001005a1d020aacf1303aa3734754827d02571de46fc410f8166007c00e918f07c240da086c491000e1da40aa4103812e124400d80af0206000c05f8f1303aa373475481b0820704341f5840d06d6025c248801b25da00d40578107256e13ac2f084fd020614241f085a10741040e2f08463025602449b683d303be0a2408781030e4a152a095c12b061614ec29e8279022204c414682a4861704ac08981190a8e434c1468e7902620a96066942304b30ea416d413183ae0d0a04bc259012e0fac1e581308363508c1d4827c826302cc0d883e12501025e098801b012e3734000876903630a94059409784b2105c098801b081a02bc184903d007206c404b80bd296a03320d8c03925a20dac057821903623c1a12cc10d02620fd401c83092079043605781070616000412c83f7021a2e22185c30b0036181c009430b83a2373432e81ed284506c63a78622821b06c408642a19bde395470e8916829b15fc35480c702624ba42568c71089e110470e87570cbd02be6a6814d007200040598013042a3734057928101f700e405980fb00720dac97680b3061240fc82283b70542410c79a8510854302cc70b82a0815f00e405782d181660074150c01f207105361e5814c8337088c35c834906560a820a6c19b029a0dac00681c903ba08561448312833705341048003062a066a0aac0b302aa0c2a0cdc25b016607740ef84c5043a066c07d802500ba460a0cdc0b301f6055605980250549053e0c184c503b905360a680c700350536419801a820f041c00d80e7005104b6039811b803e525a02dc05b0025041e08381a30236066c0968c750bf20c7a096c14d0346053c07181ed03a2097406640e3818a2d5c16d828d033204440aa81190a7a04b400a80e303a9053e083814d018a0d4c0308779059a196c3308487029d066e083814d034603140c18e7318ea2d5c16d80610ef2196c3308695029f053c00c80110849053e062800d03aa0d9c17e82990849046e083814d0346031405980f9030639cc63a82db023600346e681d506d20d9c1b6836104e209cc1e9824528ee13ac1db830d096e263a08dc10701f2060c0d18e7305b631d40598019048a046c17982f9039e196c33082d103c21a1c1fd8361076e0854786411b820e03e40d1818318ea39cc16d814f002200640a680c502aa05740cd83210c0216ac89585870d0219f4073811a86430534062810701f2068c0c18c751ce60b6c0a78155033600440ae80190d2a3abc33087830b0e01cc17fc2cb2931053e008801500323a0c0be865b0a4a1982083c2ff029a0dac40a80c511da00d40d1858516f2053c2ca9427032e066c0cc832108c6041c15382350cb63a0c3a8815c864339cc5ab82db0ef2196c33a875c8617007c8c742ff81660b2c17f80b107c204e217fc0b30616525a14cc1a91571053e0088015018a080c104829918e9010e04084190085053601980370076002400081a3025e373419081e103da0534149828d062a131418881d527e609cc17f82fd05e6196c6fa8695029e0c8c20e81b9066102ae00f80aa866302cc00e801f03ed0c8e0a1837301660c8c00f91a2864702cc16591a9003a404c82a93f120d5053e019803b021e05642d585fb0849053619081ed0002373401980370076068c06280b306460bbc088814f033605340cc8c75098a075417f86610cb637d434a81df0cee12043ae833106ca10749908333803e5262198cd210a6e14c2191c321006600ec00081a3018a0c8c09685330a7a04640cc852a86470c8401b803b0002068c1888183063d0c86000862885730ad415c81d2863f02cc18ec01d137d0aae15594aa861700c400e9038841f004c0f7820e842f004413784c3042d0c2600e80b28597007c05941a383de4b6a0bfd3f5039d0486063831c81b7068c1a140b3824202cc00d8013080e0484059801300621162059c121016602c47c78121016600c420240b3824211645b0812108b20b2c05980af061502ce16580db03e20784090836b08b24bb40598fdb1fb23ed40bf83091f9d05fe7e9870b096e18ac2888fc1074a08d408083a1073a23ec28486b709fa16da059cf9b1f323e347a58f9502fe3e4c059826282ff01cc0bf42cb81b607c4090836b08b24bb41f0803904b6101c13140db82420b2c01c825b08b200d420380db0c510b2e09080351e0a0b2c039830b82fe3d2a184c07308590b2e22c81210c52000406dc003002a3cfc7cc8f931f1a3e2c0168f6104be1c543fb884b01b643c412881611ede) (q (ReplayFast.packedGroup 6 0x187c080903680a301cc83a805120b5053602486ad06d24bb406b903f004e004c1b492ed119a234c0369044828307bc2628c750751039e00981db064a088c10180cc81af004c0f893a526da0ac419280e6809301240bb40d3802a363c63a831103a10206013835c8093004c03e82a700e6012404080cf9cda1aaa040c0130102060c10b4097804e4d9a040c013010202c4153807306d2012404b81db03be2454990845501a6033c0a185071b220dcc37d81030d5609cc93640d383920c52067c0970092077c15381db0cc2033c1d086fb01a6060c1b140d380e61aaa067c097122a004c04082a700920f6430580cf03aa1b1489b40cf816201240098081012e2454990845500e60f6430585870a8e0a440008003002a3a0c08182f902ba171a04bc0130102025c0b180b1013e19e4895409fa7520e7a04bc0130412040a040c0b103e21b7c993936d04d202a42d1821f256631d203ec0190372107407d40499a9e012481e406d877a035c78240498026012417a80270092385c82180130d7e0c5c03e92850c3e235c028905f20b6034c183901480a3014456040498282353c024806d00260c5c3318097013e033c040905e8283004c18b92ed1db600145528e7300964fd463a82db03a209cc1078204813f009c6a7804900da3d3c0288242812f009c00f8f4f1eae372c6e781ae80fb009c82490511e9a014455b404980da0124021801300da01f41a8810280fb387c821801306ce0c5c396807d003e0aca03ec01300322ccc0138013003e07a40fe8f4880db009c0098043062e4194825906700da0d9c00c8e1f0576410c0f490171b1e07f2036d05500a2025a021d03900fa010c554806d01020eb47ad4081804e0144335406d80a2009c1ab4051896212dc0a0404395523b5c00980430dbe01b2021c06d004e13d49d18013003201bc0a6904305d21a840218771010209bc0288247058e0b3c1fd94b90a9a1b4c47082551fc24064826809f21fd0536013801309ea163400c8e07071610441d2814d0dfa41c20a6c0270c3e1c2c94288cd10fa240c469839918c6199c317407d80264bb476d8b5b27460d9c1e9845f00fa3d3c82b80cf0856263203ec02706ce0f4c22f88e5131a10ac03e8f53156e12c40fd81418056410a09dc4b90b4904e601388ca826b12e4096cac1021d04ae080810e82474a6443a94a4821f009c30f410d804e1cda083c0250172409a07cc2710205033e1d683b120b501be06793ed0152324c210820b00de1c6a078c0bf02360f0c78281ef07820064188819103320a341b285190231039e111869b0c8502ce0738140812f009c7a89055156e419a044c1ef02fd0216019937a8097074c0ea82090989009e04b804b0112009c0258097010a02cca0480eda0563cf2025c04b00e6025c0598d4f0665012e04280b3004e025c0258245003e00748c79037021e016a025c0f10c9e009c04b810701f2012c885824d0ab612e495483fb0802016c08180ed1ffe1dfc3c1913727d9012e08380850166009c04b801f003a043402590fd204e043e18b8f3c821b03e404280f10632009c2ad92a907f6016c081877901d903e6042809728ee009c059805b062e007481e801f1e7a4682013c085012e043c01380f9018e00948d640f9812e043c091810d010a009c07c80b301e204ac1408215025a353c0f891ad039e07fc12a824f003e2124560919e825b043c04b812b051a0a24086821501f202cc165801d233e26fc11a8e6f04b104ae08694bb012e04349d280f9026a04b41a9812a826b04340788107040631d40ef821d033504b608680f11bba02ba086c097021e02cc086801a821f025c07c864d0166043c09c801a821f02cc326812d1c2e043a096c1070e06025c04280270c9a03c4853812d239612f412f8b0d1ff200441058154825b025c09140f1810a025c08380b301e2003c0968d8f1b9a082c0fe8bc1004e04d409d864d0e06511c8e591c3076e4a9209dc09701e2003c0968d8f03fa02cc05f82cb233e1a0c18e41358166025c078800f025a363c0fe82b7063904b600d801306da4b2a078c097020e04d407c8097010a041c09a8027027602cc07887030c9a10040969447027301cc087412d8c9a02cc2ad92ab003e472c70b91a481e3041c04b80bf025a124400d80f1002a0b2c8cf85f10c5200f42fc8310826b02fc02d80f105f504b604b80b3235a0436039810c810b025c042814e8113043405940858272005c05f8085083a1064096813501121084083801b01e207f40a64139811204e4165909e8273025c09c814f816602240864139811204e40a6c64d021e02ca09cc139003202cc042841d083204b409a80890842041c0818e1f0412075412a826b05963fc48d381b5234104e6042841d083204b400d8135818e1a342828168825b022404b82fe8113022408dc073077a006a044c085083a10640448073012e02cc1e183650a32006c9a28d15063902260dc808906fe2242042c0851c0e01c2042c097010a03e4096805a810b021408d812d803203ea08dc05b010b13e4042801b0166025c08680191b9a025c0598f05046a07bc00e86010bf240ea042c4f90962041c059864d00361c0ca23873b113e234c042810f803e4692042d3d9074a006404b8107010a02040508f052386472c09a827e821b007c8cf40fb820608241dd40ed8036) (ReplayFast.packedGroup 6 0x9f4954817b186103c607783fb07b6010c6a7801b20160094078900d290a128c0f893a5019e000435081cf019a13fc068843a81e3019c7a140ef8e5e01bc80786611a9e006c8058025096e3d0c06782432019033ea4284a3000200543a880c98e9e10d2037c06b05ee0156397801127da1984789877904f9003e9e2939b0a6e0324021800f0066004410593ed0aaa3c4c75484ef00c209f2021c36700864bb401440439a9e010a024c2670871010e02182f501de010c1b392ed05ce012406984d900aa4b7c09f93d8809303bc258804306ce4bb470f82e70032041408f852d05424d84024806f08ba4b8c025825501e202f41408149025e053c0a28e2f019d053e0978f73019d02f600e80bc81e3010c9b08021009103be021836725da387c1738019020a0e349928419018a03fc081818300fa012477a80d300960f5c0f082551a420a040ba801d06ce07ec05ec5dd1f7e3d947d08fbd0d923f0a02ac0d3059e02f2021c055008502f620c8e290afa053c3d180ef0eba195c6f440939bea3ccc049814080ab00641b38051804203fc02740438032373402183670032041406280ff001a3e3c11a80f080870924021811b1e0a0f0402a81ed017a0504049801d00a102ae1a383271bb9024e01b821d0125010e1b38019020a010c06293510155010e00c8dcd06ce0064976926103ea1a8409c8177119222240629351008615941fd838d27b212c429f83d7091619643b191a723462da48d441f5825e007411641758042049e915922904ca489a07ec03703510346330865b090e3aba05dd2b30c85008e01184d11ad200a205ac25501f901ae00785cd0035003e00780c102ea08cc035400f80d6003c05a85d90baa0efc05d81d51e26084c96540bb816a17641df85d30afa030403581750066081c16985f3178902d605a820b08e902d603580bb016a0e1c2e6800f0b5643d42c3822f1e26089205dc175001e02ea035c00f02ea01ac05dc20b263501ae0358489286e02a2035c0d10b9a030423a806b040e08c405d860d0c0a0c3c2c340d1801e049c0fa80d1048250dc0e84127824e09b414d40fd81fa0942120c0d1091211d20c7c54d031d01ae0ba8033001e01ac120847484d312dc0d041e98802025a013c02703d1099601382e284b3009c1424067804e019a126c027052d091e0138b08848b009c39e4243804e2ada11cc0270a91083e01386f8840b009c23c41ff804e19aa0fec02705510516013814483cf009c0f341fb804e179a0f1c0270f7d06e6013949a836b009c73141b1804e2d220d7c02724b9069e0138ba08343009c9c64065804e01920cdc027252d06460138f14831f009c931418b804e49d20c2c0271b9105fe013928482ef009c9274173804e0f920aac02724e1054e9968642823b12c41c583a504aa1acc1724107804e36aa07ec02724f503ce01388d481af009c1ff406983e24e94034936c80ef35b46d683a0809f013c0bb4057841231d40c285f303b20cac14f859a809f009c027904300e6385c02b8077207a411c942861f206a201c42388a305c240ec13a810680ef013c821807300ae40dc009c0130c520ef40c982e904ca12841e1828300ee0d92059c073209d01de0d38519051a045a02bd03d0026005480980570026006481b4057804e20c40bb4051809e410c0248e170085013e01380511a9e1ab402b80771eae4a144818f5d00923d64027838f0166031c7ad87890e16063c372828109e2046408a80d7069e434c1e98f4f11ca35ba06bc01300de006404a836d018e003401e80cf042a1f3415681ed1bea5172067c019023204540cc82b901a603a4025405780a21ab4024801303e202cc0674051809e0e3c02480430026014436f86ad0032025407e8aa9004e16cc0794051809e0124028805700ee3d3a067c1db25ce4e940c580699c2a01a203bc01f009d015e013804f071e012402192850c3e240c43a8aa900261cd41d288e5075a39e40f88f5d0e122ba403b8f5a80a3009c83b8f5902e64172027d039009e2e2402880d70d5a01cc067404f804e1ab406b8049207205a411a80510026015c0b189f502aa18a40f0804f03aa05fc08e90531e9a41440a9904882ff08540094169802607c40734155804e004c00a805701ae40e40398f4d20a241240f18ab680af004c0aa801501ae40e402886ad0092039c0f681f103924cc40b189f50cbe1e140c581df050239b40139285119a2d2448188d3203e409480e80572045055601380d72072014400986ad009237340aa9285119a240c469903f2082411402b9046809f44dc027865e81cf039c0ee4163813e3b8c2ed84ce82ab004c6e68235023a0a2c1478c751c22012a08ec01303ba07bc11c81df04460cb40ee938b023a1bbc19c83a0823b08e40ef8223065a062c11a81550e0a0e7c28b93771dc604720aac23503be062c111832d0e0a0e4414883d9013e183408e40d7a072014400986ad00920ef400c8f050dbe025402a80f101ad053e0d0815881e3001c0098f0503de0ef41e083c301e20a0c1a08c750cba107427285e106c903c6009806f01e200f20a6cddd0609035e00986df207e009c0098f0503c20ef41d281e706d2004c00c800d248e4112028c02706d24bb402486ad01ae01cc0a6861f00a2053c01386ad002641ec7aa9059076e2adc0f3873903c20bc20a7c027029a)))) (q (q (ReplayFast.packedGroup 6 0x1840f8838f26da00d49d280410c261a640a94041a74a0c942938222806b117c01b8091274a00d422d86030bb60b7c9968e78806b1a641f99412801f002c25186a100c200cc0f880430b0a2de473883eb008219540e881cf000600549fa81cb1e1e038a005c0c5001610a42c28b791ce22d84206801b006a018400780151b1e034c45d8b570826178c19784630eba194496f400f801610a400d8b6100c20dac9768e7116f20fac810858500d210d4042400b80860bdc019800b0c2a0304077400b8016353c00782f7006601bc024400f85ee01840218b5703de003c153803503b61d4432c81572661003e17b8033001e010c024801f04c50226010804e8093010c004804880df0bdc010806f021501268f4900123ae479416481e8801f0bdc030803300864bb4352800f06d60122042c75d0ebe00cc0af826702060d441048201019e19d45bc406f8066010c4678037032e16140d4806b0b363a0c10480d080d717e40694057a252015c0e7406983462d5a024c2090ef20b340244061840607b4066403380d600cc105801101524fb40378f1303da2d5c030827d02f606a45504061815207b4008820b290a036201fc7bb073e123429340098012002e00580c5006b01cc00d86bf1c2e0da40218085006a07c418b93a502d20ac401b91331cde190c89d84250caa01840448068806b0da4039801b010a010c04f847d006a0d4c1048779059a196c6fa867501623abc3ae4035808601cc00d8369010a00d404f8e171e3200fc01d858507c202c46c0815d01ce0d7c0f68b56807f027c23e807300360da40a18eaf06e6040c8b1927e806b01cc00d8369102a034c01d8037068e040c0b1400b86d201cc00d86bf1c2e010c738800b00d620540698015006e37340278227006a00fc00e81771112024c102821f1f2e3e441f18f3e81273f2411c8f46807f01cc00e8fc71e8a3f347ea8401096e061201ac01d1f3500be1408064801701cc00d86bf06d2188c70b816f00160224330865d0ef23a0c3a8874f00d2056411a80ab055d002e06280730036082410a81dd03de0532004c009007e002c01a802f017900d65b0809a805f00d401f800b0caa0bdc1fd80431a9e00bc020c1f12826028c32140358016195401f82f71a9e0024021920906d62d8420692ed012607c4a09809d0c85002e004803f05ee353c01a80410192002c738858516f200ec05a80c501c710e40ae85e31d06196c072875d0cea0bb2020c04307f639c439786610cba4824804922509d6102402040c985ee128c01f80431a9e002c1b58b6125da00bc049400b807e010c01a80090016482201ac2f71a9e0024021803500de48240829224807f0bdc00480c91a9e034c167803f002a52146c7834b068e003c0ea8255008603ac01d80e281d7482491492272456489438581fc8193002406980c901ca16148cf40e5859e1d74194832d03bd032632b80bd9ce2467a01fcd8f01a61a84015877104ee136c25180bc80130f6c00482f7007e0306350802b0ee2128c04d80d31b1e09dc26d82cf017b1b4c3ac879d0e51026e17b86a109461dc401586150406082c021825704ba523c1378c7516ae0b1c3ac85710f3a1e840d9861309cd00fe00482f70412080c10583db008600fc06080d3002a363c167809b001e02f410a81990222046409480e5115a06ac027810f24ca00747a18fc107c63ec205ec2cf0f424b8c96f86530d2a1d643ae86210afa4f2422e409b85ee00fc00a8dcc807f002417b803f042a4e9201fc0091a9e0bdc10580430412080c007803f0127484490690bf2416009c909403f87aa0684200900f1fca097c12c400f82ce07740f780bd0989002617b83db001e00fc04984010016034c00a80c100124d44027809b25c6109c0c540099b1e0b3c0608401001202ac0c7815e817b1a9414782a28017010c6a7801b01de02d400586a529960754789827d0ef20126068875e8017353c00d804301de02d4024821b017a0024002800b03aa3c4c739827d0ef2033a05ecd4f0036086c31180bd0002000c73980890192033e02180d10eba198432d80f102ba1e7c0a1848705b605f41b240bd9a9e006c10d804301de075478981d104fa0d1c3bc814101a21d7433b81df050202f4467804e8093010c6a7801b01de00bca428d4f0036010c0008003019e03443ae80490cc100be0d08097160200ba05ac2bf059a0b3c26280b5039d024e02180931a9e482a049c043001e00fc1ed849100363ec407580d3002a0d1c16781d1290a03c4049865d02060d2ca11801d032a013a049c04306960fec32892df241e024c0b5804e81e30d2c330865b01a237d43d0875c81d7010c248801b01de484485f825f097603140788001000a4bb49098027241a07c49d280cf039e033427f80d102ba03ac33040f18086006c077921103aa3c4ca428ea904fa48345ab8779028a0344a2d921281df00ac3978bc104ad003e021800f200e01ac037842301de006c00880a927da3c4ca4281ed16ae0364035803304fa05ec14c40ef80864f149cd86151561003e02180ef07f603c40358423020a047c007801b00524f149cd850309dd003e035800f2196091c918411f8c2a00ac00d84b1042e0b1c2a681ae820b0fec248801b002202a49f68f13290a07b45ab810501b31a843b8821701b21d643d08df4820b0094019806b1602) (q (ReplayFast.packedGroup 6 0x43c032815510ea10f479782ea807b048405a82c08053085413080ae8047008c18d80d4804701c40148d4f004600646e68055001a508406980470bf200f2014cd4f004601c400c8dcd00aa0034021942100520b6401e808b03de07b405e8092805300a4038801906da0142021cd4f004600646e68055001a50840398043009a060c1a88ef508321074024804b01d2015c0eb805900de3a641a7859703ca4d4c33640599aae143c71a822b0d09015e17780570b9100a601480590dbe01ec05580bf0132013a055cd4f00461b7c02a807b003201cc1b68043009a060c77a83fb0096078412a8127015607cc061cf8f003a07da055c0231a9e01cc91c923d04ca08fa02ac1bb00a9020e2a68573016a020c01880aa81830a040aa40ab8156101c03180730af21414039810f02aa20241408069030e04f487e40ab880e018c16c807f004201ec3d380bb03560e540698019003e02ac27b8fb51f7231647dd40ab821e05dc079887524aa212c7cc80ab1ab233b47b6819d1ed502ae7bb86c71ebd022e0e88ef503a608540ec80b9011602aa05fc0190c520db400c80ff03de07b46a782d90126134c05e409380460e2c0498f0303560e0205ec4cd098e06943d3836503560a1a05dc1bd00e1008603893a5050207c410a8021039d02e610c821d05b502d62b982d4816742742008fe2808f01cc1b6941f09a60e2c24283d7008e12740a387c2816312e40864007800e1b62057c289051a0b6a02bc50f00ed00361b380190019000e00180568157000c15540a5800602ba051c0030b35027e00181c0813b000c05c409b800617a204ac0030609024e00184f28123000c1a0408f80064d7a042c0031bd501fe00188ba80fb000c4db407780060452037c003022501a6001811880c3000c944400d8006003202fc1ef0175017625b81fe80b7000c1da405580320252026c0fb00b5012600a8310808b2de412540438206016a01fc04d02e500ce0018037263d009e00e804e804b52245c4402184aa0192009d1112359001e0e381dd1c7a076a001c003009e0084009882880070094063801b017e000ca10820b08420152001c0c7004a004c010801b000637340038ae903a208540ec821d05d200cc8bf949f234646a401391a68067004c0214007818e0094009801b00063734003804505d200cc30994b5007e001c1108f0102120d0a01fc0c5018e006c0018dcd004a004c17480330c160dc430185890c2602fc0f78c75035a07b4010869d009207ac0a08e470af2083477c81711a55004e01280c70036000c6e680bf02363c1414181ef007e017411a80130bf2092463a8523083a1972009c0c70036000c02e8f0503da004c027805f0446077c1408003018a023c063801b1b9a02fc00e8f951f163d847cd86c91f31017e00180c5011e031c00d8f0503de02fc08d828307860e942508dcd051a02ac08b84f10a320d9420e838d0962125444f801d1f2a3e6c4288f9880bb031c03e801a807f000c063801b1b9a46e400180c5011e031c8df80c7007e006c0128f0503c2046c1d281e71b7500fe063801b00063734062808f004a3c140f78077017e046c14180131e0a07bc08d85f9098a085c13985231c4200fa024c0212349011610e80da807f137436c4033817e031c001804500661834242815a806702fc063800307ae0112010c025018e0dc40198025018e00fc02481cd078e031c00d80bf0ab642b40d391d305d2060c8e780211cae411ca3091d4809310cc02e871d00910176063840b00ba007c7cb942f0111017601f855f00660084228801f1f1635647cd8f4b09ea5044780403f818a43fc06280c700661c8c0128003003e14e47ba40338066009401f84328067031c2059459004a031402e80330bad0176012805d0006031c00d8dcd018a392c019801f28323ddc0138f7a80bb00940638003018a007c02e8f71048a3e9202ec01f1f46009401fc0c706e1009602e80c5018e00fc162802523b6475c06181b523b20f8400e80ca804b017406280c7007e006c0018dcd017e00948fe91e7011e030c314824300ce07bc258813307f601dc00e86b1016617e4262405d818e00fc00f80c28093031c205403f807e01740128043818e029201fc0c7232613840218b6f231e00fc00180c7003617e4737826f05b609cc025404396de463c020c3e109c100fe00180c5011e031c00d81bd1b9a02fc01f90c104524874013921a807f043c05f80c503c606d45a590872246009c19d40358bc606fa014c07b005100ce0018244801f00b40ff400b80420cda004c035006600241c7800b00860bdc0078b5b062e4cdc976803f06aa052c0b68021021600dc40a801f1fb204ec7b4403f81ae03dc06b84f516b600840858037102a4e941408e39053900ce004838f006a1244005804305ee00cc0078b5b266e017c01f80dd096e04e40ff9259075a0b5c2008fa2807f09a406e4009801200d4005804305ee00cc0f88b5b062e4bb499b803f16f2003c22680e6807f07c402091d7274a18a407382b1002a00fc73c839b00fd0106024804123ca04ac8fc4049a00204ac8024041880207c413491ed240e4e940ed80e70562084401f8643084e15da01ac00b00860bdc01a800903e2128c6a7831700661a848f391db01ce400c1f0823923e500d61c782f70016010c5ad84a3062e4bb401986a1001e) (ReplayFast.packedGroup 6 0x404a00bc0110016001c00b8f8b231a3fb400c808d230100661f08026802f005400793a526da0c9400b83fb003207c402f864318ea52340e7401983e2006200bc00f002a4e949b68325050207c40038017003308f4014401783e2504c02f83a518ea0dd40e7887704aa39aa00ac0070026002c5c1812d03720022009c0030025003e001800f0027005400d400f8006002c003801b0022003c8528ff70972001c00580010342066c1fd84010a9a0fdc8d7400f8006006c00880070002002c087800f020e08dc7278008801f001c08788751ec23f8c1db8f0d1e5e0fec850801f07ea002422680268017000c003836f017645248c1800b237a3e4c0078015214600b400982432371004e01093a4801f000c05d9149002e000c0038f9300160dbc1db800f00063e4c05d9149003a01ac81e400b80063e4c94080030176452400591b903e2011a006c28d25ce4db405c8c7504c1002e0018f932502000c0068f9307c2002a006c0031f26001c1db836f235a00347fa8f2f10ea006481e801f001203b4009401980064b3a006c0031f2602ec8a482170bf24a02003c003001a02ec8a491930032001c00bcdcd2371001e001800d000e46fc00b80250011005e001800d0176452400b9192800f000c312800d017645248c98023237a00940038008804b000c006840a8047000c09c88c3001a3e4c05d9149232601b4005400d804600240068b6e8047003401180412321008e00680bb22860da401190371cde06d408790fb03c600dc2a68815032e01f404d80948047089c006c025004600340448008804700940388019001a002403a8023003e00ea011c02f004601c2017c07106ce006403a800d0012007c01c400d8006006c01f8625001a001e782811b03260a0c0f783c100860244a5c84c504e637a471080071a6200d428c806e801b003400c802f1f3201148d98049048a441a024c037014d011603f80a6805f005c0179345084e3c140f0811b074a00641c780b703ce04e40408f9b1daa230c31a870d008a01240cd804b236a01fc953404b8b7e062c2a7847302a1012600c84b10926381c10782dd236901160bf88a3084e064496084b12156381c04383fb031646d2017c4f10092011409c819103be230c08e802e809313c408d83c107863e6428c836500320d9c0c884b11c0e103c8d9801d036a410c07f9106808b13c478281ef03c2046c1e083c3074a00640f381911f3612c425d85191c0e42ac1b285b90d6a4a9c13880b8802f003400c811b07820f0c14980a10086354428e8069006e09d42f18016807f3c140f781e102360e94312803f036e46240f3918b052606340cf8d510a3a1c1435292d8807f3c1408d819305060244174403b9e9601fc7c840399e9603fc7b7402b811e36e481340258056465430e80bb229600641b380ff00fe440c8d78b77004900ae015917d0006006c0f892e703b6138405c82090006006c0f881db25ce02e46e680111fde005484e93a50502073c130825505e60bf4016824f01fa212465590fa8057000c36f801a804b06d4004400b803e0026001801b0006002c8cf91a10012463c00c8367048a030a004c0030016467c8d08025234e12dc0bf88a30e7643f4004880123550096001800b233e468401284b1097200ac84f91ab04ee2f04a2f80610ab207e47f88161080200fa012c0252346090c7c7402580064684005919f03e22d6c99b80a9235602347f8400b807601147c78039231e002c84f84b90486468c0f881db25ce4e9410a81cf04c23854012400b801608ec87e40479cde00a49d24039801a002c01c40458006468201dc003008a48c4005912d0076096c9058009008e09340f884a315d21aaa023c003008a432c0018045001608ec8964045801600e412d80450162463a01cc03900761cc2022c10f04b60dac79890cf024642fa005c0032342002c8bf80f3021e202c4259299013a2d848d5400b8006002c8d391a11f1e12dc134819b07f6153400e8ddf2071002e0228015008e01fc005804e808f00542088137024a381c2588047033615341f8847f0dbe0f5a023c003002a037c1e84045808a463c001801900a50116097918f0006059402a404399862ba4141827a807b060402240318006006c0f88ae8802f000c00d801708c20d94714817901f21ad2011c0190489008614081b0800701c401080231a9e01cc8d5918f22fe000c2bc90fd0086468c0bf8847072609549f68ff11f1e070c00e8243233e013c258803d0061010e03981f11b9a4e940548015050208547f8909f04a6073c42482550fea185487891a68007008403980430006129a021c02300e600841b68db91fe2463c13a8dcd233e468c20080671f1d000e00a800106da36e46a781970086011c10a8289051a073c04f85e50ad6000c07e4047832e005400081d9014a087410482d30145010e00a8001039204c405240318042353c03980630af200e404183f725a2105418185051cce150c06080768043008c5b781c500f601c4011836d0112023c010806b006208dc021803900c6353c04b801f07f63e5c79f8f9d1f363d847b782c307ed010e0878875046e025c0ff84b100860b0400f854d1f2e337c7c84043846e010c79780b31fee1b1c7fd4043a3663e4458990a08063071403880890042353c035836d011e185471f8f01044200c411b82810a26))) (q (ReplayFast.packedGroup 3 0x373411b400580f2000e002800104ea000c005800702ee043c079880525320404425804f003a3e647c58f6f16c202747ce4005800a000c003847104720622002c0710002016c1b48db90006002c23881b5015a00aa001c003000a000403f807100d64282002c00b026a001a001c00b000202140198003036a3f9a001c239000d0006001801b0002001499b80148003003c01893a5050207c40098011001a002400f8017001e000400580071e7e3d847ce8f9b1f163e4425c80f50f1e3dbc44f803d11fe0f3c7cb40178016001c00f8f3f1f3a3e6c27a80e0801b003c00a93a503e2004c0058007002e12e47b0801d001a) (q (ReplayFast.packedGroup 1 0x24005800703fe041c2588f61083e09dc5e086b5060213142fc8404801b01c4000800300120034003400580e2000c00480010016001c002805d001b) (ReplayFast.packedGroup 0 0xc004801f001a01c400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38311 : (runProg 6 (evenMask 217) (s38311,get4 s38311 0) p38311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h75 h83 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s38311 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R Z6983 u89 89),(R u65 Z20 65)⟩,⟨Z1133,Z4912,(R Z7716 u89 89),Z1133⟩,⟨Z1931,Z5436,Z1931,Z1931⟩,⟨(R u112 Z2472 112),Z6036,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z328,Z3658,Z7188,Z328⟩,⟨Z1360,Z5034,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5571,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6320,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u75 Z542 75),Z3854,(R (R Z7427 u21 21) u85 85),(R u75 Z542 75)⟩,⟨(R u96 Z1559 96),Z5133,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2217,Z5675,Z2217,Z2217⟩,⟨(R Z3047 u115 115),Z6564,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z720,Z4480,(R (R (R Z7635 u21 21) u85 85) u89 89),Z720⟩,⟨Z1753,Z5303,Z1753,Z1753⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨Z3203,(R (R (R Z6794 u21 21) u68 68) u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3465,Z7050,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u83 Z1193 83),Z4945,Z7748,(R u83 Z1193 83)⟩,⟨(R u118 Z1969 118),Z5459,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2518 113),Z6110,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,Z3701,(R (R Z7230 u21 21) u85 85),Z356⟩,⟨(R u32 Z1425 32),Z5059,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2115,Z5596,Z2115,Z2115⟩,⟨(R u113 Z2924 113),Z6392,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u11 11),Z3874,Z7446,(R Z588 u11 11)⟩,⟨(R u96 Z1601 96),Z5164,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨Z3094,Z6632,Z3094,Z3094⟩⟩,⟨⟨Z766,Z4704,(R (R Z7653 u21 21) u85 85),Z766⟩,⟨(R (R Z1815 u67 67) u115 115),Z5337,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2361 48),Z5851,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,(R (R Z6830 u68 68) u89 89),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z261,Z3542,(R (R Z7114 u21 21) u85 85),Z261⟩,⟨(R u96 Z1241 96),Z4981,Z7804,(R u96 Z1241 96)⟩,⟨Z2006,Z5489,Z2006,Z2006⟩,⟨(R (R Z2675 u114 114) u115 115),Z6164,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,Z7249,(R u65 Z437 65)⟩,⟨Z1476,Z5077,Z1476,Z1476⟩,⟨Z2158,Z5626,Z2158,Z2158⟩,⟨Z2976,(R (R Z6468 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z647,Z4124,(R (R (R Z7501 u21 21) u85 85) u89 89),Z647⟩,⟨(R u32 Z1638 32),Z5197,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2280 112),Z5746,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3125,(R (R Z6720 u68 68) u89 89),Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4777,(R (R Z7672 u21 21) u85 85),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z5370,Z1845,Z1845⟩,⟨(R u48 Z2403 48),Z5943,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6852 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z290,Z3614,Z7136,Z290⟩,⟨Z1324,Z5003,Z1324,Z1324⟩,⟨Z2027,Z5518,Z2027,Z2027⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6210,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z496,Z3821,Z7277,Z496⟩,⟨(R u32 Z1521 32),Z5104,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2181,Z5652,Z2181,Z2181⟩,⟨Z3009,(R Z6512 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z671,Z4248,Z7524,Z671⟩,⟨(R u96 Z1656 96),Z5258,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2317,Z5777,Z2317,Z2317⟩,⟨(R Z3157 u117 117),(R (R (R Z6752 u21 21) u68 68) u85 85),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z989,Z4858,(R Z7695 u89 89),Z989⟩,⟨(R (R Z1893 u5 5) u33 33),Z5398,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2435 112),(R Z5990 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3447,Z7001,(R u65 Z30 65)⟩,⟨(R u118 Z1139 118),Z4916,Z7733,(R u118 Z1139 118)⟩,⟨(R Z1950 u54 54),Z5440,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u112 Z2476 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z336,Z3665,Z7193,Z336⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5040,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u112 Z2071 112),Z5580,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2847,Z6338,Z2847,Z2847⟩⟩,⟨⟨(R u75 Z550 75),Z3859,(R (R Z7432 u21 21) u85 85),(R u75 Z550 75)⟩,⟨(R u32 Z1573 32),Z5140,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2224 75),Z5692,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3052,Z6573,Z3052,Z3052⟩⟩,⟨⟨Z738,Z4536,(R (R (R Z7640 u21 21) u85 85) u89 89),Z738⟩,⟨(R Z1761 u114 114),Z5309,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2343,Z5831,Z2343,Z2343⟩,⟨Z3222,(R Z6802 u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z159,Z3493,Z7073,Z159⟩,⟨(R u32 Z1209 32),Z4954,Z7773,(R u32 Z1209 32)⟩,⟨Z1988,Z5466,Z1988,Z1988⟩,⟨Z2646,(R (R Z6122 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z365,Z3708,(R (R Z7235 u21 21) u85 85),Z365⟩,⟨(R u32 Z1432 32),Z5063,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2131,Z5602,Z2131,Z2131⟩,⟨(R u113 Z2936 113),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z595 75),Z3878,Z7452,(R u75 Z595 75)⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2249 48),Z5724,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,Z6650,Z3103,Z3103⟩⟩,⟨⟨Z774,Z4733,(R (R Z7658 u21 21) u85 85),Z774⟩,⟨Z1820,Z5346,Z1820,Z1820⟩,⟨(R u112 Z2375 112),Z5862,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3259,(R (R Z6835 u68 68) u89 89),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3560,(R Z7118 u89 89),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z4986,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z5494,Z2014,Z2014⟩,⟨(R Z2679 u115 115),(R (R Z6185 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z3764,Z7256,(R u65 Z450 65)⟩,⟨Z1489,Z5083,Z1489,Z1489⟩,⟨Z2165,Z5632,Z2165,Z2165⟩,⟨Z2984,(R (R Z6478 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z652,Z4156,(R (R Z7505 u21 21) u85 85),Z652⟩,⟨(R u96 Z1644 96),Z5211,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2287 112),Z5751,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3131 u57 57),(R Z6731 u68 68),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z921,Z4802,(R (R Z7677 u21 21) u85 85),Z921⟩,⟨Z1852,Z5375,Z1852,Z1852⟩,⟨(R u48 Z2407 48),(R Z5956 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3328,(R Z6860 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z294,Z3618,Z7141,Z294⟩,⟨Z1330,Z5010,Z1330,Z1330⟩,⟨(R u48 Z2032 48),Z5541,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2796,Z6222,Z2796,Z2796⟩⟩,⟨⟨Z501,Z3826,(R Z7400 u89 89),Z501⟩,⟨(R u32 Z1531 32),Z5116,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2185,Z5657,Z2185,Z2185⟩,⟨(R (R Z3023 u51 51) u57 57),Z6533,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4288,Z7533,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2327,Z5782,Z2327,Z2327⟩,⟨(R Z3180 u54 54),(R Z6761 u68 68),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z1014 u19 19),Z4884,(R Z7699 u89 89),(R Z1014 u19 19)⟩,⟨Z1899,Z5410,Z1899,Z1899⟩,⟨(R u48 Z2457 48),(R Z6008 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,Z6943,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3454,Z7007,(R u65 Z67 65)⟩,⟨Z1148,Z4924,Z7738,Z1148⟩,⟨(R u118 Z1956 118),Z5445,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u112 Z2480 112),Z6080,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z346,Z3672,Z7205,Z346⟩,⟨(R u75 Z1405 75),Z5046,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2083,Z5584,Z2083,Z2083⟩,⟨(R Z2866 u54 54),(R (R Z6356 u21 21) u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z3863,(R Z7436 u89 89),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1577 32),Z5145,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2229,Z5701,Z2229,Z2229⟩,⟨Z3075,Z6592,Z3075,Z3075⟩⟩,⟨⟨(R Z747 u11 11),Z4584,(R (R Z7644 u21 21) u85 85),(R Z747 u11 11)⟩,⟨Z1770,Z5318,Z1770,Z1770⟩,⟨Z2347,Z5836,Z2347,Z2347⟩,⟨Z3232,(R (R (R Z6821 u21 21) u68 68) u85 85),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3514,(R (R Z7083 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R u32 Z1218 32),Z4960,Z7779,(R u32 Z1218 32)⟩,⟨Z1993,Z5470,Z1993,Z1993⟩,⟨(R (R Z2650 u50 50) u51 51),Z6136,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3715,(R Z7239 u89 89),Z378⟩,⟨(R u96 Z1446 96),Z5067,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2136,Z5610,Z2136,Z2136⟩,⟨Z2959,(R (R Z6457 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z621,Z3882,Z7457,Z621⟩,⟨Z1624,Z5182,Z1624,Z1624⟩,⟨(R u48 Z2259 48),Z5733,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,Z6668,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4748,(R (R Z7663 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R u112 Z2385 112),Z5867,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,(R Z6839 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z277,Z3572,(R Z7122 u89 89),Z277⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4992,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5501,Z2018,Z2018⟩,⟨(R u118 Z2774 118),Z6193,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z475,Z3771,Z7265,Z475⟩,⟨(R (R Z1513 u85 85) u89 89),Z5091,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2170,Z5638,Z2170,Z2170⟩,⟨(R Z2993 u114 114),(R (R Z6484 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z660,Z4172,(R (R Z7510 u21 21) u85 85),Z660⟩,⟨(R u96 Z1648 96),Z5228,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2307,Z5767,Z2307,Z2307⟩,⟨Z3138,(R Z6739 u68 68),Z3138,Z3138⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4808,(R (R Z7685 u21 21) u85 85),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1866 u68 68),Z5382,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2411 48),(R Z5960 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,(R Z6868 u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z298,Z3633,Z7146,Z298⟩,⟨Z1350,Z5015,Z1350,Z1350⟩,⟨(R u48 Z2041 48),Z5550,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2810 u51 51),Z6230,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z506,Z3830,Z7407,Z506⟩,⟨(R u32 Z1535 32),Z5121,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2189,Z5665,Z2189,Z2189⟩,⟨Z3029,Z6541,Z3029,Z3029⟩⟩,⟨⟨Z695,Z4336,Z7543,Z695⟩,⟨Z1723,Z5266,Z1723,Z1723⟩,⟨Z2331,Z5788,Z2331,Z2331⟩,⟨(R u118 Z3189 118),(R (R Z6782 u68 68) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u83 Z1019 83),Z4900,(R Z7704 u89 89),(R u83 Z1019 83)⟩,⟨(R Z1918 u117 117),Z5417,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u48 Z2462 48),(R Z6020 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3415,(R (R Z6973 u21 21) u85 85),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3460,Z7045,(R u65 Z71 65)⟩,⟨(R u83 Z1180 83),Z4937,Z7744,(R u83 Z1180 83)⟩,⟨(R u118 Z1962 118),Z5453,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u112 Z2484 112),Z6096,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3680,Z7212,(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5055,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5588,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2878 118),Z6364,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z3869,(R Z7441 u89 89),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1581 32),Z5156,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u75 Z2233 75),Z5711,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3081,Z6608,Z3081,Z3081⟩⟩,⟨⟨(R u75 Z762 75),Z4644,(R (R Z7649 u21 21) u85 85),(R u75 Z762 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5326,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2351 48),Z5842,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,(R (R (R Z6826 u21 21) u68 68) u85 85),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3533,(R (R Z7109 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),Z4974,Z7786,(R u96 Z1232 96)⟩,⟨Z1999,Z5476,Z1999,Z1999⟩,⟨Z2671,Z6148,Z2671,Z2671⟩⟩,⟨⟨Z403,Z3735,(R Z7244 u89 89),Z403⟩,⟨(R u96 Z1456 96),Z5071,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2145,Z5616,Z2145,Z2145⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6462 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3886,Z7462,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),Z5186,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2273 112),Z5742,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,Z6702,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4761,(R (R Z7667 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1839,Z5362,Z1839,Z1839⟩,⟨(R u112 Z2389 112),Z5872,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6846 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z284,Z3579,Z7130,Z284⟩,⟨Z1312,Z4996,Z1312,Z1312⟩,⟨Z2022,Z5508,Z2022,Z2022⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6204,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3794,Z7271,(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5096,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2177,Z5645,Z2177,Z2177⟩,⟨(R Z2998 u114 114),(R (R Z6489 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z667,Z4220,(R Z7515 u89 89),Z667⟩,⟨(R u96 Z1652 96),Z5242,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2312,Z5771,Z2312,Z2312⟩,⟨(R Z3153 u117 117),(R Z6744 u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4833,(R Z7689 u89 89),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R Z1870 u68 68),Z5389,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2431 112),(R Z5972 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3353,(R Z6878 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z308,Z3644,Z7155,Z308⟩,⟨(R Z1354 u89 89),Z5021,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2048 48),Z5566,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,(R (R Z6304 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z510,Z3847,(R (R (R Z7423 u21 21) u85 85) u89 89),Z510⟩,⟨(R u96 Z1549 96),Z5127,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2210,Z5671,Z2210,Z2210⟩,⟨Z3037,Z6557,Z3037,Z3037⟩⟩,⟨⟨Z704,Z4432,Z7550,Z704⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5287,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2335,Z5802,Z2335,Z2335⟩,⟨(R u118 Z3193 118),(R Z6789 u68 68),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1095,Z4905,(R Z7709 u89 89),Z1095⟩,⟨(R Z1923 u117 117),Z5432,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u48 Z2466 48),(R Z6028 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,(R (R Z6978 u21 21) u85 85),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R Z6985 u89 89),(R u65 Z21 65)⟩,⟨(R u118 Z1134 118),Z4913,(R Z7717 u89 89),(R u118 Z1134 118)⟩,⟨(R Z1945 u54 54),Z5437,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u112 Z2473 112),Z6044,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z329,Z3660,(R (R Z7190 u21 21) u85 85),Z329⟩,⟨Z1373,Z5035,Z1373,Z1373⟩,⟨(R u112 Z2065 112),Z5575,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2838 u115 115),Z6324,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 Z544 75),Z3855,(R (R Z7428 u21 21) u85 85),(R u75 Z544 75)⟩,⟨(R u96 Z1560 96),Z5137,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2218,Z5679,Z2218,Z2218⟩,⟨(R Z3049 u115 115),Z6568,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z721,Z4512,(R (R (R Z7636 u21 21) u85 85) u89 89),Z721⟩,⟨Z1756,Z5304,Z1756,Z1756⟩,⟨Z2340,Z5824,Z2340,Z2340⟩,⟨(R u118 Z3204 118),(R Z6796 u68 68),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3467,Z7051,(R u3 Z146 3)⟩,⟨(R Z1198 u85 85),Z4946,Z7753,(R Z1198 u85 85)⟩,⟨(R u118 Z1970 118),Z5460,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6112,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z357,Z3703,(R (R Z7231 u21 21) u85 85),Z357⟩,⟨(R u32 Z1426 32),Z5060,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2116,Z5597,Z2116,Z2116⟩,⟨(R u113 Z2927 113),Z6393,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z590 u11 11),Z3875,Z7447,(R Z590 u11 11)⟩,⟨(R u96 Z1602 96),Z5167,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2243 48),Z5716,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3099,Z6641,Z3099,Z3099⟩⟩,⟨⟨(R u75 Z767 75),Z4708,(R (R Z7654 u21 21) u85 85),(R u75 Z767 75)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5342,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2362 48),Z5852,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3253,(R (R Z6831 u68 68) u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z262,Z3553,(R (R Z7115 u21 21) u85 85),Z262⟩,⟨(R u96 Z1242 96),Z4982,Z7822,(R u96 Z1242 96)⟩,⟨Z2007,Z5490,Z2007,Z2007⟩,⟨(R (R Z2676 u114 114) u115 115),Z6168,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z441 65),Z3761,Z7251,(R u65 Z441 65)⟩,⟨Z1479,Z5079,Z1479,Z1479⟩,⟨Z2159,Z5628,Z2159,Z2159⟩,⟨Z2978,(R (R Z6469 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z648,Z4132,(R (R Z7502 u21 21) u85 85),Z648⟩,⟨(R u32 Z1640 32),Z5203,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2281 112),Z5748,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3126 u57 57),(R Z6722 u68 68),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4779,(R (R Z7674 u21 21) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z5371,Z1846,Z1846⟩,⟨(R u48 Z2404 48),Z5951,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3318,(R Z6853 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z291,Z3615,Z7137,Z291⟩,⟨Z1327,Z5005,Z1327,Z1327⟩,⟨Z2028,Z5519,Z2028,Z2028⟩,⟨Z2787,Z6212,Z2787,Z2787⟩⟩,⟨⟨Z497,Z3822,Z7280,Z497⟩,⟨(R u32 Z1522 32),Z5110,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2182,Z5653,Z2182,Z2182⟩,⟨Z3018,(R Z6524 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z676,Z4264,Z7528,Z676⟩,⟨(R u96 Z1657 96),Z5259,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2318,Z5778,Z2318,Z2318⟩,⟨Z3158,(R Z6754 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z1002,Z4863,(R Z7696 u89 89),Z1002⟩,⟨(R (R Z1894 u5 5) u33 33),Z5402,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2436 112),(R Z5992 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R (R Z6905 u21 21) u85 85),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3449,Z7002,(R u65 Z32 65)⟩,⟨(R u118 Z1140 118),Z4918,Z7734,(R u118 Z1140 118)⟩,⟨Z1951,Z5441,Z1951,Z1951⟩,⟨(R u112 Z2477 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z340,Z3666,Z7199,Z340⟩,⟨(R u83 Z1395 83),Z5041,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u112 Z2073 112),Z5581,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2861 u54 54),Z6344,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u75 Z551 75),Z3860,(R (R Z7433 u21 21) u85 85),(R u75 Z551 75)⟩,⟨(R u32 Z1574 32),Z5141,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u75 Z2225 75),Z5693,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3054,Z6580,Z3054,Z3054⟩⟩,⟨⟨Z739,Z4556,(R (R (R Z7641 u21 21) u85 85) u89 89),Z739⟩,⟨(R Z1762 u114 114),Z5312,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2344,Z5832,Z2344,Z2344⟩,⟨Z3223,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z160,Z3495,Z7078,Z160⟩,⟨(R u32 Z1210 32),Z4956,Z7774,(R u32 Z1210 32)⟩,⟨Z1989,Z5467,Z1989,Z1989⟩,⟨Z2647,(R (R Z6123 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z366,Z3710,(R (R Z7236 u21 21) u85 85),Z366⟩,⟨(R u96 Z1440 96),Z5064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2133,Z5603,Z2133,Z2133⟩,⟨(R Z2942 u89 89),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u75 Z601 75),Z3879,Z7453,(R u75 Z601 75)⟩,⟨(R u96 Z1606 96),Z5176,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2253 48),Z5727,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3104,Z6652,Z3104,Z3104⟩⟩,⟨⟨Z777,Z4734,(R (R Z7659 u21 21) u85 85),Z777⟩,⟨Z1821,Z5347,Z1821,Z1821⟩,⟨(R u112 Z2376 112),Z5864,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,(R (R Z6836 u68 68) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3561,(R Z7119 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1255,Z4989,Z1255,Z1255⟩,⟨Z2015,Z5497,Z2015,Z2015⟩,⟨(R u49 Z2692 49),(R (R Z6186 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z459,Z3765,Z7258,Z459⟩,⟨(R Z1490 u21 21),Z5087,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2166,Z5633,Z2166,Z2166⟩,⟨Z2985,(R (R Z6480 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z653,Z4160,(R (R Z7506 u21 21) u85 85),Z653⟩,⟨(R u96 Z1645 96),Z5214,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2292,Z5752,Z2292,Z2292⟩,⟨Z3132,(R (R (R Z6736 u21 21) u68 68) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z923,Z4803,(R (R Z7682 u21 21) u85 85),Z923⟩,⟨Z1856,Z5376,Z1856,Z1856⟩,⟨(R u48 Z2408 48),(R Z5957 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3331,(R Z6862 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z295,Z3619,Z7142,Z295⟩,⟨Z1333,Z5011,Z1333,Z1333⟩,⟨(R u48 Z2035 48),Z5543,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2797,Z6224,Z2797,Z2797⟩⟩,⟨⟨Z502,Z3827,Z7403,Z502⟩,⟨(R u32 Z1532 32),Z5117,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2186,Z5658,Z2186,Z2186⟩,⟨(R (R Z3025 u51 51) u57 57),Z6535,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z4308,Z7535,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5263,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2328,Z5785,Z2328,Z2328⟩,⟨Z3181,(R Z6762 u68 68),Z3181,Z3181⟩⟩,⟨⟨Z1015,Z4887,(R Z7701 u89 89),Z1015⟩,⟨Z1901,Z5411,Z1901,Z1901⟩,⟨(R u48 Z2458 48),(R Z6014 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,Z6945,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3455,(R (R Z7041 u21 21) u85 85),(R u65 Z68 65)⟩,⟨(R (R Z1170 u19 19) u21 21),Z4926,Z7739,(R (R Z1170 u19 19) u21 21)⟩,⟨Z1957,Z5447,Z1957,Z1957⟩,⟨(R u112 Z2481 112),Z6088,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3675,Z7206,(R Z347 u67 67)⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5049,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨Z2084,Z5585,Z2084,Z2084⟩,⟨(R u118 Z2867 118),(R Z6357 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z3864,(R Z7437 u89 89),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1578 32),Z5146,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u75 Z2230 75),Z5704,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3077,Z6600,Z3077,Z3077⟩⟩,⟨⟨Z748,Z4604,(R (R Z7645 u21 21) u85 85),Z748⟩,⟨(R u3 Z1772 3),Z5320,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2348,Z5837,Z2348,Z2348⟩,⟨Z3234,(R (R (R Z6822 u21 21) u68 68) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3515,Z7087,(R u65 Z225 65)⟩,⟨(R u32 Z1219 32),Z4961,Z7780,(R u32 Z1219 32)⟩,⟨Z1996,Z5472,Z1996,Z1996⟩,⟨(R (R Z2651 u50 50) u51 51),Z6140,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3716,(R Z7240 u89 89),Z379⟩,⟨(R u96 Z1450 96),Z5068,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2138,Z5611,Z2138,Z2138⟩,⟨Z2962,(R (R Z6458 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z622,Z3883,Z7458,Z622⟩,⟨(R u32 Z1627 32),Z5183,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2260 48),Z5736,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,Z6672,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R (R Z7664 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1830,Z5354,Z1830,Z1830⟩,⟨(R u112 Z2386 112),Z5868,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6842 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z281,Z3574,(R Z7126 u89 89),Z281⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4993,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2019,Z5502,Z2019,Z2019⟩,⟨(R u118 Z2775 118),Z6194,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z478,Z3773,Z7266,Z478⟩,⟨(R (R Z1514 u85 85) u89 89),Z5092,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2171,Z5641,Z2171,Z2171⟩,⟨(R Z2994 u114 114),(R (R Z6485 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z663,Z4184,(R (R Z7511 u21 21) u85 85),Z663⟩,⟨(R u96 Z1649 96),Z5230,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2308,Z5768,Z2308,Z2308⟩,⟨Z3143,(R Z6740 u68 68),Z3143,Z3143⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4809,(R (R Z7686 u21 21) u85 85),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1867 u68 68),Z5383,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2428 112),(R Z5962 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,(R Z6870 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z299,Z3637,Z7149,Z299⟩,⟨Z1351,Z5016,Z1351,Z1351⟩,⟨(R u48 Z2044 48),Z5554,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2813 u51 51),Z6232,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z507,Z3831,Z7408,Z507⟩,⟨(R u96 Z1546 96),Z5122,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2192,Z5666,Z2192,Z2192⟩,⟨Z3031,Z6543,Z3031,Z3031⟩⟩,⟨⟨Z697,Z4344,Z7544,Z697⟩,⟨(R (R Z1733 u33 33) u50 50),Z5267,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2332,Z5796,Z2332,Z2332⟩,⟨Z3190,(R Z6784 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R u83 Z1022 83),Z4902,(R Z7705 u89 89),(R u83 Z1022 83)⟩,⟨Z1919,Z5418,Z1919,Z1919⟩,⟨(R u48 Z2463 48),(R Z6022 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3417,(R (R Z6974 u21 21) u85 85),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3462,Z7046,(R Z87 u68 68)⟩,⟨(R u83 Z1181 83),Z4939,Z7745,(R u83 Z1181 83)⟩,⟨(R u118 Z1966 118),Z5454,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u112 Z2485 112),Z6098,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3684,(R (R (R Z7227 u21 21) u85 85) u89 89),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5056,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2110,Z5589,Z2110,Z2110⟩,⟨(R u118 Z2879 118),Z6373,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z565,Z3870,(R Z7442 u89 89),Z565⟩,⟨(R u32 Z1582 32),Z5158,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u75 Z2234 75),Z5712,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3086,Z6616,Z3086,Z3086⟩⟩,⟨⟨(R u75 Z763 75),Z4656,(R (R Z7650 u21 21) u85 85),(R u75 Z763 75)⟩,⟨Z1796,Z5330,Z1796,Z1796⟩,⟨(R u48 Z2352 48),Z5845,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3249,(R (R (R Z6827 u21 21) u68 68) u85 85),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3534,(R (R Z7110 u21 21) u85 85),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),Z4977,Z7793,(R u96 Z1235 96)⟩,⟨Z2001,Z5480,Z2001,Z2001⟩,⟨Z2672,Z6156,Z2672,Z2672⟩⟩,⟨⟨(R Z404 u68 68),Z3756,(R Z7245 u89 89),(R Z404 u68 68)⟩,⟨(R u96 Z1457 96),Z5072,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2146,Z5618,Z2146,Z2146⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6464 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4020,Z7466,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),Z5189,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2274 112),Z5743,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3119,Z6704,Z3119,Z3119⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4763,(R (R Z7669 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,Z5363,Z1840,Z1840⟩,⟨(R u112 Z2390 112),(R Z5875 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6847 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z286,Z3591,Z7131,Z286⟩,⟨Z1315,Z4997,Z1315,Z1315⟩,⟨Z2024,Z5514,Z2024,Z2024⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6205,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3799,Z7272,(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5097,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2178,Z5646,Z2178,Z2178⟩,⟨Z2999,(R (R Z6490 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z668,Z4224,(R Z7519 u89 89),Z668⟩,⟨(R u96 Z1653 96),Z5247,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2313,Z5772,Z2313,Z2313⟩,⟨Z3154,(R Z6746 u68 68),Z3154,Z3154⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4840,(R Z7690 u89 89),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1871,Z5393,Z1871,Z1871⟩,⟨(R u112 Z2432 112),(R (R (R Z5981 u21 21) u68 68) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3355,(R Z6879 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z309,Z3647,Z7156,Z309⟩,⟨(R Z1355 u89 89),Z5022,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2050 48),Z5567,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2833,Z6314,Z2833,Z2833⟩⟩,⟨⟨Z511,Z3848,(R (R Z7424 u21 21) u85 85),Z511⟩,⟨(R u96 Z1556 96),Z5128,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2211 u11 11),Z5672,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3041,Z6558,Z3041,Z3041⟩⟩,⟨⟨Z705,Z4436,Z7551,Z705⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5293,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2336,Z5806,Z2336,Z2336⟩,⟨Z3194,(R Z6790 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z1107,Z4906,(R Z7711 u89 89),Z1107⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨(R u48 Z2468 48),Z6030,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3433,(R (R Z6979 u21 21) u85 85),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R Z6989 u89 89),(R u65 Z23 65)⟩,⟨(R u118 Z1137 118),Z4914,(R Z7721 u89 89),(R u118 Z1137 118)⟩,⟨Z1946,Z5438,Z1946,Z1946⟩,⟨(R u112 Z2474 112),Z6046,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z334,Z3661,(R Z7191 u89 89),Z334⟩,⟨(R Z1383 u11 11),Z5036,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2067 112),Z5578,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6328,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u75 Z545 75),Z3856,(R (R Z7430 u21 21) u85 85),(R u75 Z545 75)⟩,⟨(R u96 Z1561 96),Z5138,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2219 75),Z5685,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3050 u115 115),Z6570,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z723,Z4516,(R (R (R Z7637 u21 21) u85 85) u89 89),Z723⟩,⟨(R Z1759 u114 114),Z5305,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2341,Z5826,Z2341,Z2341⟩,⟨Z3207,(R Z6797 u68 68),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3488,Z7052,(R u3 Z149 3)⟩,⟨(R u32 Z1203 32),Z4951,Z7769,(R u32 Z1203 32)⟩,⟨Z1972,Z5462,Z1972,Z1972⟩,⟨Z2628,Z6116,Z2628,Z2628⟩⟩,⟨⟨Z359,Z3704,(R (R Z7232 u21 21) u85 85),Z359⟩,⟨(R u32 Z1430 32),Z5061,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2121,Z5598,Z2121,Z2121⟩,⟨(R u113 Z2930 113),Z6396,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z591,Z3876,Z7450,Z591⟩,⟨(R u96 Z1603 96),Z5171,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2247 48),Z5719,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3100,Z6648,Z3100,Z3100⟩⟩,⟨⟨(R u75 Z768 75),Z4720,(R (R Z7656 u21 21) u85 85),(R u75 Z768 75)⟩,⟨Z1818,Z5343,Z1818,Z1818⟩,⟨(R u48 Z2363 48),Z5855,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3254,(R (R Z6832 u68 68) u89 89),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z263,Z3555,(R (R Z7116 u21 21) u85 85),Z263⟩,⟨(R u96 Z1244 96),Z4984,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2009,Z5492,Z2009,Z2009⟩,⟨(R (R Z2677 u114 114) u115 115),Z6175,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3762,Z7253,(R u75 (R u65 Z443 65) 75)⟩,⟨Z1482,Z5081,Z1482,Z1482⟩,⟨Z2162,Z5630,Z2162,Z2162⟩,⟨Z2979,(R (R Z6472 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z650,Z4148,(R (R Z7503 u21 21) u85 85),Z650⟩,⟨(R u32 Z1642 32),Z5208,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2285 112),Z5749,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3127 u57 57),(R Z6725 u68 68),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4798,(R (R Z7675 u21 21) u85 85),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z5372,Z1847,Z1847⟩,⟨(R u48 Z2405 48),(R Z5954 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,(R Z6854 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z292,Z3616,Z7138,Z292⟩,⟨Z1328,Z5006,Z1328,Z1328⟩,⟨Z2029,Z5520,Z2029,Z2029⟩,⟨Z2789,Z6220,Z2789,Z2789⟩⟩,⟨⟨Z498,Z3823,Z7282,Z498⟩,⟨(R u32 Z1523 32),Z5114,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2183,Z5654,Z2183,Z2183⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6525 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z677,Z4276,Z7531,Z677⟩,⟨(R u96 Z1658 96),Z5260,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2319,Z5780,Z2319,Z2319⟩,⟨Z3164,(R Z6755 u68 68),Z3164,Z3164⟩⟩,⟨⟨Z1005,Z4867,(R Z7697 u89 89),Z1005⟩,⟨(R (R Z1896 u5 5) u33 33),Z5403,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2437 112),(R Z5996 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,Z6908,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3451,Z7003,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u118 Z1141 118),Z4919,Z7735,(R u118 Z1141 118)⟩,⟨(R u118 Z1953 118),Z5442,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u112 Z2478 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z341,Z3668,Z7201,Z341⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5042,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u112 Z2074 112),Z5582,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2864 u54 54),Z6348,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u75 Z554 75),Z3861,(R Z7434 u89 89),(R u75 Z554 75)⟩,⟨(R u32 Z1575 32),Z5143,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2226,Z5697,Z2226,Z2226⟩,⟨Z3066,Z6588,Z3066,Z3066⟩⟩,⟨⟨Z740,Z4560,(R (R (R Z7642 u21 21) u85 85) u89 89),Z740⟩,⟨(R Z1763 u114 114),Z5314,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨Z3225,(R (R (R Z6819 u21 21) u68 68) u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z161,Z3496,Z7079,Z161⟩,⟨(R u32 Z1212 32),Z4957,Z7775,(R u32 Z1212 32)⟩,⟨Z1990,Z5468,Z1990,Z1990⟩,⟨Z2648,(R (R Z6124 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z375,Z3712,(R (R Z7237 u21 21) u85 85),Z375⟩,⟨(R u96 Z1444 96),Z5065,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2134,Z5606,Z2134,Z2134⟩,⟨Z2946,(R (R Z6453 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u68 68),Z3880,Z7454,(R Z617 u68 68)⟩,⟨(R u96 Z1607 96),Z5177,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2254 48),Z5731,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z6660,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4744,(R (R Z7660 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z5351,Z1822,Z1822⟩,⟨(R u112 Z2377 112),Z5865,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3261,(R (R Z6837 u68 68) u89 89),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3564,(R Z7120 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4990,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2016,Z5498,Z2016,Z2016⟩,⟨(R u49 Z2693 49),(R (R Z6188 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z471,Z3767,Z7261,Z471⟩,⟨Z1502,Z5089,Z1502,Z1502⟩,⟨Z2167,Z5636,Z2167,Z2167⟩,⟨Z2988,(R (R Z6481 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z658,Z4164,(R (R Z7508 u21 21) u85 85),Z658⟩,⟨(R u96 Z1646 96),Z5217,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨Z3134,(R (R Z6737 u68 68) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z926,Z4806,(R (R Z7683 u21 21) u85 85),Z926⟩,⟨Z1858,Z5377,Z1858,Z1858⟩,⟨(R u48 Z2409 48),(R Z5958 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3333,(R Z6863 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z296,Z3620,Z7143,Z296⟩,⟨Z1347,Z5012,Z1347,Z1347⟩,⟨(R u48 Z2038 48),Z5547,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,Z6226,Z2807,Z2807⟩⟩,⟨⟨Z503,Z3828,Z7404,Z503⟩,⟨(R u32 Z1533 32),Z5118,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2187,Z5661,Z2187,Z2187⟩,⟨Z3026,Z6536,Z3026,Z3026⟩⟩,⟨⟨Z692,Z4320,Z7539,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5264,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,Z5786,Z2329,Z2329⟩,⟨(R Z3182 u54 54),(R Z6763 u68 68),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u83 Z1016 83),Z4888,(R Z7702 u89 89),(R u83 Z1016 83)⟩,⟨Z1906,Z5414,Z1906,Z1906⟩,⟨(R u48 Z2459 48),(R Z6016 u68 68),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3399,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3456,Z7043,(R u65 Z69 65)⟩,⟨(R Z1173 u19 19),Z4930,Z7741,(R Z1173 u19 19)⟩,⟨(R u118 Z1958 118),Z5448,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u112 Z2482 112),Z6090,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3677,Z7207,(R Z348 u67 67)⟩,⟨Z1413,Z5050,Z1413,Z1413⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5586,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2869 118),(R Z6359 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z3866,(R Z7438 u89 89),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1579 32),Z5147,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u75 Z2231 75),Z5706,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3078,Z6604,Z3078,Z3078⟩⟩,⟨⟨(R Z749 u11 11),Z4616,(R (R Z7646 u21 21) u85 85),(R Z749 u11 11)⟩,⟨(R u3 Z1774 3),Z5321,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2349 48),Z5838,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,(R (R (R Z6823 u21 21) u68 68) u85 85),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3528,(R (R (R Z7107 u21 21) u85 85) u89 89),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z4964,Z7781,(R u32 Z1221 32)⟩,⟨Z1997,Z5474,Z1997,Z1997⟩,⟨(R (R Z2652 u50 50) u51 51),Z6142,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3719,(R Z7241 u89 89),Z382⟩,⟨(R u96 Z1451 96),Z5069,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2141,Z5612,Z2141,Z2141⟩,⟨Z2965,(R (R Z6460 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z628,Z3884,Z7459,Z628⟩,⟨(R u32 Z1628 32),Z5184,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2261 48),Z5737,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3113,Z6700,Z3113,Z3113⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4755,(R (R Z7665 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1831,Z5356,Z1831,Z1831⟩,⟨(R u112 Z2387 112),Z5870,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6844 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z282,Z3575,Z7128,Z282⟩,⟨Z1307,Z4994,Z1307,Z1307⟩,⟨Z2020,Z5503,Z2020,Z2020⟩,⟨(R u118 Z2776 118),Z6198,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3774,Z7269,(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),Z5093,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2172,Z5642,Z2172,Z2172⟩,⟨(R Z2996 u114 114),(R (R Z6487 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z665,Z4212,(R Z7512 u89 89),Z665⟩,⟨(R u96 Z1650 96),Z5236,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2310,Z5769,Z2310,Z2310⟩,⟨Z3147,(R Z6741 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4810,(R (R Z7687 u21 21) u85 85),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1868 u68 68),Z5384,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2429 112),(R Z5963 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,(R Z6871 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z300,Z3639,Z7152,Z300⟩,⟨Z1352,Z5019,Z1352,Z1352⟩,⟨(R u48 Z2045 48),Z5562,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2821,(R (R Z6301 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z508,Z3832,Z7409,Z508⟩,⟨(R u96 Z1547 96),Z5125,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2203,Z5667,Z2203,Z2203⟩,⟨Z3032,Z6544,Z3032,Z3032⟩⟩,⟨⟨Z702,Z4348,Z7545,Z702⟩,⟨(R (R Z1734 u2 2) u33 33),Z5272,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2333,Z5797,Z2333,Z2333⟩,⟨Z3191,(R Z6786 u68 68),Z3191,Z3191⟩⟩,⟨⟨(R u83 Z1024 83),Z4903,(R Z7706 u89 89),(R u83 Z1024 83)⟩,⟨(R Z1920 u117 117),Z5423,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u48 Z2464 48),(R Z6024 u68 68),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3418,(R (R Z6975 u21 21) u85 85),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3463,Z7047,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u83 Z1191 83),Z4940,Z7746,(R u83 Z1191 83)⟩,⟨(R u118 Z1967 118),Z5455,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u112 Z2487 112),Z6102,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z3697,(R (R Z7228 u21 21) u85 85),Z353⟩,⟨(R u32 Z1420 32),Z5057,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2112,Z5590,Z2112,Z2112⟩,⟨Z2891,Z6380,Z2891,Z2891⟩⟩,⟨⟨(R Z586 u11 11),Z3871,(R Z7443 u89 89),(R Z586 u11 11)⟩,⟨(R u96 Z1599 96),Z5159,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u75 Z2235 75),Z5713,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3088,Z6628,Z3088,Z3088⟩⟩,⟨⟨Z764,Z4668,(R (R Z7651 u21 21) u85 85),Z764⟩,⟨(R Z1812 u115 115),Z5331,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2359 48),Z5846,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3250,(R (R (R Z6828 u21 21) u68 68) u85 85),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3536,(R (R Z7111 u21 21) u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1236 96),Z4979,Z7795,(R u96 Z1236 96)⟩,⟨Z2002,Z5483,Z2002,Z2002⟩,⟨Z2673,Z6158,Z2673,Z2673⟩⟩,⟨⟨(R Z405 u68 68),Z3758,(R Z7246 u89 89),(R Z405 u68 68)⟩,⟨(R u96 Z1458 96),Z5073,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2156,Z5619,Z2156,Z2156⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6465 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4028,Z7483,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z5191,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2275 112),Z5744,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3120,Z6710,Z3120,Z3120⟩⟩,⟨⟨Z883,Z4767,(R (R Z7670 u21 21) u85 85),Z883⟩,⟨Z1843,Z5368,Z1843,Z1843⟩,⟨Z2401,Z5879,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6849 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3596,Z7133,Z288⟩,⟨Z1316,Z5000,Z1316,Z1316⟩,⟨Z2025,Z5515,Z2025,Z2025⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6207,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z486,Z3800,Z7274,Z486⟩,⟨Z1519,Z5100,Z1519,Z1519⟩,⟨Z2179,Z5649,Z2179,Z2179⟩,⟨Z3005,(R (R Z6492 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z669,Z4228,Z7522,Z669⟩,⟨(R u96 Z1654 96),Z5249,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2314,Z5773,Z2314,Z2314⟩,⟨(R Z3155 u117 117),(R Z6747 u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4848,(R Z7691 u89 89),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1873,Z5394,Z1873,Z1873⟩,⟨(R u112 Z2433 112),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3357,(R Z6881 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z310,Z3649,Z7159,Z310⟩,⟨(R Z1356 u89 89),Z5028,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2058 112),Z5569,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6315,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u75 Z539 75),Z3849,(R (R Z7425 u21 21) u85 85),(R u75 Z539 75)⟩,⟨(R u96 Z1557 96),Z5129,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2212 u11 11),Z5673,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3044,Z6560,Z3044,Z3044⟩⟩,⟨⟨Z707,Z4444,(R (R (R Z7633 u21 21) u85 85) u89 89),Z707⟩,⟨Z1749,Z5297,Z1749,Z1749⟩,⟨Z2337,Z5810,Z2337,Z2337⟩,⟨(R u118 Z3201 118),(R Z6791 u68 68),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4908,(R Z7712 u89 89),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1925,Z5434,Z1925,Z1925⟩,⟨(R u48 Z2469 48),Z6032,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3434,(R (R Z6980 u21 21) u85 85),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3446,Z6992,(R u65 Z28 65)⟩,⟨Z1138,Z4915,(R Z7727 u89 89),Z1138⟩,⟨(R Z1948 u54 54),Z5439,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u112 Z2475 112),Z6048,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z335,Z3663,Z7192,Z335⟩,⟨(R (R Z1385 u11 11) u19 19),Z5037,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u112 Z2070 112),Z5579,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,Z6336,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z548 75),Z3858,(R (R Z7431 u21 21) u85 85),(R u75 Z548 75)⟩,⟨Z1572,Z5139,Z1572,Z1572⟩,⟨Z2223,Z5687,Z2223,Z2223⟩,⟨(R Z3051 u115 115),Z6572,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z724,Z4520,(R (R (R Z7639 u21 21) u85 85) u89 89),Z724⟩,⟨Z1760,Z5306,Z1760,Z1760⟩,⟨Z2342,Z5827,Z2342,Z2342⟩,⟨Z3211,(R Z6800 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3489,(R (R Z7070 u21 21) u85 85),Z158⟩,⟨(R u32 Z1206 32),Z4953,Z7770,(R u32 Z1206 32)⟩,⟨Z1977,Z5463,Z1977,Z1977⟩,⟨Z2645,(R (R Z6121 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨Z360,Z3706,(R (R Z7234 u21 21) u85 85),Z360⟩,⟨(R u32 Z1431 32),Z5062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2130,Z5601,Z2130,Z2130⟩,⟨(R u113 Z2933 113),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z594 75),Z3877,Z7451,(R u75 Z594 75)⟩,⟨(R u96 Z1604 96),Z5172,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2248 48),Z5720,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,Z6649,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z769 75),Z4732,(R (R Z7657 u21 21) u85 85),(R u75 Z769 75)⟩,⟨Z1819,Z5345,Z1819,Z1819⟩,⟨(R u48 Z2364 48),Z5859,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3258,(R (R Z6833 u68 68) u89 89),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z267,Z3559,(R (R Z7117 u21 21) u85 85),Z267⟩,⟨(R u96 Z1245 96),Z4985,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2010,Z5493,Z2010,Z2010⟩,⟨(R (R Z2678 u114 114) u115 115),Z6178,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3763,Z7255,(R u75 (R u65 Z447 65) 75)⟩,⟨Z1485,Z5082,Z1485,Z1485⟩,⟨Z2164,Z5631,Z2164,Z2164⟩,⟨Z2982,(R (R Z6477 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z651,Z4152,(R (R Z7504 u21 21) u85 85),Z651⟩,⟨(R u96 Z1643 96),Z5209,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2286 112),Z5750,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3130 u57 57),(R Z6728 u68 68),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z920,Z4800,(R (R Z7676 u21 21) u85 85),Z920⟩,⟨Z1850,Z5374,Z1850,Z1850⟩,⟨(R u48 Z2406 48),(R Z5955 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R Z6857 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z293,Z3617,Z7139,Z293⟩,⟨Z1329,Z5007,Z1329,Z1329⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨Z2795,Z6221,Z2795,Z2795⟩⟩,⟨⟨Z500,Z3824,(R (R Z7399 u21 21) u85 85),Z500⟩,⟨(R u32 Z1530 32),Z5115,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2184,Z5656,Z2184,Z2184⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6528 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z678,Z4280,Z7532,Z678⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2326,Z5781,Z2326,Z2326⟩,⟨(R Z3179 u54 54),(R Z6760 u68 68),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z1010 u19 19),Z4869,(R Z7698 u89 89),(R Z1010 u19 19)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5407,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u48 Z2456 48),(R Z6000 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R (R Z6934 u21 21) u85 85),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3452,Z7006,(R u65 Z66 65)⟩,⟨(R Z1142 u85 85),Z4920,Z7737,(R Z1142 u85 85)⟩,⟨Z1955,Z5444,Z1955,Z1955⟩,⟨(R u112 Z2479 112),Z6063,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z342,Z3670,(R (R Z7203 u21 21) u85 85),Z342⟩,⟨(R u83 Z1404 83),Z5045,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u112 Z2076 112),Z5583,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R (R Z6353 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u75 Z557 75),Z3862,(R Z7435 u89 89),(R u75 Z557 75)⟩,⟨(R u32 Z1576 32),Z5144,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u75 Z2228 75),Z5700,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3067,Z6590,Z3067,Z3067⟩⟩,⟨⟨(R Z746 u11 11),Z4564,(R (R Z7643 u21 21) u85 85),(R Z746 u11 11)⟩,⟨Z1765,Z5315,Z1765,Z1765⟩,⟨Z2346,Z5834,Z2346,Z2346⟩,⟨Z3228,(R (R (R Z6820 u21 21) u68 68) u85 85),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3512,Z7081,(R Z167 u2 2)⟩,⟨(R u32 Z1215 32),Z4959,Z7776,(R u32 Z1215 32)⟩,⟨Z1992,Z5469,Z1992,Z1992⟩,⟨(R (R Z2649 u50 50) u51 51),Z6132,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3713,(R Z7238 u89 89),Z377⟩,⟨(R u96 Z1445 96),Z5066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2135,Z5607,Z2135,Z2135⟩,⟨Z2958,(R (R Z6456 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z618,Z3881,Z7455,Z618⟩,⟨(R u96 Z1608 96),Z5181,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2255 48),Z5732,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3107,Z6664,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4745,(R (R Z7661 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1824,Z5352,Z1824,Z1824⟩,⟨(R u112 Z2378 112),Z5866,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,(R (R Z6838 u68 68) u89 89),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z276,Z3566,(R Z7121 u89 89),Z276⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4991,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2017,Z5499,Z2017,Z2017⟩,⟨(R u49 Z2698 49),(R Z6192 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z472,Z3769,Z7262,Z472⟩,⟨Z1508,Z5090,Z1508,Z1508⟩,⟨Z2169,Z5637,Z2169,Z2169⟩,⟨Z2991,(R (R Z6482 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z659,Z4168,(R (R Z7509 u21 21) u85 85),Z659⟩,⟨(R u96 Z1647 96),Z5224,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2300,Z5765,Z2300,Z2300⟩,⟨Z3137,(R Z6738 u68 68),Z3137,Z3137⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4807,(R (R Z7684 u21 21) u85 85),(R (R Z931 u81 81) u114 114)⟩,⟨Z1865,Z5381,Z1865,Z1865⟩,⟨(R u48 Z2410 48),(R Z5959 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,(R Z6865 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z297,Z3632,Z7145,Z297⟩,⟨Z1348,Z5014,Z1348,Z1348⟩,⟨(R u48 Z2039 48),Z5548,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2809 u51 51),Z6228,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z504,Z3829,Z7405,Z504⟩,⟨(R u32 Z1534 32),Z5120,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2188,Z5663,Z2188,Z2188⟩,⟨Z3028,Z6540,Z3028,Z3028⟩⟩,⟨⟨Z694,Z4332,Z7540,Z694⟩,⟨Z1712,Z5265,Z1712,Z1712⟩,⟨Z2330,Z5787,Z2330,Z2330⟩,⟨(R Z3184 u54 54),(R (R (R Z6781 u21 21) u68 68) u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u83 Z1017 83),Z4897,(R Z7703 u89 89),(R u83 Z1017 83)⟩,⟨Z1912,Z5416,Z1912,Z1912⟩,⟨(R u48 Z2461 48),(R Z6018 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3412,(R (R Z6972 u21 21) u85 85),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3458,Z7044,(R u65 Z70 65)⟩,⟨(R (R Z1174 u19 19) u21 21),Z4932,Z7742,(R (R Z1174 u19 19) u21 21)⟩,⟨(R u118 Z1960 118),Z5449,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u112 Z2483 112),Z6092,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3679,Z7208,(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5053,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5587,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2870 118),Z6362,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3868,(R Z7440 u89 89),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1580 32),Z5152,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2232,Z5707,Z2232,Z2232⟩,⟨Z3080,Z6606,Z3080,Z3080⟩⟩,⟨⟨(R u75 Z761 75),Z4632,(R (R Z7648 u21 21) u85 85),(R u75 Z761 75)⟩,⟨(R u3 Z1783 3),Z5323,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2350 48),Z5841,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,(R (R (R Z6825 u21 21) u68 68) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3531,(R (R Z7108 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),Z4973,Z7783,(R u96 Z1229 96)⟩,⟨Z1998,Z5475,Z1998,Z1998⟩,⟨(R Z2653 u51 51),Z6144,(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨(R Z401 u68 68),Z3733,(R Z7242 u89 89),(R Z401 u68 68)⟩,⟨(R u96 Z1452 96),Z5070,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2144,Z5615,Z2144,Z2144⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6461 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z3885,Z7460,Z634⟩,⟨(R u32 Z1629 32),Z5185,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2269 112),Z5738,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3114,Z6701,Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4757,(R (R Z7666 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,Z5357,Z1834,Z1834⟩,⟨(R u112 Z2388 112),Z5871,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6845 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z283,Z3578,Z7129,Z283⟩,⟨Z1309,Z4995,Z1309,Z1309⟩,⟨Z2021,Z5505,Z2021,Z2021⟩,⟨(R u118 Z2780 118),Z6202,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3793,Z7270,(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1516 u85 85),Z5095,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2176,Z5644,Z2176,Z2176⟩,⟨(R Z2997 u114 114),(R (R Z6488 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z666,Z4216,(R Z7514 u89 89),Z666⟩,⟨(R u96 Z1651 96),Z5240,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2311,Z5770,Z2311,Z2311⟩,⟨(R Z3152 u117 117),(R Z6742 u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u83 Z967 83),Z4831,(R Z7688 u89 89),(R u83 Z967 83)⟩,⟨(R Z1869 u68 68),Z5385,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2430 112),(R Z5964 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3352,(R Z6872 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3641,Z7154,(R u3 Z305 3)⟩,⟨Z1353,Z5020,Z1353,Z1353⟩,⟨(R u48 Z2047 48),Z5563,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,(R (R Z6302 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z509,Z3842,Z7410,Z509⟩,⟨(R u96 Z1548 96),Z5126,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2206,Z5670,Z2206,Z2206⟩,⟨Z3035,Z6548,Z3035,Z3035⟩⟩,⟨⟨Z703,Z4364,Z7549,Z703⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5280,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2334,Z5801,Z2334,Z2334⟩,⟨(R u118 Z3192 118),(R Z6787 u68 68),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z1041 u68 68),Z4904,(R Z7708 u89 89),(R Z1041 u68 68)⟩,⟨(R Z1922 u117 117),Z5431,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u48 Z2465 48),(R Z6026 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,(R (R Z6976 u21 21) u85 85),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3464,Z7049,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u83 Z1192 83),Z4943,Z7747,(R u83 Z1192 83)⟩,⟨Z1968,Z5458,Z1968,Z1968⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6104,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z354,Z3699,(R (R Z7229 u21 21) u85 85),Z354⟩,⟨(R u32 Z1424 32),Z5058,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2113,Z5591,Z2113,Z2113⟩,⟨(R u113 Z2921 113),Z6390,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u11 11),Z3873,Z7445,(R Z587 u11 11)⟩,⟨(R u96 Z1600 96),Z5160,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2236,Z5714,Z2236,Z2236⟩,⟨Z3092,Z6629,Z3092,Z3092⟩⟩,⟨⟨Z765,Z4688,(R (R Z7652 u21 21) u85 85),Z765⟩,⟨(R (R Z1814 u67 67) u115 115),Z5336,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2360 48),Z5849,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3251,(R (R Z6829 u68 68) u89 89),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z247,Z3540,(R (R Z7112 u21 21) u85 85),Z247⟩,⟨(R u96 Z1238 96),Z4980,Z7796,(R u96 Z1238 96)⟩,⟨Z2004,Z5488,Z2004,Z2004⟩,⟨Z2674,Z6160,Z2674,Z2674⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3759,Z7248,(R u75 (R u65 Z434 65) 75)⟩,⟨Z1466,Z5075,Z1466,Z1466⟩,⟨Z2157,Z5624,Z2157,Z2157⟩,⟨Z2973,(R (R Z6466 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z646,Z4044,Z7488,Z646⟩,⟨(R u32 Z1637 32),Z5192,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2279 112),Z5745,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,(R (R (R Z6719 u21 21) u68 68) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z894,Z4773,(R (R Z7671 u21 21) u85 85),Z894⟩,⟨Z1844,Z5369,Z1844,Z1844⟩,⟨(R u48 Z2402 48),Z5882,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6850 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3613,Z7135,Z289⟩,⟨Z1317,Z5001,Z1317,Z1317⟩,⟨Z2026,Z5516,Z2026,Z2026⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6208,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z491,Z3820,Z7275,Z491⟩,⟨(R u32 Z1520 32),Z5101,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2180,Z5651,Z2180,Z2180⟩,⟨Z3006,(R Z6496 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z670,Z4236,Z7523,Z670⟩,⟨(R u96 Z1655 96),Z5253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2315,Z5774,Z2315,Z2315⟩,⟨(R Z3156 u117 117),(R Z6749 u68 68),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4854,(R Z7693 u89 89),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1879,Z5397,Z1879,Z1879⟩,⟨(R u112 Z2434 112),(R (R (R Z5984 u21 21) u68 68) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3372,(R (R Z6889 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3654,Z7172,(R u3 Z318 3)⟩,⟨Z1359,Z5030,Z1359,Z1359⟩,⟨(R u112 Z2061 112),Z5570,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6319,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u75 Z541 75),Z3852,(R (R Z7426 u21 21) u85 85),(R u75 Z541 75)⟩,⟨(R u96 Z1558 96),Z5131,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2214 u11 11),Z5674,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3046 u115 115),Z6561,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z716,Z4476,(R (R (R Z7634 u21 21) u85 85) u89 89),Z716⟩,⟨Z1751,Z5298,Z1751,Z1751⟩,⟨Z2338,Z5816,Z2338,Z2338⟩,⟨(R u118 Z3202 118),(R Z6792 u68 68),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z1121 u54 54),Z4910,(R Z7715 u89 89),(R Z1121 u54 54)⟩,⟨Z1929,Z5435,Z1929,Z1929⟩,⟨(R u48 Z2471 48),Z6034,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R (R Z6981 u21 21) u85 85),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38311 ok38311)
