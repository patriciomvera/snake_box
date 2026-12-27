import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32675 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 8043708259921224646714) (lf 11879702673) (lf 11879702673)) (node (lf 133605092925651) (lf 1125981278890524680) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513849524) (lf 1125990074983792676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1220629) (lf 9371765728147973521432) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 88520618311688) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 1044950569250865160) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 9076843010646034153510) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 981886983952629915) (lf 8043564129339985739806) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 1044923634571608090) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 9002749779680795328532) (lf 6376087583) (lf 6376087583)) (node (lf 3293461) (lf 9224480053213180903534) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 9150404811357684154414) (lf 1384489) (lf 1384489)) (node (lf 119860459299010) (lf 909835985037639750) (lf 119860459299010) (lf 119860459299010)) (node (lf 16913400012) (lf 7305658335394219212826) (lf 16913400012) (lf 16913400012)) (lf 3293511))) (node (node (node (lf 2751602697) (lf 3359103) (lf 2751602697) (lf 2751602697)) (node (lf 29140480991253) (lf 9372062984415078187066) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 891802890870751240) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 9002920925262728740900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117108257235077) (lf 8043492070646436053020) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124061) (lf 137449758998536) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 6125012663782550487052) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 1071965570347876402) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572181645) (lf 9371783745845017919518) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1157536165915082788) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 1044916484390141972) (lf 761945) (lf 761945)) (lf 3408159)) (node (node (lf 8560118009301034123428) (lf 9298276001523035996206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432133) (lf 1157559258209747018) (lf 14027432133) (lf 14027432133)) (node (lf 13503521126143666798638) (lf 1125984577425653786) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3227987))) (node (node (node (lf 86321394720901) (lf 1080983770423492698) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424645268) (lf 9150566958536455831630) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1107976775717404680) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 1044926379994791974) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282224787) (lf 9371756723147742019612) (lf 12282224787) (lf 12282224787)) (node (lf 16980091053) (lf 891801246838079508) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 8781397853597086302220) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 9224263857341322543172) (lf 2105599) (lf 2105599))) (node (node (lf 270367) (lf 7379517376979811090472) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 1157536166049300518) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 7748542319452104507412) (lf 2105561) (lf 2105561)) (lf 3457325)) (node (node (lf 11611185293) (lf 9372080995515052818484) (lf 11611185293) (lf 11611185293)) (node (lf 13893198023) (lf 1157559260625666158) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 9076707896060143026202) (lf 16175194345) (lf 16175194345)) (lf 3162467))) (node (node (node (lf 13825851536) (lf 8043618164838932889616) (lf 13825851536) (lf 13825851536)) (node (lf 3825639449) (lf 9298276025712291807322) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1098986069003108360) (lf 122609976631495) (lf 122609976631495)) (node (lf 67627146502203) (lf 8781541983078813581350) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1269787) (lf 8043699236229295472668) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 738678859909857306) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 8781596011980690964492) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 8781695123058330501190) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 9371927866530652176424) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906183) (lf 141301337702450) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 9076897043945958047764) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 16040452263) (lf 8855419040162426601526) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 1071933684510195720) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 747687701452734500) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3457393)))) (node (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 8043735281518988918842) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056162730178) (lf 882790193923571720) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511223) (lf 8781532974780047196196) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584834534455804051482) (lf 141298384551944) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384969) (lf 1126015363751493640) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619388) (lf 9224443984833743274022) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944730714125) (lf 6863008537417445982238) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 1098966830100152346) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 7305658332095684329492) (lf 8523603999) (lf 8523603999)) (lf 3424537)) (node (node (lf 57727112224777) (lf 9150539919346505515054) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688581) (lf 1157552660871446598) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913105068) (lf 8781397861293667696666) (lf 16913105068) (lf 16913105068)) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 878288799225069596) (lf 22541666230281) (lf 22541666230281)) (node (lf 93091568025198314593337364) (lf 9371927884122838220872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 1071946878649925640) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371822294) (lf 9002956954059747770404) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 117110136348821) (lf 9371657643955939688476) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 738678858970333196) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 7231862344203410636812) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889919) (lf 1071967769371164722) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8117414157133615890572) (lf 8043735266125826129950) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 1157555957124677668) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 7305793440084505690132) (lf 1056849) (lf 1056849)) (lf 3195173)) (node (node (lf 12483674284) (lf 7822257255745224917044) (lf 12483674284) (lf 12483674284)) (node (lf 8117504253868195217548) (lf 1157552661676752978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191861423) (lf 8560172040397571784730) (lf 132507191861423) (lf 132507191861423)) (lf 3391829))) (node (node (node (lf 112710479093893) (lf 1144052856904466556) (lf 112710479093893) (lf 112710479093893)) (node (lf 65425170161715) (lf 9298122900026426048596) (lf 65425170161715) (lf 65425170161715)) (node (lf 8117540287063797563540) (lf 111055640870920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445854497302006923448) (lf 1125991174495420454) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100066162573458) (lf 7379535384781250838556) (lf 100066162573458) (lf 100066162573458)) (node (lf 8523341883) (lf 1157536164841340948) (lf 8523341883) (lf 8523341883)) (node (lf 8191345281055680184474) (lf 891789696731332620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 9224281871739832057924) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 9371765736944066543656) (lf 1319071) (lf 1319071)) (node (lf 117661167575234) (lf 1071947981584711718) (lf 117661167575234) (lf 117661167575234)) (node (lf 9445732885817342951584) (lf 9076707892761608142868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162419)) (node (node (lf 1417357) (lf 9150485880549023481910) (lf 1417357) (lf 1417357)) (node (lf 131406606491847) (lf 1126034058066739316) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577896691) (lf 9002956948562189631514) (lf 16577896691) (lf 16577896691)) (lf 3309923))) (node (node (node (lf 44531361882121) (lf 5829873772398985314328) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 9372063014101892137072) (lf 8120639513) (lf 8120639513)) (node (lf 16577650899) (lf 945864778902454280) (lf 16577650899) (lf 16577650899)) (node (lf 13946306040904549089338) (lf 7748542329347709157414) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 747682209196195866) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 7305604288900155785236) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8560235117180634153034) (lf 3244301) (lf 3244301))) (node (node (lf 98967322140804) (lf 9372062974519473537064) (lf 98967322140804) (lf 98967322140804)) (node (lf 972891882211819716) (lf 141303753916466) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355549880520) (lf 738675004639838234) (lf 136355549880520) (lf 136355549880520)) (lf 3408193)) (node (node (lf 131404458746023) (lf 9150666024534118629430) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 693635708220506120) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 7748380198661611896868) (lf 139104933028083) (lf 139104933028083)) (lf 3178869)))) (node (node (node (node (lf 13221666949) (lf 3342715) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 8855419042361449857082) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1044919782924828680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537923153974) (lf 7748524313849688014884) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1243039680132513813) (lf 6420178592157042720796) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393243) (lf 141301337702408) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 1108016358136594440) (lf 14564368537) (lf 14564368537)) (node (lf 16980599029) (lf 891820483057057842) (lf 16980599029) (lf 16980599029))) (node (node (lf 51129237069837) (lf 7527109338470707314718) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 1125988427864424474) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 8781397857995132813332) (lf 14967070879) (lf 14967070879)) (lf 3244315)) (node (node (lf 89464347826477860678565896) (lf 9298122879135705120814) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249052440094493409292) (lf 1107994370789785670) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129856929839) (lf 882790193923768346) (lf 62129856929839) (lf 62129856929839)) (lf 3293515))) (node (node (node (lf 9740205152083657228297) (lf 981891931754414110) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 103915996881045) (lf 9372081006510169096264) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 91262820859912) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144050111280234678) (lf 9003083054849314373668) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7822230218758660702340) (lf 8043555121041219354652) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107381) (lf 1157559254048997388) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 8781388846397831544844) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 1098993765584617522) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613844549658) (lf 9298140884738121613342) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 954875284611965122) (lf 1157560355171254308) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827025) (lf 9076680871163843870740) (lf 1827025) (lf 1827025)) (lf 3162407)) (node (node (lf 1523886) (lf 9150485879449511854132) (lf 1523886) (lf 1523886)) (node (lf 12322920488879407095878) (lf 1108000967859552338) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 131957436039342) (lf 7453376403172240179226) (lf 131957436039342) (lf 131957436039342)) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 6862891436130552741904) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639143) (lf 9150566962934502342742) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834291348) (lf 134148203626504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827377979483) (lf 8560172046994641551398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959279762) (lf 8043618171436002656284) (lf 117659959279762) (lf 117659959279762)) (node (lf 8523341871) (lf 1157552657516003348) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956382669815962) (lf 7453376395475658784780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 7748542346939895201862) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 9150422822457658785832) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1157560355305472038) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9002956945263654748180) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 1433647) (lf 9150512902146787754038) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 666609712007053320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880275) (lf 9076843004048964386842) (lf 16577880275) (lf 16577880275)) (lf 3309929))) (node (node (node (lf 11879456909) (lf 8043483061248158040088) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 88520082333708) (lf 16711622839) (lf 16711622839)) (node (lf 16577650887) (lf 1107994367903711240) (lf 16577650887) (lf 16577650887)) (node (lf 139105067032763) (lf 9076707902657212792870) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270064576834289691) (lf 9372026939125384740892) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056825) (lf 882794047985975322) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 9076491719979493965844) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 9003056054142271029322) (lf 3375377) (lf 3375377))) (node (node (lf 3154452519) (lf 9372026947921477763116) (lf 3154452519) (lf 3154452519)) (node (lf 58829979623499) (lf 1157552660737228868) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621220008) (lf 7748371185964799000602) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3522881)) (node (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 882786895388639240) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 9076545771971115532324) (lf 134706483601589) (lf 134706483601589)) (lf 3211639)))) (node (node (node (node (lf 581641) (lf 3441021) (lf 581641) (lf 581641)) (node (lf 168229171806259) (lf 9150666026733141884986) (lf 168229171806259) (lf 168229171806259)) (node (lf 51132995624981) (lf 1125984577425457160) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775538391) (lf 9076689887159191650340) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 86321931657349) (lf 7526983236581629083676) (lf 86321931657349) (lf 86321931657349)) (node (lf 16845856923) (lf 134151224066056) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1107993268392067122) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86322065875085) (lf 8043618172535514284062) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 882795695575695396) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 882786895388885012) (lf 17114587295) (lf 17114587295)) (lf 3391773)) (node (node (lf 128104984289447) (lf 9298140893534214635566) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980293) (lf 1044946175029739594) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324303) (lf 1044919782925025306) (lf 69826438324303) (lf 69826438324303)) (lf 3490125))) (node (node (node (lf 42334217707533) (lf 954875284275494988) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 9150548944137946316878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 945847186716147720) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950812216) (lf 882796790993535014) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282175635) (lf 6862999529118679597084) (lf 12282175635) (lf 12282175635)) (node (lf 12685058221) (lf 747686058761961492) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 7305658327697637818380) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 1099009158747635762) (lf 1056895) (lf 1056895))) (node (node (lf 12819095707) (lf 9297942731852075089960) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 141298384650278) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 8781541973183208931348) (lf 1810641) (lf 1810641)) (lf 3424553)) (node (node (lf 11879686309) (lf 9150539922645040398388) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967751) (lf 1157555961688080488) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 9076689881661633511450) (lf 62129856913457) (lf 62129856913457)) (lf 3473761))) (node (node (node (lf 13892968593) (lf 8043492064049366286352) (lf 13892968593) (lf 13892968593)) (node (lf 1107989974287311014) (lf 9372026971011221946454) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 909834881834975240) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 9224254833649393369126) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107194376) (lf 9371783744745506291740) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 1107974028952256532) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 9076689873965052117004) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 8781596043866528170054) (lf 3482023) (lf 3482023))) (node (node (lf 160532187643941) (lf 8043708250025619996712) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 141300532297778) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 9003056024455457079316) (lf 66527500509225) (lf 66527500509225)) (lf 3408183)) (node (node (lf 16040468655) (lf 9371900852629469298742) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 76969169485832) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 9224443978236673507354) (lf 68727597867093) (lf 68727597867093)) (lf 3285391))) (node (node (node (lf 14161191059) (lf 8043492068447412797464) (lf 14161191059) (lf 14161191059)) (node (lf 12416524441) (lf 76968028635144) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 1071967769371164680) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 9002956955159259398182) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 120409073885339) (lf 8043537107742221467678) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 909815645750247450) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 7305649324896429572116) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 9224480033421971603530) (lf 3490065) (lf 3490065))) (node (node (lf 100067236446375) (lf 7600878309163263246382) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246157188972619) (lf 1157560357318737988) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980517069) (lf 9076536759274302636058) (lf 16980517069) (lf 16980517069)) (lf 3227973)) (node (node (lf 7583703081) (lf 9298059835337991585850) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 1044916484389896200) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 909817289648783396) (lf 139104664330421) (lf 139104664330421)) (lf 3342711))))) (node (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 16174686383) (lf 9298086856935755857978) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 738675003700232200) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982617780) (lf 7305793448880598712356) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 29139004497941) (lf 8043618169236979400728) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 141297176444936) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 1071972167417741320) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 9224416963235979001894) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 981886983818403986) (lf 6862999530218191224862) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548465) (lf 1157552657918656538) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 9076536755975767752724) (lf 6376054863) (lf 6376054863)) (lf 3326229)) (node (node (lf 22542605918217) (lf 9297978763947629002798) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593516738) (lf 1157536168196784198) (lf 119860593516738) (lf 119860593516738)) (node (lf 16913399980) (lf 7453232287984164061210) (lf 16913399980) (lf 16913399980)) (lf 3375433))) (node (node (node (lf 2751668233) (lf 3383707) (lf 2751668233) (lf 2751668233)) (node (lf 64324987412517) (lf 9372080998813587701818) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 909817289648668680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 9076707901557701165092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136316053) (lf 8855148809891132719132) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107771) (lf 141304022384648) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 693631311784656908) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186097745982) (lf 1098987168514752562) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6936696433977169445004) (lf 8043681222930297585694) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178125984563269) (lf 1157540563961659428) (lf 178125984563269) (lf 178125984563269)) (node (lf 761937) (lf 1071938082557018132) (lf 761937) (lf 761937)) (lf 3490079)) (node (node (lf 1044936280432255142) (lf 9372062977818008420398) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14832738501) (lf 1157560357721391178) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538449985582) (lf 7305793443383040573466) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3277139))) (node (node (node (lf 95117487743109) (lf 1117012567442522202) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 9298140911126400680014) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 1125991174495322120) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641238745) (lf 1071947978161668134) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429708435) (lf 6863008536317934354460) (lf 14429708435) (lf 14429708435)) (node (lf 4228341815) (lf 891794098737430548) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 9002758782482003574796) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 7748542345840383574084) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 8043600163634562908200) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 945847192018108454) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 8560199058696801173524) (lf 1777825) (lf 1777825)) (lf 3506477)) (node (node (lf 1417381) (lf 8043618185729653817398) (lf 1417381) (lf 1417381)) (node (lf 131406606491851) (lf 1157560360137310318) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175194289) (lf 9224281848650087874586) (lf 16175194289) (lf 16175194289)) (lf 3195235))) (node (node (node (lf 113261375897744) (lf 8043681215233716191248) (lf 113261375897744) (lf 113261375897744)) (node (lf 8120639541) (lf 9372063002007264231514) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 1107993268392067080) (lf 14967038163) (lf 14967038163)) (node (lf 13946306041455445885018) (lf 9002902911963730853926) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 32437673631771) (lf 8043708243428550230044) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 1157515274522755098) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 6051225691885624573972) (lf 8389369933) (lf 8389369933)) (node (lf 3408135) (lf 9076843028238220197958) (lf 3408135) (lf 3408135))) (node (node (lf 99517413499013) (lf 9298239969427482083368) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 141302814277682) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 9224470996535902896148) (lf 136905372803241) (lf 136905372803241)) (lf 3522875)) (node (node (lf 1564847) (lf 9150566945342316298294) (lf 1564847) (lf 1564847)) (node (lf 14027448521) (lf 1098955282677071880) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 7231871364596804927524) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3482023)))) (node (node (node (node (lf 11074117765) (lf 3244411) (lf 11074117765) (lf 11074117765)) (node (lf 11879653521) (lf 8043744288718243676218) (lf 11879653521) (lf 11879653521)) (node (lf 8043744303020015894674) (lf 891797393312530440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440148023) (lf 9076680879959936892964) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243022086335823893) (lf 9372080980121890029592) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11585104751533025091610) (lf 10804936712) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885015) (lf 1071984262045827080) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 9076897053841562697766) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 8043600158137004769310) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 1157559254988521498) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 7453232284685629177876) (lf 14967070935) (lf 14967070935)) (lf 3473689)) (node (node (lf 57727649128457) (lf 9298113871936450363438) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 1157555959406379078) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 9002758790178584969242) (lf 1957999) (lf 1957999)) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 878304192388087836) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716973625493) (lf 9298239987019668127816) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 1098968476816801800) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371822262) (lf 9076743930354720194596) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6641530511650192507012) (lf 6862945485923151052828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 88520081686540) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 7305649320498383061004) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578824415) (lf 1098989367538040882) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1098968479837356068) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194915959185433296928) (lf 7453367392674450538516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260709)) (node (node (lf 12483674284) (lf 8043618184630142189620) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 1157555960211685458) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 9002893898167406329882) (lf 140203773255855) (lf 140203773255855)) (lf 3424597))) (node (node (node (lf 112711552835717) (lf 9371630615761105649680) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258023) (lf 9371909876321398472788) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 115454224252936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854496202495295672) (lf 7305793449980110340134) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117658348617874) (lf 7527109337371195686940) (lf 117658348617874) (lf 117658348617874)) (node (lf 4228309023) (lf 945844442366623764) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1044912086343630860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 8781596042767016542276) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 7379535391378320605224) (lf 1319069) (lf 1319069)) (node (lf 117661570228418) (lf 1157555957258895398) (lf 117661570228418) (lf 117661570228418)) (node (lf 2900074) (lf 9224281845351552991252) (lf 2900074) (lf 2900074)) (lf 3195187)) (node (node (lf 11879686309) (lf 9371846809433940754486) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 1157562559563251828) (lf 14966972615) (lf 14966972615)) (node (lf 16846332147) (lf 9076743924857162055706) (lf 16846332147) (lf 16846332147)) (lf 3342691))) (node (node (node (lf 10035389090458612408332) (lf 6641530511643681980440) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639157) (lf 9372081028500401651824) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1044943972181000200) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140467) (lf 8560199068592405823526) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1270046982769180699) (lf 9150566931048665137180) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 499769) (lf 1157516374034399258) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 7453178241490100633620) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 9002956974950468698186) (lf 3260685) (lf 3260685))) (node (node (lf 98967590576260) (lf 9372080988917983051816) (lf 98967590576260) (lf 98967590576260)) (node (lf 1044953874766045382) (lf 141304022384690) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136355549880488) (lf 7231862351899992031258) (lf 136355549880488) (lf 136355549880488)) (lf 3440961)) (node (node (lf 16040452263) (lf 9298239977124063477814) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 738671705165299720) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320629) (lf 8560036937906308562980) (lf 136905641320629) (lf 136905641320629)) (lf 3277173)))) (node (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 1378133375436881971) (lf 9150566947541339553850) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1744981) (lf 1071941381091704840) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 8560181053094384680996) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86321931657363) (lf 6641539521041959993372) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819325083) (lf 141302814277640) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 1126030756914511880) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 945863679390810162) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 7600896314765679738910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105505) (lf 1157562553523453978) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 9002758786880050085908) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 97318121824421) (lf 9371909855430677545006) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082885) (lf 1157560357452955718) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 891797393312727066) (lf 69826572574799) (lf 69826572574799)) (lf 3342667))) (node (node (node (lf 1155085) (lf 981891933365026870) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 8043735291414593568844) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 882796790993436680) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 9076870031144286797860) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 9297933718055750565916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107373) (lf 1125988426924900364) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 9076536751577721241612) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099197104318) (lf 1108000964973576242) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1288081174635479071) (lf 9371927861033094037534) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 918844288368394372) (lf 1125990077601628196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105567) (lf 7453376399873705295892) (lf 2105567) (lf 2105567)) (lf 3211559)) (node (node (lf 1417261) (lf 8855364995867386429492) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 1157560358258262098) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788145326) (lf 7748524308352129875994) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3375457))) (node (node (node (lf 918828891648401540) (lf 8043483056850111528976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16577405111) (lf 9298140915524447191126) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 135247849472008) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 8781532975879558823974) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1253401) (lf 8855274910680699322396) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 1157555956050935828) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 7748524300655548481548) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 8560199086184591867974) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447624741) (lf 9297996775047603634216) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259986953) (lf 1157562554328760358) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 9076743921558627172372) (lf 66528037642313) (lf 66528037642313)) (lf 3326259)) (node (node (lf 11142328850567662002214) (lf 9371873831031705026614) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465229) (lf 693631310173929480) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 9224416956638909235226) (lf 16846315731) (lf 16846315731)) (lf 3342697))) (node (node (node (lf 936845490254913676) (lf 9371648634557661675544) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416622761) (lf 141303619682337) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 1126008766681628680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857179) (lf 9224281855247157641254) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 120407194837147) (lf 9372062967922403770396) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056817) (lf 1157532866709061658) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 9224065672569438814228) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 9076843030437243453514) (lf 3408145) (lf 3408145))) (node (node (lf 3691323431) (lf 9150395804158429397038) (lf 3691323431) (lf 3691323431)) (node (lf 1486237360290627659) (lf 1157555959272161348) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8255299691) (lf 8560027925209495666714) (lf 8255299691) (lf 8255299691)) (lf 3547567)) (node (node (lf 3288703017) (lf 9372080996614564446262) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 891794094777597960) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 9224119724561060380708) (lf 139104933028053) (lf 139104933028053)) (lf 3252619)))) (node (node (node (node (lf 581671) (lf 3473789) (lf 581671) (lf 581671)) (node (lf 1482805) (lf 9298239979323086733370) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 747687700647411720) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538359) (lf 9224263839749136498724) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99516339658901) (lf 7600770212876601507868) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004373065261210) (lf 141303619682312) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 51133398278171) (lf 666609714020384780) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089087) (lf 909835981346619442) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230805) (lf 8855274911780210950174) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 1157532867380150308) (lf 1663171) (lf 1663171)) (node (lf 778333) (lf 891794094777843732) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 128105521160359) (lf 9371927869829187059758) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 1157552661139882058) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 1071941381091901466) (lf 69826438324271) (lf 69826438324271)) (lf 3359055))) (node (node (node (lf 1207006483456327693) (lf 981897981551394894) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1098981675520925844) (lf 9298122896727891165262) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307415701) (lf 1044926379994693640) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445145505848) (lf 891803990382493734) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429659283) (lf 7822230220953321111580) (lf 14429659283) (lf 14429659283)) (node (lf 12685058205) (lf 1157516373631746068) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 7453232280287582666764) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056893) (lf 1126030756914511922) (lf 1056893) (lf 1056893))) (node (node (lf 14966579355) (lf 9371729708147047514152) (lf 14966579355) (lf 14966579355)) (node (lf 5302198343) (lf 1157532867514368038) (lf 5302198343) (lf 5302198343)) (node (lf 2105565) (lf 9002902902068126203924) (lf 2105565) (lf 2105565)) (lf 3457321)) (node (node (lf 11879686285) (lf 9298113875234985246772) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 1157559260223012968) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132323012656) (lf 9224263834251578359834) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3490145))) (node (node (node (lf 13892968607) (lf 6641584550441164013584) (lf 13892968607) (lf 13892968607)) (node (lf 3825655861) (lf 9372062999808240975958) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 945863679390810120) (lf 14564384979) (lf 14564384979)) (node (lf 69827243630683) (lf 7453376409769309945894) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 12416393365) (lf 8043681221830785957916) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 1157560354097512468) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 9224263826554996965388) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 9002956972751445442630) (lf 3514795) (lf 3514795))) (node (node (lf 160532187676709) (lf 9371909852132142661672) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 111061479538738) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 9003083046053221351444) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3522871)) (node (node (lf 131403519221927) (lf 8855401025763917086774) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 891789696731021320) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 9076897047244492931098) (lf 68727597867061) (lf 68727597867061)) (lf 3342703))) (node (node (node (lf 1269907) (lf 6641584554839210524696) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 88520081375240) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 1098989367538040840) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 9076743931454231822374) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120409073901723) (lf 6862963501421172195358) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 1157536165243994138) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 7453223277486374420500) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 9076870056433054236754) (lf 3522833) (lf 3522833))) (node (node (lf 11678318759) (lf 7822239238048180518958) (lf 11678318759) (lf 11678318759)) (node (lf 120410416455883) (lf 1157562556342026308) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517037) (lf 9224110711864247484442) (lf 16980517037) (lf 16980517037)) (lf 3260741)) (node (node (lf 7583703057) (lf 9371846811632964010042) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 1071938082556772360) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863572) (lf 945846087204618276) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3375481))))) (node (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 11879686313) (lf 9371873833230728282170) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 747682203089190920) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 7453367401470543560740) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 9371846792941266337816) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450011) (lf 88521021014024) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 1098993765584617480) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 9003083055948826001446) (lf 2072701) (lf 2072701))) (node (node (lf 981886983952621714) (lf 7822230222052832739358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548449) (lf 1071945232335880218) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 747678905359712276) (lf 8523604055) (lf 8523604055)) (lf 3375385)) (node (node (lf 57727112241189) (lf 9371765740242601426990) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 945864784204152902) (lf 1679437) (lf 1679437)) (node (lf 16107798700) (lf 7748380193164053757978) (lf 16107798700) (lf 16107798700)) (lf 3424585))) (node (node (node (lf 4899151881) (lf 3539327) (lf 4899151881) (lf 4899151881)) (node (lf 64324987412501) (lf 9371873840927309676616) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 945846087204503560) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 9224281854147646013476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516339626117) (lf 9150296715071022415900) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 725160913262510092) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 9076491715581447454732) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889967) (lf 1126008766681628722) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8117414157133615939732) (lf 7822338308443889827870) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 178126521434181) (lf 1157552658589745188) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 1098959680723894292) (lf 729169) (lf 729169)) (lf 3522847)) (node (node (lf 1044936280432255140) (lf 7822239241346715402292) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 121509793800333) (lf 1126010968322555978) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735759) (lf 7453367395972985421850) (lf 140203907735759) (lf 140203907735759)) (lf 3293523))) (node (node (node (lf 112711552868493) (lf 1144034165206794330) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508531) (lf 9371927887421373104206) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 107756703334408) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238713) (lf 1098969576328544294) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905043) (lf 8043600157037493141532) (lf 14429905043) (lf 14429905043)) (node (lf 4228341807) (lf 1157533965818052628) (lf 4228341807) (lf 4228341807)) (node (lf 138003407790235) (lf 9076545758776975998988) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 8560199085085080240196) (lf 2105593) (lf 2105593))) (node (node (lf 270361) (lf 8855256902879259574312) (lf 270361) (lf 270361)) (node (lf 963883583378350274) (lf 1157540564095877158) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105553) (lf 8781559987581718446100) (lf 2105553) (lf 2105553)) (lf 3522861)) (node (node (lf 12684992653) (lf 9297996782744185028662) (lf 12684992653) (lf 12684992653)) (node (lf 14966972619) (lf 1157562559160598638) (lf 14966972619) (lf 14966972619)) (node (lf 16175145137) (lf 8560235090792355086362) (lf 16175145137) (lf 16175145137)) (lf 3228003))) (node (node (node (lf 13825851550) (lf 9372026932528314974224) (lf 13825851550) (lf 13825851550)) (node (lf 3825541145) (lf 9372081016405773746266) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 1126007667169984520) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946306041455445884986) (lf 9076689888258703278118) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50029859676187) (lf 7896161312436369653788) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 747682203089248282) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 6125012668180596998164) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 9224444002425929318470) (lf 3293449) (lf 3293449))) (node (node (lf 98967590600869) (lf 9372026945722454507560) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107668906181) (lf 141303216980018) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 9224480003735157653524) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 16040583343) (lf 9298140897932261146678) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 1107962482066030600) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 7305658340891777351716) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506545)))) (node (node (node (node (lf 13221601413) (lf 3277179) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 9298122885732774887482) (lf 16174686377) (lf 16174686377)) (node (lf 8929188018558074372242) (lf 909811792090447880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 9224254832549881741348) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039678521868309) (lf 6198817663272125448220) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107355) (lf 141300398063624) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 1126027458379579400) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227422780) (lf 9224471006431507546150) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237069845) (lf 8855256897381701435422) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105529) (lf 1107974029354909722) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 7748380189865518874644) (lf 14967070927) (lf 14967070927)) (lf 3490073)) (node (node (lf 89462576903014139050622984) (lf 9371900848231422787630) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100344237589254090412032012) (lf 1098987171535028294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574827) (lf 9076545766473557393434) (lf 69826572574827) (lf 69826572574827)) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 981891931620196380) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702591025317) (lf 9372026963314640552008) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 1107975676205760520) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 9224317882944665042980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7822122132367603810436) (lf 8043537106642709839900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107757) (lf 1157552656979132428) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 7453223273088327909388) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 1126010965704917042) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52231030431771) (lf 8855419026968287068190) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111478853765) (lf 1157559255659610148) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 7748515297854340235284) (lf 1827037) (lf 1827037)) (lf 3309861)) (node (node (lf 1425580) (lf 9150422829054728552500) (lf 1425580) (lf 1425580)) (node (lf 61028197556295) (lf 1098993768604794962) (lf 61028197556295) (lf 61028197556295)) (node (lf 139654084813006) (lf 9076680874462378754074) (lf 139654084813006) (lf 139654084813006)) (lf 3539285))) (node (node (node (lf 112711552966797) (lf 5829873768000938803216) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437260579666835947558) (lf 9372026969911710318676) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 9002984002601856041108) (lf 127550328553480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 7453367402570055188518) (lf 2056315) (lf 2056315))) (node (node (lf 117659959230610) (lf 7600896313666168111132) (lf 117659959230610) (lf 117659959230610)) (node (lf 8523341879) (lf 1157540562887917588) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 1071933684510507020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 9224317900536851087428) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 8043618178033072422952) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 1098969579348983846) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 8560235087493820203028) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 12684992677) (lf 9371864823832450269238) (lf 12684992677) (lf 12684992677)) (node (lf 16040714439) (lf 1126035157578367094) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 9224317877447106904090) (lf 16443662547) (lf 16443662547)) (lf 3178857))) (node (node (node (lf 10035389090458612408328) (lf 6862891440528599253016) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416639145) (lf 9372081032898448162936) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 1071965570347876360) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140411) (lf 8781559997477323096102) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1270064574955225115) (lf 9298140883638609985564) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 499761) (lf 88521021210650) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 7748326146669990330388) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 9076743951245441122378) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045380) (lf 1157536168062566468) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131957033337000) (lf 7305649328194964455450) (lf 131957033337000) (lf 131957033337000)) (lf 3473729)) (node (node (lf 16040583343) (lf 9372026953419035902006) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 747678904554258440) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 8781397866791225835556) (lf 139104664576213) (lf 139104664576213)) (lf 3309941)))) (node (node (node (node (lf 882795696851353733) (lf 3391869) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 168228903354419) (lf 9298140900131284402234) (lf 168228903354419) (lf 168228903354419)) (node (lf 48933972369477) (lf 1098962979258581000) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537855774774) (lf 8781541981979301953572) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 99516071190675) (lf 6862900449926877265948) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845889723) (lf 130852689133576) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 1108019656671526920) (lf 14564270233) (lf 14564270233)) (node (lf 16980549853) (lf 1044942872669356082) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736280076) (lf 7822257243650597011486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 141298250432548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 9076545763175022510100) (lf 17114587351) (lf 17114587351)) (lf 3293467)) (node (node (lf 101716168335525) (lf 8855419035764380090414) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432139) (lf 1157562556476244038) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574767) (lf 909811792090644506) (lf 69826572574767) (lf 69826572574767)) (lf 3391821))) (node (node (node (lf 24740957921293) (lf 1144021519950659638) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 9372081008709192351820) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 891803990382395400) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 9224443983734231646244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7822230220957885309060) (lf 6862972507520915324956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107357) (lf 725164212334313492) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 747674507313201164) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881518900173848766) (lf 1071984262045827122) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302683) (lf 9372026940224896368670) (lf 1302683) (lf 1302683)) (node (lf 954873085387358340) (lf 1157562554194542628) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1826977) (lf 7748524305053594992660) (lf 1826977) (lf 1826977)) (lf 3260711)) (node (node (lf 1351112876781576204) (lf 9371873829932193398836) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 131405666967755) (lf 1126015366369067090) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654017433774) (lf 8560181047596826542106) (lf 139654017433774) (lf 139654017433774)) (lf 3408225))) (node (node (node (lf 918828892453732493) (lf 9371648630159615164432) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292327) (lf 9371927891819419615318) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 137447141163016) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732002907) (lf 9002893904764476096550) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10330573028833030774804) (lf 9150422815860589019164) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 1098966829697499156) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 8560181039900245147660) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 9076707920249398837318) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447624741) (lf 9371783751342576058408) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 141300398063666) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 9224317874148572020756) (lf 66528037642281) (lf 66528037642281)) (lf 3391797)) (node (node (lf 11879702695) (lf 8855392018564662329398) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 738667307118723080) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 9003083049351756234778) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3211631))) (node (node (node (lf 1220755) (lf 6641539518842936737816) (lf 1220755) (lf 1220755)) (node (lf 12416622745) (lf 134151224172660) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 945866977925742600) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857147) (lf 8560235097389424853030) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 102814874558611) (lf 9372080982320913285148) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 891801247240732698) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 6125057704176870785044) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 9076870052035007725642) (lf 3440913) (lf 3440913))) (node (node (lf 1324087980348211239) (lf 9371756733043346669614) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246156383649867) (lf 1098986072023400516) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7449960523) (lf 8781388854094412939290) (lf 7449960523) (lf 7449960523)) (lf 3178821)) (node (node (lf 3288702993) (lf 8043681238323460374586) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 909808493555515400) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 882795691481907236) (lf 139104933028021) (lf 139104933028021)) (lf 3277175)))) (node (node (node (node (lf 144040721170440) (lf 3506557) (lf 144040721170440) (lf 144040721170440)) (node (lf 31339638579237) (lf 9372026955618059157562) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 90163309215752) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672215) (lf 7748542328248197529636) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117108525703317) (lf 7822131141761518780444) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124085) (lf 135250735710216) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 7305577262904345001996) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243729007) (lf 945864778902454322) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103914386186381) (lf 9150422816960100646942) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 891802896977936420) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 909808493555761172) (lf 778329) (lf 778329)) (lf 3490077)) (node (node (lf 128105521160357) (lf 9150666020136072118318) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738507) (lf 1157555959674814538) (lf 14832738507) (lf 14832738507)) (node (lf 69826438094895) (lf 1098962979258777626) (lf 69826438094895) (lf 69826438094895)) (lf 3162451))) (node (node (node (lf 1207006484530069517) (lf 1135020368882270286) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1098979476296204436) (lf 9371909873022863589454) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704738771093) (lf 1071947978161569800) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955257345633878072) (lf 909818389160411174) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429708441) (lf 7896017197248293535772) (lf 14429708441) (lf 14429708441)) (node (lf 16980091061) (lf 88520618557460) (lf 16980091061) (lf 16980091061)) (node (lf 122610245001371) (lf 7748380185467472363532) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056889) (lf 8781541999571487998020) (lf 1056889) (lf 1056889))) (node (node (lf 1564831) (lf 6715425583125804515368) (lf 1564831) (lf 1564831)) (node (lf 5839069255) (lf 1157533967026012198) (lf 5839069255) (lf 5839069255)) (node (lf 1810593) (lf 9076689878363098628116) (lf 1810593) (lf 1810593)) (lf 3506473)) (node (node (lf 1450157) (lf 9150666023434607001652) (lf 1450157) (lf 1450157)) (node (lf 122609439695047) (lf 1157560359734657128) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991730552880) (lf 7748542322750639390746) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3514795))) (node (node (node (lf 11678236816) (lf 7822230214356251344912) (lf 11678236816) (lf 11678236816)) (node (lf 3825655833) (lf 9298239996915272777818) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1044942872669356040) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243630651) (lf 7748524314949199642662) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14563877013) (lf 9371846795140289593372) (lf 14563877013) (lf 14563877013)) (node (lf 12819292335) (lf 1125988427461771284) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 8560199054298754662412) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 9076743949046417866822) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 8855419032465845207080) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 141300800766002) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 9076870022348193775636) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359035)) (node (node (lf 12819226791) (lf 9298122883533751631926) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 945832893064773640) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 9224470999834437779482) (lf 66528305913909) (lf 66528305913909)) (lf 3408241))) (node (node (node (lf 1728659) (lf 7822230218754297856024) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 76974471086088) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 1107996566926999560) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 9224317884044176670758) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 837756402579759250) (lf 8043555122140730982430) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564833) (lf 945844442769276954) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 7748371182666264117268) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 9224444009022999085138) (lf 3178773) (lf 3178773))) (node (node (lf 12215189671) (lf 7896026214343152943150) (lf 12215189671) (lf 12215189671)) (node (lf 981897982156300482) (lf 909835981346619425) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16174915757) (lf 747682203894595610) (lf 16174915757) (lf 16174915757)) (lf 3293509)) (node (node (lf 11879702701) (lf 7822338323837052616762) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 1098959680723648520) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863540) (lf 1044925280483164196) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3408249))))) (node (node (node (node (node (lf 13020315780) (lf 3187075) (lf 13020315780) (lf 13020315780)) (node (lf 11879686289) (lf 7896161328929044070458) (lf 11879686289) (lf 11879686289)) (node (lf 133605361344659) (lf 84665750994952) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827109511255) (lf 7748515306650433257508) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801155093) (lf 9372026936926361485336) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 91268122460168) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 1108000964973576200) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227619420) (lf 9076870032243798425638) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 8043591150937750011934) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 1157555956453589018) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 7231871355800711905300) (lf 6375989279) (lf 6375989279)) (lf 3408153)) (node (node (lf 57727112241161) (lf 8043618181331607306286) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 1157540566243360838) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554572898476) (lf 8560036932408750424090) (lf 138554572898476) (lf 138554572898476)) (lf 3457353))) (node (node (node (lf 4899282953) (lf 981891931351760920) (lf 4899282953) (lf 4899282953)) (node (lf 64324987297813) (lf 9298140907827865796680) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1044925280483049480) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805995245751) (lf 8781596025174830497828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525670533) (lf 9297870667660967264284) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 725164211797442572) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 6125057699778824273932) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889951) (lf 945866977925742642) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8117414157133615939724) (lf 8043699237328807100446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521466949) (lf 1071946879925600292) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056857) (lf 1125981278890770452) (lf 1056857) (lf 1056857)) (lf 3178789)) (node (node (lf 12550791341) (lf 9371765743541136310324) (lf 12550791341) (lf 12550791341)) (node (lf 13758931085) (lf 1157562556744679498) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 7748515301152875118618) (lf 140203907735727) (lf 140203907735727)) (lf 3342675))) (node (node (node (lf 95118293049477) (lf 1144046259834699888) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307680295) (lf 9372062995410194464846) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 108856349179912) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812229816) (lf 1107976775717503014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905055) (lf 9371765730346996776988) (lf 14429905055) (lf 14429905055)) (node (lf 4228341791) (lf 909815645347594260) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 9224119711366920847372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 9002920942854914785348) (lf 2105585) (lf 2105585))) (node (node (lf 270353) (lf 9150404808059149271080) (lf 270353) (lf 270353)) (node (lf 113263121064130) (lf 1157552658723962918) (lf 113263121064130) (lf 113263121064130)) (node (lf 1712289) (lf 9002920916466635718676) (lf 1712289) (lf 1712289)) (lf 3457327)) (node (node (lf 1548461) (lf 8855337975369133785142) (lf 1548461) (lf 1548461)) (node (lf 16040714443) (lf 1157560360539963508) (lf 16040714443) (lf 16040714443)) (node (lf 9445818464106941382832) (lf 8781596019677272358938) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3260771))) (node (node (node (lf 26939175837705) (lf 9372080975723843518480) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639529) (lf 9298276037806919712880) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 909835981346619400) (lf 14430134471) (lf 14430134471)) (node (lf 13946297033705294348346) (lf 9224263840848648126502) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50031738724379) (lf 8043735265026314502172) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 747686059164614682) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 693635709831168020) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 9224480031222948347974) (lf 3178765) (lf 3178765))) (node (node (lf 94569275629700) (lf 9298275998224501112872) (lf 94569275629700) (lf 94569275629700)) (node (lf 8560262142083443769540) (lf 141303619682354) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 6125057707475405668378) (lf 136904835670185) (lf 136904835670185)) (lf 3375425)) (node (node (lf 1958063) (lf 9371927874227233570870) (lf 1958063) (lf 1958063)) (node (lf 14027448465) (lf 1125976880843948040) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 7453232293481722200100) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539313)))) (node (node (node (node (lf 11074183301) (lf 3309947) (lf 11074183301) (lf 11074183301)) (node (lf 16174686353) (lf 9371909862027747311674) (lf 16174686353) (lf 16174686353)) (node (lf 8929206032956583854226) (lf 945840589646282760) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684415537923154006) (lf 7453376408669798318116) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1243039680132481045) (lf 6346391615862070296604) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845873339) (lf 115459526115336) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 1099009158747635720) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498824769596) (lf 9224480013630762303526) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 33537051025421) (lf 7379535385880762466334) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 1157560354500165658) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 8560036929110215540756) (lf 17114587355) (lf 17114587355)) (lf 3522841)) (node (node (lf 89464347826477860678582280) (lf 9150548926545760272430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12249052440094493458444) (lf 1157559257941311558) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856929871) (lf 9224119719063502241818) (lf 62129856929871) (lf 62129856929871)) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 878304192522305566) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025301) (lf 9372062992111659581512) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206611) (lf 1125990074983677960) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 8781695104366632828964) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7822230220957885309074) (lf 6862963500321660567580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107741) (lf 1098966829160628236) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 8560027917512914272268) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099734106302) (lf 1044950569250865202) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613844549658) (lf 9150566932148176764958) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111747289221) (lf 1107975679092113444) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 8560172037099036901396) (lf 1827033) (lf 1827033)) (lf 3326245)) (node (node (lf 1523884) (lf 9297996781644673400884) (lf 1523884) (lf 1523884)) (node (lf 61029271330891) (lf 1157559258746617938) (lf 61029271330891) (lf 61029271330891)) (node (lf 139654084812974) (lf 9224254827052323602458) (lf 139654084812974) (lf 139654084812974)) (lf 3359063))) (node (node (node (lf 774704907479523460) (lf 6641530507245635469328) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11437512784544570728486) (lf 9372081013107238862932) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 9003002017000365523092) (lf 130849266089992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827377979499) (lf 7748515307749944885286) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 117659959279768) (lf 7822257242551085383708) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228243487) (lf 1044923634168954900) (lf 4228243487) (lf 4228243487)) (node (lf 9224362949183415074970) (lf 7305793435686459179020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 9224444001326417690692) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 8855274917277769089064) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 1157559255793827878) (lf 57729259987013) (lf 57729259987013)) (node (lf 1982658) (lf 8781596016378737475604) (lf 1982658) (lf 1982658)) (lf 3277107)) (node (node (lf 11611185293) (lf 7896134305132256542774) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 1157562559697469558) (lf 16040845519) (lf 16040845519)) (node (lf 16846348531) (lf 9003056027753991962650) (lf 16846348531) (lf 16846348531)) (lf 3211625))) (node (node (node (lf 82209907429036952849055752) (lf 7895909108658213191704) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 10805583880) (lf 12416639129) (lf 12416639129)) (node (lf 16577716439) (lf 1098987168514752520) (lf 16577716439) (lf 16577716439)) (node (lf 139105067229371) (lf 9002920926362240368678) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1270064576834273307) (lf 9371927859933582409756) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 466993) (lf 141297579343898) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 9002704743684521541652) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 9224317903835385970762) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 8043618180232095678508) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1157540566109143108) (lf 1663051) (lf 1663051)) (node (lf 136355079848104) (lf 7453223280784909303834) (lf 136355079848104) (lf 136355079848104)) (lf 3506497)) (node (node (lf 3288719405) (lf 9298276005921082507318) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 81367216062472) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 9002758795676143108132) (lf 139104664576181) (lf 139104664576181)) (lf 3342709)))) (node (node (node (node (lf 319497) (lf 3416479) (lf 319497) (lf 319497)) (node (lf 168229171789875) (lf 9371927876426256826426) (lf 168229171789875) (lf 168229171789875)) (node (lf 51132995625029) (lf 1107970178647539720) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672243) (lf 9002902910864219226148) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99516339626131) (lf 7379409283991684235292) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001528610971) (lf 141303216979976) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 1126035154961088520) (lf 16711884953) (lf 16711884953)) (node (lf 16980549821) (lf 1098986069003108402) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736230924) (lf 7896044219945569435678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 882795691481792545) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 9224119715764967358484) (lf 17114587343) (lf 17114587343)) (lf 3326235)) (node (node (lf 128104447402149) (lf 9150566940944269787182) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793849541) (lf 1157540566511796298) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856700463) (lf 945840589646479386) (lf 62129856700463) (lf 62129856700463)) (lf 3457357))) (node (node (node (lf 42333143965709) (lf 981891933633462330) (lf 42333143965709) (lf 42333143965709)) (node (lf 846777897163456660) (lf 8043744299713359953998) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704470319253) (lf 909818389160312840) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393817) (lf 9224471005331995918372) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10671562899) (lf 8043564128240474112028) (lf 10671562899) (lf 10671562899)) (node (lf 16980091067) (lf 738678859507204116) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 7231871351402665394188) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 1099005860212703282) (lf 2105473) (lf 2105473))) (node (node (lf 12819095707) (lf 8043564134837543878696) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 91270270042150) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1810649) (lf 8560181044298291658772) (lf 1810649) (lf 1810649)) (lf 3326247)) (node (node (lf 11068316686594672459788) (lf 8043735278220454035508) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448523) (lf 1157562557281550418) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 9002902905366661087258) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 918828892453707908) (lf 6862900443329807499280) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577388711) (lf 9150666042126304673878) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822150) (lf 891820483057057800) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727732002875) (lf 9076680881059448520742) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10330573028833030774792) (lf 9297996768450533867548) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 1157559254585868308) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 9002902897670079692812) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 9224281872839343685702) (lf 3449251) (lf 3449251))) (node (node (lf 160531650773029) (lf 9371846801737359360040) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877768) (lf 108862456250418) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 8781695095570539806740) (lf 62129453998121) (lf 62129453998121)) (lf 3359031)) (node (node (lf 1450159) (lf 9150539923744552026166) (lf 1450159) (lf 1450159)) (node (lf 5436448841) (lf 747674506507681800) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 9076870025646728658970) (lf 2007157) (lf 2007157)) (lf 3244399))) (node (node (node (lf 10403094675) (lf 6862900447727854010392) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 137449759055994) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 1044946171204288520) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 8781596026274342125606) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407060603027) (lf 6862945487022662680606) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 1157533966220705818) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 7231862348601457147924) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 9076897073632771997770) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 7379517380278345973806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246157188956235) (lf 1157559257807093828) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255266891) (lf 9002749782979330211866) (lf 8255266891) (lf 8255266891)) (lf 3195205)) (node (node (lf 3288670225) (lf 8855337977568157040698) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 945837291111350280) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 891802890870865956) (lf 136905641074869) (lf 136905641074869)) (lf 3309943)))) (node (node (node (node (lf 1677860873) (lf 3539325) (lf 1677860873) (lf 1677860873)) (node (lf 33538661834789) (lf 9298276008120105762874) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 882795691481792520) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 8781559996377811468324) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516071190661) (lf 7895918118056491204636) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124077) (lf 141303753916424) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 6051225687487578062860) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975227999) (lf 1044943972181000242) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103914386137229) (lf 9297996769550045495326) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1157533966891794468) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 945837291111596052) (lf 778321) (lf 778321)) (lf 3359007)) (node (node (lf 828759099802173604) (lf 9372026949020989390894) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13758980237) (lf 1098989370558283850) (lf 13758980237) (lf 13758980237)) (node (lf 13503584177088541573166) (lf 1107970178647736346) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3195219))) (node (node (node (lf 1207006484530167821) (lf 1144027568137027662) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1098981675319459988) (lf 8855419053356566134862) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206597) (lf 1098969576328445960) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 945847186716246054) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905049) (lf 8043591149838238384156) (lf 14429905049) (lf 14429905049)) (node (lf 12684992669) (lf 882794047583322132) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 8560036924712169029644) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 9002902928456405270596) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 9150395800859894513704) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 909818394999078950) (lf 5839118407) (lf 5839118407)) (node (lf 1777873) (lf 9224263830953043476500) (lf 1777873) (lf 1777873)) (lf 3391789)) (node (node (lf 12684992677) (lf 9372026952319524274228) (lf 12684992677) (lf 12684992677)) (node (lf 131405532717255) (lf 1157562558757945448) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161131920359472) (lf 8560199061995336056858) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539297))) (node (node (node (lf 13825720464) (lf 9371765723749927010320) (lf 13825720464) (lf 13825720464)) (node (lf 8120639543) (lf 9372026973210245202010) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 1071964470836232200) (lf 14564384967) (lf 14564384967)) (node (lf 69827243499579) (lf 8560181054193896308774) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972878685320454292) (lf 7822338307344378200092) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325175) (lf 1157562553120800788) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 9002920912068589207564) (lf 8389369941) (lf 8389369941)) (node (lf 3358983) (lf 9224317901636362715206) (lf 3358983) (lf 3358983))) (node (node (lf 95119098552453) (lf 9298140890235679752232) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 115459526115378) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 9224443974938138624020) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391803)) (node (node (lf 1433767) (lf 9371909859828724056118) (lf 1433767) (lf 1433767)) (node (lf 7583965201) (lf 1044912086343319560) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 9224480007033692536858) (lf 68727329169461) (lf 68727329169461)) (lf 3441009))) (node (node (node (lf 14161240211) (lf 8043591147639215128600) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 141296639508488) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1126010965704917000) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 8781695105466144456742) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981871590655615122) (lf 6862972508620426952734) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2105535) (lf 1157540563290570778) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 8781388850795878055956) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 9224471030620763357266) (lf 3277077) (lf 3277077))) (node (node (lf 12215238823) (lf 8855256906177794457646) (lf 12215238823) (lf 12215238823)) (node (lf 113263389532354) (lf 909835987185123398) (lf 113263389532354) (lf 113263389532354)) (node (lf 16980222125) (lf 7231871359099246788634) (lf 16980222125) (lf 16980222125)) (lf 3342661)) (node (node (lf 11879702697) (lf 8043699252721969889338) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 1107966880112607240) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004367540) (lf 1071946878650040356) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p32675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e3d087118fe61c427acc5670c952cce5998b3506293c962e7854e9e2f057415c82389e230ca41b64abb95722aec18a4b318a22132258ac6cb0f412bbe38a8a238f62203a4e9c2af13a5278e18d83828ebb208c3ae434586320d124e9c6bb09ce0bd408b8769102e1c624c2c2f50fc21f8c3b64951902e1f724a7c7a112971fcc40547c38382013a3d7c8230f5d1e6e411879a8cc308d40b5465d8f86152a32ac6c30d82195432b865d0cc229924a1c6c70d8a25444a58553129d196e2e88f168cab1b0c360865b142e1954511465b8cb6193c50a47818f621e02398cf4d0e611cde1d58f208da71b4c39b478d88ce03420b8c1710d8e1b042d681710d8e1b0c360878d0cfe3e642d7478d82e20f1c29d85331eca132239ac00f000d1b4636386c50aae15644f446cf8d8e1b042d646cb8fe61e320b8c16d0d8e1b0c36085410a760c3417f86cf0cfe19ec2a685cb0b9e174c12c86cb088e1cd45b38b6116aa106c2c085831e120e140d981a7162a0c9c3be86d10e5a055c0b8817312f51cd613f898504fe1b1c36286c30b02160c784838503661cd44a18b2d0e921b243938157030215ac79247359ea62cc439a8f570eea201c3a447358e6a2c6a365c27f0d962d844c2cbaf17663d5c3a486c90e4e1b1c36185831e1206cc59186cd8446056a365c27f1e221b2c3d087a50d9a1b443c68751128626147ab86c70d8616047c9838513a62d742ba8376930b2da47a38f091661250e7ac8b668d9709fc78886cb12862d9c1258bc69287250c1258b0f130a3e4c5d149858aea12941fd8413083e2b6c0088337070a0ddc3c686cd1e121d347a38b3092871b143608b691f26274c1fe860b0c1a298a365c27f1e220bfc0b6830d04b226144a183fd07f23e4c4e986cb1742129458549d396ba129457746cb8d8e1b0c10c874b0d961fc430a86130bb23cfc2c689ea930b1b143618b69178e2c3c7c98ba3094a278c7be89e492873e4c13f86c70d861b044a189ef0c0e27b44e98597130a3e660d385829287114c2a2853307a20d241af894315f62bbc2ba8f60928705b4186831103463e645d08bbb153612940c389429f331b1c36286c11f32278c4f489f1094a16347b08b5c9f331b0431a8607173612944f34f1182da0bfc18682590d8a2d945d58bc11786092c10c874b0ea21b2c36887f10f4a275c7cd845308aa2e2c1a583491f320d7c7888bb90c6a278a7cdcbab17861b1c36286c30a8214cc30983f90c6a17645dc89dd0ad20d7c2394f9988aa0f045c549d797562f0436286c10a8214ec2238b7308360fe44eb860713b13e5620d8f768e5f1b4c39746cf9f2a1b3c29d85331eca132418d84990d8e1b0c2a785cb16c22d9c5aa841b07f61e7436487750b023e5e1c283269f2b14ec2998f6509923e4e36386c31ee13e46364872702b53e3e3d083fa9f1b106c7c5c3fb1f130c9c7c3cf1b0f393e1600880069e131b1c3618f088dfb201c37e4f83821203ba7c0c21b1ef53dfe22983fc9efb176c2ec8f7b842e3d9c1fd4f798f621e927b7cf6f0a953dde2a583fb1edf1f1c3d1c7d90f453c260e185828d9f3d947b785cb0b9e19e43678017152127be36386c50d8227c44f4859313a126b61af85688d9f05b417f830d04b214ec29984c90636126436386c3135a1b3c5e08581070a0dec1cc8b7713de2f1c36386c10a8214cc2398b8f08aa276c4ef8593139d27be78483fd0f3a1b243ba8323069a0d1a367c53b0a6613244d6816d05fe0c3412c86ce927b005c54b473588360c9a367c49913de1b3c3bd87350d8e1b1436181af036207440ba81810ad624f41fd87a50da21d4410a82230b02070c1c28399064e2c6a49ec6c70d860c34183858103860e6411c893c93df1b14361874f0f4608544f783fa9ee71b3c3d183fc935b0c6c24c824b178e26b410881af1ee61b3c3d183fb0836107c5bc8adb1eeb00444d74f7383661cac0e1815b16613dc61cc8580935b092c5e38bc309321b1c36286c1135a3dc41fd87a30f4a1b3c36887c70ea2085c7b98a21143216342a54f738d8e1b0c36085db0a96288c2c68a1a9ee30c6c20d841f16f22b6c00989af80ea001a4d6cbc70d8a1b0c1868307166208e47a382230ea226b44d786d10bb21e941fd4f6f9eca14ec2998f6d89923dae18d854e9ed30ff410c8f678f4a1ec43a84f2b844606140ac493d861a0c440b681a108362c6c795822312793d9618e8f638ba6153a7b0c24b1e7f152c79f821893df17742ef89ee9ebf021c56b4f5d8a8214ec007801308a13d6e08480909eb32f1c7abc24b04313d563e3854a9ea7088c7a38f5182b63d3e3a48f4d900e1c9a7a5cf471e933cfc2a54f478446085a7a2c8070dcd3d0e783878c9e83152c10b8f3f8f8e3cf63ec874e9e770c740034f39870a3ca279bc60d13453cd63058a469e433c841bc4f338a960eb43e48f2f06f13cc61bb8f1d06453cbe3d887909e5b2c840c28b9a9e572c6c0c28b709e533c841bb4f27801a001a792cb2d030a2eea791c6c90eea0c92790cf0f0f193c7e1bb83271e3b1e2478dc8070ee93c6636286c108ca18a278bc6c50d823c5623486289e27042401f4f11960e2e742528baa9e1f1b34786c7c50a953c2e23384109e13114c1a54f078fe61f12399c8090e653c1636386c103c216ba4dec6c70d8a15642ab89bc9e070c4418681770341) (ReplayFast.packedGroup 6 0x255c2a98ff092af1b1c360895714593ebe188830d1f5d1bde38488010f6d1b6636c86f6a00710142a7500190461c7a7ffc07501591b9e3c486c90dce00fa7fec31700220cda7fdc0d9118e045a7fcc74b0fe320243f84ff78d921c9c0ab4f6787f23d9c10a4ff58d8a1b0418682ff04b2172423886289fe70fe419ec33d06493fc62ac896492af15544ab402d805a2a4a7f7c6c30d821b1453686c714d615142a0836d1462154c0158a929fdb1b1c36285710d8229a44438965145a15640178a929fd71b1c36285450a823fa61b485689ebf176c7af4fe7864e27364e681588df71b7437d4fe58d8a1b0c2a0853b0bfa180c2e684489e87044c09249f38a8a0c4c188807293e31b1c36281970ad527b6125808893cf1dd419349d98f82152a4e5c54b1e860dd24d3c323139a055a463c719102e1c1a460c6d90fc11e1e3f187869103021c04288c090bf002c00346db86220c340d145258102114226fc6c70d8a15a20fcc6c50d860c341838603066e00440098236822701ec003409b8dae1c2406b408981121b0436289f10d8e27b436189f30d6e150429d85830b0207e404d85210a4a11f4240848513b2272c4408329088e11242eb809d118e0abc34788150daa277c3ee885f03f616fa04dc1f90d8e1b0c2c086c10d8a27c44f986b70a8214ec29984df0102026c2eb85d90bb627644d38447014602a41cc8881118e051427382af0db61b5438c881502261a3407084c913ce129c4a4c4a9172d1b6e36086c513e209a40a2870701a9026e26f808101121b0436289f10d8e27b436189f30d6e151418983110136231c0a184e7055e100434782ef102a207436a86db0fba1c742df811707be00cc039885e8137137c36386c30b02160c04486c10d8a27c44f686b7013618f43ff86d70fbe277c42f883583f60f7c2df47ab85521a3a04dc26904c6220404d89a689bf07e436386c30b02160c360853b06260c1c26f87ab118e013409447ab81121b0436289f10d8627cc35b854106260c3420082691069137e36086c513e21b0c4f985410a76175c2ec844b13b1100615784e70c7a1a3c3fe8267902e20520fcc4df0802020436087ab12921b144f8826701121adc2a08313061a07e431e8485106b037c44044df8802020436186c10d8a27c44f9830d060e175c2ed823b134d100636086c513e21eac4a4826707ea1b1c36185810b0602244f986b70a820c4c18684df13b207e4200863d0bb6269c41a89df10be00a444080a301bd277e2a2831306223f9241ac6c70d8a15ac54944018d6e1b0c36089f30d8a27c404483f50f56252413384df13b220d423c89df0802153a0fcc6c10d8e27b40fc86c30b02160c04486b70a8a0c4c18887ff0dae1f7c2df83df10be3f96022807289bf176423e84df0c7a108c3d487fc9fc73f5c1934fe18d8a1b1c2b54f918a963e443e04fd78efe1cbc0ad4abb80362aea4e6c72d0efb1ec43be47ab8d8e1b0c2c186c10d8a27c44f98835061a1c3c78b89a70bb61b1c361858303922732387c5cd0a9d109636e870e81133f5c36086c713da1b144f88553139615544a486c313e61adc29d8313061a0c1c2c185811e2e269c2ed82a91fc20c7c1d3832913b211f426f868f10321b5c3d584250102022409488c69fbf15147ef4fd79fae3f8636086c513e21b1c4f68553139615142a88fdf8a820db27ebc6c70d8616042c186c113da1b144f88553139615544a485511ebb0c4418683291f5e180a5b3cbbf1736128c5d44adb95b618d45684b2d965a2d9c56b4ab186461dd62a5877514e7201c3e049cd8d8220d429d8313061a0c1c4e68a73000e2ac456b81291eba231a558cb8f0d8215142a0801115362ddc1b48351139529ce55886c11f6629cc4634fb38a760c4c1838fb2939b2ac4360853b06260c1c4e68a73118e3ece0948077024d29ce03d8b0b021201d456b49cd8d8220d40038a7316162ac4360853b060e0c4c09388c702122b5c2a28311002201cc42f8037139a0ea41e0806103be3f5a539c6c1106a14ec189830d060e29cc56b8129118e001c7aecf5d165a09044d38b6784422d9a7aec6c10a820c4c1868f5d13b2037c042888094e7038436086c313e629cc35b80811f66231c7eec4e7055e044c7edc71d0db620743474fb38d8204647ed80991f6622027edc6c1106a001a7d9c6c10a8a0c4c188830d001e2a6c039885f005225240cf81df1f653f6618382ff02e20a6a7ebc6c10a8214ec189830d060e3f5c0078f5d0016037c56b812913b2220404288c69faf2d3c3608311061a2cb454d819f030625227e7c5d31f9d3f565ca83ad17893f4e09a80fe9e630e2c7984fd18a8a1504006836c9f9f1b0c360867b098605c27e6c4671f853f2e03f80069f93089c0ad4fc78d8e1b0c2c04fc58ac6192a459cfc505460a7c4594fc5915e0ab446b4fc386320d2a7d4cfa9022d03d607a8006812f0aec0a5809701ee04927e0cfb509913efe2e5854e9f7b12342254fbb865213c41d44fb989d213ac19b4fb78ed20bd27dac40b081a174c2664fb382fe067a7d8c31706693ebe0ae81a49f5b0c640034fab8dba1efa7d4c52b0e32205c3da4fa7902e1cfa3d4c8170f511eee36d87bb0a553e9615684e3036e0e443a187998f7a1e627d1c7410fc6206a410c82310413e8671684a51c491d5640b87549f3f124c3244f9d81e2)) (q (ReplayFast.packedGroup 6 0x3ce0e181a481530c642a740a3968e2ef41258b62812702a436086c7014623c418380930a760c4c094818b014b1b1436180a5014e180a054cfc70d821b1c2a283110626024c0398865015214ec18380a311e2049c09488470a822a6c07a8887005628b4127801107520da41e0838301e6017a127c6c10d8e024c05188f103173ecc80a40f581261b0436380a311e23ecc183853b062604a44238099000d02a618380930a760c4c36086c7014623c409486c314d61b1453485d90bb602a2051c6c30d821b1c53584e701ea1b5405186b70d8a29a440a87ab137e0abc34785d71ebd03de03d8afa814703d436a87190d861b043638a6b09ce050c04986c514d21514189831100e621941278a4d0552175c2ed89bf0316402401a897102ba03dc5168fed0146097a07bc6c10d8e151407a86d51f8e093c526854101ee3c420c5c6c70d82093c52687190a8214ec040818b025e1142154c6c70d8203d436a88150d8629ac15784e70d6e1a3a0c5c6c10d8e0c4c18685410102037c4438083137e1514188809300e621945168fed0316057401a897084bf1b04363854506220c4c049807310ca150418680df150600ac443424f8d821b1c40a86c314d60abc27386c514d21adc2ec868e83171b04363854506220c4c049807310ca1b0c53582af09ce050c2a0830d022e29fc040802b01be221a07bc12f13e21b04363854506220c4c049807310ca03d436a88150e321b0c53582af09ce1b1453486b70a820da42b580f7006a25c40ae87ab137d03de0a185410a760c4c18681170102037c224845100fa119c7fa80cc81eb1b04363814301261b1453486b70a8a150429d831306221c1c3fe80f5110e121413480d701aa02040428073149a21940158a2d025e0db407b8450825f0ca47e340f78bae154431e40f58d821b1c07a89bf108e03dc04ac095013e001a07bc54106260c3406f40f58e421c1c36086c702861b1453480f5110e03dc28e847914b202f405f893501120b2c09940f78d821b143638a6904c61b0c53585db0d6e1ff431e870701ea221c2a08313061a037c2a886c10d8a1b1c534821b020e211c188830d00ea3f1c07b89570e6a069207bc5450a820db40088329016503d61318143090a020c06a40938d861b043638a6b0d8a29a40198093110e05142428269031626fc31c825f0d821b1c12789350126221c0a288470a760c4c1838881024a038407a82a9000e287440980f7058e1b8452f871f0a0204ba154c6c30d821b1c53586c514d2062c4df85db0552097c42386b701ea001c50e80f714be136432c868a8e7705142738083201107be5818635161d063656d8ad683171b1c36281ef0ad6062c36386c103de15144cf854106d605ec0be8b6912ca3fec0a8818b02da1b0436286c714d2024c4438269090a0514423900d10ca00a40fb80d7031a1c2c3f1873aa01b016479380c51f853fee1868307110208da5b4c1ef1fbe267a596c1451ff5267e0498fec83df07bc440c25f0d821b1c42389ae8ff70abc80841ef8d821b1c0c5830d060e08dc0a8815d12e207bc3b4c1df02fd1cfe36286c3086617342fd41ef8d861b043638a6b055a093c49a818b0d8a29a4049888704d2051401986b702ee267c16781ef05ea1da436a873f036d1d6e17a80d70ed61d5e400870884bf1b043638093110e0c34183800b0012003412f82371fc9097e36186c10d8e29ac3628a690a8214ec186830704bd093e36386c10d8629ac42386c514d20c34183824f0182001c0058009001a08dc4df85db1fca2cb2127c0890d821b143638a690126221c1348485028a00cc3618a6b108e14ec189830d060e093c003800b001208dc4df8135024a18e647884e70106402446380d4849f1b0436286c714d2093c30580c314b1093e03d818b02da1b0436286c714d2024c4438269090a1b0c53586b70a760c4c18382ff00ea220409285d711e218e427382af0ff61ff437086d50eae2054127868b0586193414d8a1c83171b1c36088470d8a29a43ad800700f6062c49a80c10186022452c862f0c162c3c5a88b6902e23f645e782871439062e36186c10d8e29ac183875b108e001c03d853b062601d409288f1055e024c44388810bae1b145348269090a051435b8311061a0bfc80b86d50e0e1da43fe80d70c7a18e42a88605034609644b280890316403280bc6c30d821b1c53583070eb6211c003807b0a760c4c03a812511e20abc2738093110e22042eb807d028a00cc35b85330e32205408a868b01ca19342658a5e91031b0c36086c714d61b1453485410a760c4c186830700ea01f403d823b089604944df8a4d1102176c56b4f5f861a0c1c11c475b8d8e024c3628311061a002c0cf8fed0ad63f4212fc451048229347af89be81771b1c36085ae8173051406c806f016f1c2440086f48153293405489be8127405c36386c10d8629ac3628a690d6e02dc04980bb017201f403d893511e22964044862f08f2182c12f82cb161e2ecc5b480e501c63df450e86391fb2201412786dd0eb5405e80986c70d8240564238006a0271504189830d0012037a049c53b06260c1c049807b0249404635b88150d1d200e401870d8f7a1c32016c5570059403e03b8006a01b0b2c17a500b870a1602804c2af022d401e03c840c8f57176c3d550058d8e1b0c2c14ff186a223724abc6c70d82) (ReplayFast.packedGroup 6 0x51c13487df0056026a3efc6c10d8615141888313071a01cc433818d1fde154404986b70e4b1f7c41a438d8e4a04bc18683070d821b0c2a0818d0a76114452786c514da205436086c306260c342a080df111604bc0c6853b08a2293c1c68849060e2b5c0428f4311e90e360c6800b00120e321ecc5cf0cf906360c6812f0d861b043628a6d062615142a0853b06220c34183800d0026004409480730482037c47a88671382222c0418ad7150617740158a4f065a28c20c6c6c30d8221240038075031a04bc36186c10d8a29b4186830715ae0f64423418d8d861b041898541061a02040c680df11160f6452780850ff623d21ecc12f0a8214ec03e844a831b137c36186c110920634425888107b2221e00980069103063442586c30d8221247c2484b909601d4568484b825e2eec36186c1061a0c1c0408880831b063436186c10d8a29b404985450a82154c1b58a308e43077c0d8418d8d861b04424884b0026063400342a9855211e20c6c07b00ea04bc36186c10626150429d830d060e037c0c6812504761c844454885949e021447a488184762d8c11289c090971b0c36086c514da024c188830d034a25ac2aa884a90e71b1c36289ac90cb002408948558012001a1c6c12f0d861b0418985410a760c34183824101be0e3422889c111162b5c0438a4e909704bc5dd8b250d861b04186830704722d8c11189c087b304bc5dd8b250d861b04186830707b1211e52788158bba08ec4e0418d825e2b5c36186c10d8a29b42a0853b061a0c1c0c6823b13821774527844b0ffb174478c402d9fd600b2028c39b00a11fee09786c30d82212418985410a760c34183808101be0494445800700fe3ef411d8a4f010e2702390c8f50106270237cc08509c22cb21eccad10482089c4e0438d825e1b0c36086c514da150429d830d060e090422889c10bba293a0fcc7bd0df1058e0fd83df00d504be1c685510ff6175c36186c10d8a29b435b83130a8a1504186830701be222c1ec8721025e3f941b4809f02c6002c11b41638d821b0c44588490626150429d83070226049447a8085149e112403e8006825f0f6409786c30d8221241ec81f90d6e175c1c6855106260c343fd854101be222c3628a6d0e4214ec1838a4f066e021447a812500f6058a0fcc32b065a07e21ecc6c5071a1b1c2b4438d8ff61b0c36086c514da212404983130a8214ec1868307071a049409480df11160f645188553152600ac433804102250f6636186c106261fec183853b071a04a409288491fa2044a1c6c6c10d86211c4e087fb0d8a29b44248093062615142a08311061a0e3406f836d111628c42a983d9152600bc4b581a500fa058400343d98d861b042a0853b08922054527438d8d821b0c42389c10ff61cfc1c68a3101261b0c36086c514da154c5d48849062615142a0853b0a660c4418680df1526222c017802b12d6219c0d28faf00e6058402b8f27073601ec5cd84c916061294532438d8e7e0c7c36086c3108e270447a81430ff6175c3628a6d1092024c35b83130a8a150429d8533061a037c1b5888b013e09a42428033001a212c51a805707b213947d7896b0aaa2ea431e87fd0ffe205c40080070f2a1edc03d838d0a562c0c1b7849d09922992425c73f0ff61b1436186c10a7614cc194839b149e17ec04285cb159a2b7c56484c709462992423c6c30d8223d43fd83130a820c3442380df1115211e36286c304361fec7f286030d8229b4049808315a2154c0978a30902b2b445b8841d17511fee80286c30d8221244d786c30d821c947e38815013e02843fd48158e4a027c36286c30c063f1c3608849012a1fee44587fb13be219a3fdc6c30d8221244d780111fd63fba392c0090d861b0442489ae805b024c36186c10a8a1504188830d034a0dac4b5802d14611c7e2738fdb20111b560a18fdc813f027c80246c988ce032a0b1c6c50d860c341838007065e004c11b8602814b01dc39a409f8d9203842eb83190d8a1b0c36086b70a8a1504189831102c6020403b8007014a0044039809f0daa0db42a8871f028a1c845368fdd11e51c860a28269090a0354401863c8dab024c36286c10daa1c7c44485531109027e36286c30142027c30146d581261b1436186c10d6e05143908fdd14da219c36a8a308e43024c36286c10d6e23cc46e88550dab09a42a986d510691c7640e86d78f7a1c7236ac1450d8a1b0c36087dd0fbe1b5436b870901aa14842428a6d0ff623ca38fc0930d861b0435b884b10e6222c1ef81fb09ce0abc2df895120211c662e4854e82c71b2418c87190226058c0098fe48e330c1c18c86c50d860c347e382370c063f9419781128d930c1c17f86c905361b862e580a88d9314ec1838313024e1b043708719035e06c40d98fc7070a1c7c07a81c30d9103d607a88ef11b203a4454471f8632151429d805b0dba0d2c1a383a901860cac00346c98d8e1b145898ae30d922c0c2b5856903020d341af89a715e51b2632a80930d8a1b0c360854b0f821b243938157030215540c58a6d0cb2298a07ac0f51242039450b47198a7614cc26585cd01511b8636186c10b9619f236ec31907820e0a31cc31900fa173478544798d861b0433f42a98d861b0429d8533099a13242e9867c84bf1b74392424f930a16fa0c5c0930d8a1b04510855512a903d607380e31265))) (q (q (ReplayFast.packedGroup 6 0x29642a28a2f0a660f44512864d060e0bfc50247918cd2288c3c84a47839206ba512c6c50d8215142a08b4716a22d0434e83ad0126291c31a8553169e289439f836694b320fc3268155145e0c1c17f8b4b14af295c14d872094af0c74188830d00fe077c0d6817b14ab001c0af81a4947b0c4c2a2831103be01840d48945800e23c60218072907f23c44a2883f147a1c82528cf9306cd28f618d85410a6611cc3268942928b1504299847302aa0c441868b4716a2283434e89451e12068241fc8f10a6619340aa8a2f0a8a0c1c17f83d1130a20fc502c29b139f077c45449858a7614cc32684c70a8211cc5068b41075a273a478c5410a6611cc3268155145e2d2c5b28bc3140a23c44b1c7210636250e18382ff053601ec00381df130923c65d5864d0d8a1b0429d8533098e2e7444584a304fe29444b18a549093283c0b848158a961f2479f87b110ce23c23e0c55712851c9e2b985771739055651e8849063605542a785cf1029055651e88490636153c2e48a2f00362e2c5c48b8f0ae6152c3e087c7100e1f64393874f16b229340d781b31e122c7c0c28154949b2d6413f8fd9042e3d1c1128b1f014a2b124a0c6c70d86250432a4a178192189c0654849909228f400d8b9502e2212e14c83d98d861b041ec484980362e0c51e816d0cb62e1c2518b89145e2e2c29d85330c9a131c2a283d106220c34424883d13b6164c78481a112c1212651785330c9a15141e886c70d860c1c17f829b1f3222a241fc53b0a6619342638545145e0f4441e83ad16ba24d429d85330c9a131c360894915f6276c1438593142d20f64248867109520ee36186c1107620f4328883e90971b0c360884a947b28bc0b68a4d1f9e28f2529c5771ec1293e5b2824b178529362a0853308e605b418682ff04b225440b68a2f02e228f2521c13501fa032c0948006947b006c4b84a3b86560da2507c6c30d820a64507867e94731b14361853b0a6605c47ec84cb00362e545ac8af7171e2e1c14384a714263df450a4a37893228d613f8f689463196c59c8b4515d62d1c18d86c50d8615142a0853b0a660c1c17f829b16a6132c14384a70702276c5098a150aa63df44fa8b4f06ce0ca42e485fa82ab088c0aa4a2f8d821b1c0f385ae945b057c00349d18d8a1b044e88f3501112746303860d13a128ae31a8612943b13041c1498d8bb2263250cc4bf0cf51fd63ec87f4901b1f644064a0f898a05c24b4c969147928165028bc294172e545058bce941b2d4459e84551689282e22a8bb6940b2e2c22a8baa940715d47994985826a032c4c2805c93ef152c539872693cb04d402f8985019125264f2894915fd279625384a315f5258636286c10126298c2aa896093bb14ec29984cd00fe131a440c88110ce1b0c04488810ca627924edc6c70d86024c52e86531421273e36186c1147628f43288a3691171b0c360888b10ce283c3288a0c93931fcc3eb49c7894a28da4e2c5771e4127062b9869d132526fe34e8668933f15dc254837891171b0c360888b1415264e3348f0f1015263e13f8f3e930b404c4f94129a0260c4c29d8307025125f617f830d04b21b0c5e28b4b17862d945d5824b08aa02244ee86530ca23da24b8c2ff061a09645c58b9517262cf44aa8b5892b70bfc18682590112256c34e884692d703ec0324969939e182451c49658d8e1b1452b860913b5258e3048f6892af237436386c5110a194c4a18a190ab227da442c6c70d8a1b0c44248dd8d8a1b04049895711ba155c51749398cd2253c1fe49378d861b0449d89390ca224da4adc01b16a1255634e89ec92a301ec09a80d0928b1b14360809314b615544ad494186f6160249ac07b026a0412094c099025123d622a88ef9ede0ff2368c6c70d8a23bc36889c70aaa2722479c7b111e31e941fe48ef8d8e1b144a289470aa6250246ec6c50d82255c4b448d98d3a168a2eec6c50d82177446c86090c0e25f246cc6c10d8a1774044860b132522a609a80648fab20243ea40a3861a0bfc12c80a30111222e529865314a91f2e3e5854a91131834334488594ce258c2ac8a2a91031b0c04489c30ca22712433c65f0cb200b2425c849148a194c52148498d861b045008a050ca2280a423c01b16a5205600d8b948fff0e144e5459d8b3a165c04947fb960e12a45e247df8126165c4cd4725895215dc7944709805607d401a80b88bdb17b42a74705814e0afc1c646f78a1e1ad235bc51508e517764c08f37131d16f61f484eb0a9115c635f85bc890317e4279869888fb1b0c13b85f50c8d0e360a5812884c70abc34640b5a0021c12057c0b5000202ba0c6c4890a260f8c2a4412f828e00dc2728116817b050c1558035022d026e11182271a35025613484850a561bdc06a402d831a04bc36186c10d8a29b418985450a8214ec1888307071a01cc4338147005a222c13484850fbe200438480d5010211440948884805b15142a0818d005a0db42a886c10d860c44189838d00e6219c3628a6d1092024c35b830d01be025403a89c1000e098c0508a4f08fa177431e87ff10021c92016c6c10d8615141888313071a01cc433818d025e1b14536884901261b1c2a0830d1462154c04d888b01be025403a89c1000e003c050802d149e17745dd8571033e077c1a480bd00b9026e36186c10d8a29b4240854506220c4c1c6807310ce) (ReplayFast.packedGroup 6 0x16ee35f85ba8ec71dcc3b147458ee61d12391c7bd0e451d4e3b287528e2f1d9438b47038eca1c0a377c7650ddd1c563d887148e031ec438046ed8f621bb2372c7b10dc91e5e3f187968e8f1f8c3a347418fc61d023c2c8010f091e5640b87948ebf205c3af46df90461b7a3e4c7d90fd51c4e3ec87128dff1f6437f46e98fe61ba23dfc8090f9d1ee640387e88f6f201c3e6454b8f92152a295c7bf0a551ed63dc852a8f671edc295476f8f6a14aa3b6c7b30a550bd63b782f48dc71db417a401d8dc6007236fc6df00391c1618b8f2682630504098406d828e01b2099c1410265011e02387048def1b0437b44818d86120241dc6c51f3d01460068050866b004c19a4661801e19820b1c14702c520d635f8834902b0c74803480b862e3ee23e1c3e91f751dae00587c28e7309cc78b4073829e01ca092c14b02490cce18b83328247052c09141278296049a1bfc31b06fd171e36385c6866f0c5c19b440d863a1032205c31d0815102618e840886630c5c198434986320d221a3c319068d103e18e840e88230c7420840df829a037a1bec31b06f90e0618d83808c971b1432546b58d821ad2324c6c50c91191e36286468d671b0435946b18d821ac2357c6c10d5d1a663618698812f13bc04b418f831e0bd43b588010e711dc617a852b1f561dc23b3c76705e91f7e17a87730ee11f5e00b8c248f8b04d402f434b86320f341a547a58a963cfc3e487c50f621fcc3d2880b11120ff23e3c4550e9f128c32dc379080f2c541fe43d98a963c1c3eb412987b2196c1ec831d1ec604a2189c57311b104a609483d9063a01f4003876903be250c0638312825328bc4b883d90e9e101c18e8a1d060e0bfc14d81af00fa0c34094831111e63f82203c2ff061a09643a783d9063a0c1c3e384c1053606c402d840720060342203c31d080e153a3e3c74f07b20c7409486c70d8a0e0403e883e8e9f1514517853307a20f6418e853b061a0bfc12c874f099a27743e3474f85fe0c3412c8545145e14cc1e883d9063a1d3c03f87c68e9f1514517853307a21d3c3ef82ff060e0a6c41d895b04962d4c40a8b4090772f3c5d18815875a20f23efc01b16711d3e17f830d04b228bc5a58bc5149e2d94393888104fe1d3a3e3c9e5000d1d3e7b08bc287b31b0c360853b0a661d3c3e385cf07b219ec14c8f6c8f8f1f7c18d874f02521f1c3908a0b0636211c1c047df8f8e1d3c32689448f8f150429984730e9e28bc2a2830d05fe09643e38b8b16b22e4c59e824b02e2022450783d112d227bc2c9860712c91f1e3a782ff061a09642a0853308e625440b889ce8e9f1d3c4ac87de8e9f20545ca8a2f171615cc5c387df167a20ec18d8719171e152c3e387d90e9e1f243d887a5149a28e449a807b09323dfc521483b8fbe20545ca8b87145e151429d853307a22e0c26384a3145e2e2c5ca88f10d8e1b0441d88450b262102478ca2f17162cf45ac85730e322e3c2a587c50f8e1fcc3ec880b0e9e293441e893513b62bdc2c982870cd11f7e2a0853308e623c44b188f1102a2e545178b8b17261a745c386c10a8a14ec29983d11706131c2518a4503be1f7a478c815145e25c240ac81512b204a47f08311061a3c240cf43138626151418881ad11e20172479ca2d033d222e22988ee8fc30f7c29587b90fc61f8441a48478d8e1b142a2854107323fa240ac5410a6611cc40a831b1286211c17f830d04b2150429984730a760c1c4a884cb0536222c00d8a0c907f001c2b485450a8228ea40aca2f0a8a14cc18382ff07a220545028720902b14ec29984c70a8a28bc1e8854108e625f442382ff061a09644c28815075a2e8c4aa8b5c902b15042998473107a25447ec46db863a153a2ccc27f0b1f06cc0d741558b32163c049412982aa04a459e81df02f606043b4824316b21c840d6827f036608643a787d90e563c240ab8b1e82531b14360883f0252174478a4129907e055436286c30d8204a42e783d90cf618ac314827f0932090c229825716723da45a24129907e25640944383863625ac1c141298db60c6c41f8155145e2d2c5188b5316722d142b9813500f6001c4c78453102a285c094854b01fe1f2424c88f2902b1b14360862b048620524c7c07b0d8a1b043178a430486263a36dc83f0db6256612b87688db714ec29984c70a8a28bc1e881550d8e1b145a58b4716a62d145a084a3075a28fc52085550db6256241fc6c30d82271c4e8883f0ba6286241fc9d1107e055418382ff14ae2d4a505c6790a9d27464e3831b0a8214cc23989d11286077c0d88a0b0cf20e043b481ad02f60c441868a550182277c02e4a0b9ed6271a4a1c1df128606c24e8c155139f006454449c7907e055451785450a660f444e889c7063a0c1c17f89cf147a3d8c14d49c782aa20fc4e889458a8a28bc29983d10d861b04189853b0622077c3b4806500c2273c06084c9138e19ec0d6854d1289271e2a2853307a22e9c7ea85330a7613242a08473174e2edc50589c7162527462a28a2f0a660f4436186c10a820c3417f8b4b16a22d045a98575075a09644b484730ba619ec24c8f2092d3274436286c112d120fe18382ff0c9a20fc52c8a2314ae05542a2854106220c345a38b510d3a3c240d08a5111b9288e52c883f063a055451785450a660f445128a23147b077c3b48065018228f2511c155107e)) (q (ReplayFast.packedGroup 6 0x18be5a98017154517764f9804b02521b1c36286c30bba114c23884671ff626044bf89830b2626544bc8b7b068621cc4ea89768bbb04a44f986c30d8e160418c86c50d8214ec2998311061a1774317834916f22f3c5a8832b073221cc54f81a3177a061c08984cd126d3fee4f9804b0d861b1c2c081290a7614cc229847108ce2b4c7f7869d132a2de41cc8ba3098e128c4cc4fef96a62f3c1258b6a932b012c56989f30d861b1c2c0853b0a661a743288b790732131c1fe8feb13293fb61bd84c69fd73de40af49d58aa62efa4bdc9d50b2a25ea7f3c4711f853f7e2388348949f0f047e149f38d861b1c2c08a4f073e27cc0944f7d8c4e119c2ea49f3878227cc03049978486265a569cbb30d3a2eda54bc5751395293e18f87778d861b1c2c085450a760ea40e485828da315142a08311061a3fd40cf8fe106da1b443bb49df8486275e09a80c88eef2efc34e8bbc82bf16342a5404b817604a436186c70b02160c0258b9d1f262dcc4ef815f02da2d940d98385061a0bfc54b8bc304b21ddc5d585cd17821b1c3618583036621047848b288eef2dcc36286c30eee104c20d841d17822b4c30182350436293a3bbc3f516e60c9c3bb877b178a1e8c2e589d682bf2d941c28b4b02f6057c5e18a978ffa173c2e48bab178a2f0420d877682bf2d940d983850d8a1b0c0af8bc10b9617345e28bab0eee104c301821b02ba293e41f8b288eef0c9c3bf877b0ea61e8c10c886707f5057e0c081b3070a0c643bb8bab1f9a01f4233837b0816001c209815f1652088c7f3477783022d2c20d832710821ddc59487bf13e22a5c5dc83551e15277e05d8129048605fc5a582430d8a1b04527899788e218ba49ec6c50d861b044cd89971332194c7be404b86de3f7c02580bb127a2d2a025c12902f605fc36386c30b06160418c89df1fd63fb4025805d0182001a7f6c12906de1b1c36185810a8a14ec188830d075228647f44feb82521b1c3628311061a0d0c2b48fe99e1206927efc1290d8e1b0c2c185811f863f7c0bf89df1fcb031c0314fdf82520d1c36186c70b0215141888fe51fbe0e9c03980609fcb1b1c36185830b02151429d8311061a3f8443983a9039e067a4cec59d0d8e1b14360899d0b26268a7eec39f06fd3f6e1a78ab08b5716ac35a4fd984e219227eac4e909993f4600983329f9709e406f4fc58ba6130c03f840e9f7b398c00c8c3e9f7718d42ad4fb980ca3ed602f8faf840201ca7d5c01718ad3ea66bf8f9f802e30227b6c3ad06e93d7e09e80649eb30d341a44f479b0200646024f439c763cde00c8c309e6b006c5a24f3384ce3eda52cc24314b13c9e2098499081d3c66121817c9e2f005c6364f15898601fc52e4f11863a3f2a787c01718dd2f7e00b8bde83fb0ae40fe831495ff2bfc57e83149e1718d42af4f07802e311a5cac24b02e92e4e20d85e6971f092c10a4b8b88e6032a5c4c41b1a25047608e823a970f006461e4b83803230ca5b4c01718952d6600b8c68968b005c6054b3d832e05ea59cc4a51e1a152c3658f7912b52c7e40387ce960f114c7e14b03862e004c0894afb89320fea57bc45307f12bce1fc8aeb869a2b8e2298348908f211c1bc4adb88ce3f341a483e315b52b7e3be832695b70d2452e836109712b5e1dc8a3c8def1a0433e82df0ded2b461388646959b09fc7b04ac980363842562c46706912a6e00b8c2895130eac7e64a8381863f0a53fc0790862103a400c34d100129ce72e8a6d803230e2535ca5f081d12e625684b90a9129a603c840e94cf00341994a658866103452fc001066d29762e9841080e301c40274a5b833609440be4a598436085250bc35f14320d1c1d589cb08a60e1450b833094af2c541fd4a559c2a00646144a51883e0fe24a2c4a51289293658a8378948b12947bb4a439b2627bc6db4a41802e307a51fc2690ee128f61ad834694770d7c1a34a39803631b2518c18302ad28b600c8bd686830eb41a04a258e460bd24b2c3ab12c9288e00b8c2094330d7c1a44a1788261fca507cde50032306a506cc31044630fa505c48b0c8d281618b854e93df088c10a49e5803636d24e9c243030205f24e8c6350bc91fce3f9854a939f1d4410a4985894a3ca2148c2911309271e1d589ca931f089410a4985852e0c52118c23102d525f6335854e92e31aac2d641db83b625ae0c9817a92d31ee43a443a5874a0cda4b2c69b0b692006400834692c706240ab495b8f9e0de4403c453100d2556252834706920eac229894586f22c543e749439ef21cb2479c1eb02f523c61e6834691b3088441f4889883e08947b3484787560d1a349c5cb0d261a02422c41d0fc52106111883f9ea2085241ec3171f7d208e20d83f8902f0d341a3480980260cda403c3ab1f8520061d583748fe73de41fc47eb802605aa3f4cb1506ed1f8e7c483f88fb312941bc47cf894a0ff23e6c5bb11821ed23dec1431f511c261ee8708812b051404a471f82861c7a200c6bb08011ec618e8fb48df311fc37c47ab8286274a131c6bb04c51dce35e87aa8ecb1b147e246a38d8a3d6231ec6bd0c7918ee35e863a822b050c08a41178286045a350c6b90d411a2635c86a2828f1aec344406f828e01ba035c14700d516fe35f85be81b3051406c40d5828a035206bc14501ad1a2e35d868a8d1f1aec34746878d761a1a346c6bb0d19) (q (ReplayFast.packedGroup 6 0x153c2c181a70bba131c20283488b3b3e6443386c30d821672307c64d011200b436186c10a7614cc802854f034e173426385dd10ce16722eec6c30d8227d45148653144d16764fd865113f102260948f091f2617742ce8b7301122dec2b98b1b0d8e1b0c3e5872f0b0606cc0ab81811fc22dc44b18a8c82ab18d430740898bba05544ec8f4d01123e4c58d86c70d86160c0d986cd16a905560448f930bba2c6c2ce8b730bae1b1c360830d060e05547e3847909320dec25f823916aa3f0c5b7822308a60ff44d98feb13691c9e23384108c4f15cc2a545dd9e12022431385dd0d8e1b0c2c181b30b020e14393873906460c9c1a6841b068e2edc1bd84788e731ce404486c30d8e16041c285830366177431387270efe1dec39787a302b6055c11181811fc221245b0841b0ffd21265df896315451ffe57d84788e73022436186c70b020e142c181b30bba189c18383110e4e0c3417f8b231666106c23c832706f61dec7e187a315ed1c9e2b9854b13b21df47a6832708362c8c3668b608c4f177436386c30b0606cc2c0838501120c6c784854f0ba6119c1a4834d0c4e15cc5584627966a2dac1118fd70645177636386c30b0606cc2c08385011200b42ce831b0bba3c2459481a70a9e174c5e28b650446056c3968f4d0efa27641918941102d17762ce86c30d8e16041c280891756106c193877b0f4616745d583f908a6293a2cec6c70d820efc2d6408981121674016862702520efc5e085730756074478689c906262f1c2ee86d1869a3f7a2eec0890b3a189c09483bf178215cc2a5877d0d8e1b0c2ee85808c4f02242ce86cf178215cc7c98b7706fe04a41c286268c5f06040d981568c4f0d1c1a68ab08b3b167436186c70b020e7c7b585cd0c9a151429d85330622278c265813500e6017a2cec3c1025102262ce831b1f7e3dac2e48f93005a0c3417f81291e120f043678bc503be09647f786d1011116762ce8bca8bbb3e4c5bb83850645167609484791f8e0dec1a3834d0b3911e601686c70d863e6423c459d82523e4c5bb837f13c63f0c1c28499097e114c1918baf1ee61dea2cdc41b0fe500b601680a9025116560e481ac8b230e2c4e5438384ce1dba020c0fd008201720b8c775064903ce575855e8177128c1fe40a3894623ba025c6110fea3d52016c129009621cc36186c7005a05ec2c18311061a03ca049cf490429012e016817b030205fc121817113e61b1c36185830366070c58d81b102ae09fc3958b551e7a088c109402d93e61b1c36185830b0204a42a2853b060e0bfc0168b3b03920ea442483c103620e0c14d402d8d861b1c2c08399009600b42ce83850176024c2e7816f0146272c5a0416f8aea1c9c5d340a3825221cc36186c70b020e6405186c70d86160c0d981c313b23cb47fb8b2081271b0c3638581025221cc1cc8171009600b42ce83850d8a0c3417f8259012616542cd85dd02de2d745a08b9b049618d44f4416f809604a436186c70b020e140168171073221cc049859d0b36272a051c6c30d8e1604025802d0b3a1ffa049c30d05fe09642ce8093014602242c8816f0bbb272c5d1416f8c6a152c7aa865d1e5e1fd43df860f08a60d241a6855f02de0dd45a0417193e6012c094862702e2177443987388bbb17242ee862f16f11ce6094862702e23fd42e485cd0b9600b402586c70d86160c2c08399074e027c29d8533098e2b4c39c85950d8e0c441868fef0d3a2d445d1816f094625740e181a08e73165416886c70d8627ac4f084ff09b219443438ba7102612948008b13026204d44864171809627cc094873910e605c239cc6c70d86160c2ee893a82e304a40bd817f0d8e1b0c2c185810d8a05c2313c6c30d8e16044f98b7707322e84025802d0b3a0e1454b41719eba21cc18c834902e20314197800682e30c441868335034900b6016812910e605c40bd85df86220c347f4402d825205c40bf824302f627cc02586c70d86160c0d985810d8a150429d802d0bba2ddc3138b790d3a25d45bd89a10ba6111c39c89890bbe25ca313cb770d86150429d87fd0b9e189c5b7844716f62d547e1894906f624f4328899107ee262a4bac5dd16ee18d45b889f116aa210458d45dd8b9617245bd869d16f100b6094817102f627cc36386c30b061b14360802d134617745bb893b8392027a2eec5d70bb61ce44ba417193e61b0c363858102521b1436085410a76177401689a302e225e43fe85c912ee04a4360853b0a660e6443984c713362d9c43986c50d82268c0498311061a24ea4bcc6c50d8217744d1809313e604a4188830d12f22de4439893b177925e636286c10bba268c04989f302520c44186862f10e6028c49dc555034624ea4bbcb77088e2632317cb3b061a0bfc12c89ed16a905c62ee89f3061a0bfc2e7817104b22cec5aa89ed16f117764f9804b0d8e1b1436185410a760c3417f85dd0b96174c2e7825902e22cec5aa8b79088e2ddc125897b130217644c141718d861b1c2c0812910e60e642e785cb00960e143178171169d18be0b88b51168e18bc5a0417182e224de14c81b08c5f15d431a899d139517764f98129061a0bfc2ee8ff51efa09643fe8fc3069218bc49b8b5516ee0f044a4cb6f0a7614cc5b684c7094624f249bc6c30d8e160409483190a7614cc18382ff07320cac2638113053625244c386531331) (ReplayFast.packedGroup 6 0x27ae0e18584933306b40d78873133127a628786770d61278616e82d50361277600989b093b70b7c35849d580260cdc1c08fd1091a143427483e30629273603d8d7c938f0dfc4f183471f8615262858548937b01d439a49b987160c8a4d1c1c30b11266600581c102a626644d1816a936b128c1fd49b383a206b24d8c1af035a059c0b589a1056226c24d1c2b1134526c616b89a383fe08fa27cc4f9071926860b5827302cd26761fd873f13a1266e1aa832293330704005815304e605aa4cbc3ef0b8d265608f8056932313c418a498d88e203324c5c5170d6516ae28b85aa93130d3c192498383be04924c0c1b1056606b24bfc1d5041a05ea2a4c4890a9124364868fd892f7071c4bcc28f035d04960bd8979036103e60e48a4700aa014c15a80f9001204924bcc1ad05aa09b44ba4977836206b44bac205056608fa334c4a90cd125ce1fd87030f4d259e0a789618292257e0ef805c92bb1e9c1fc448180260af42bc8481066d255e00c801b186d254e1f285a90406171a4a4c3eb0b8d251e0f0817e9283121c49fc513062924f63528628927712fc1c0420180e608040d6492195a2243630d854e91fb188456848fb89161922477c07d08d2174420646a384f61a8a46ecfa70369235e1cc837e8077007c01d427d892e09f406f48c7841e01ca447c00901551c8e46380d482631c8c098488583c21652440c3a714cd21ce0d682d7035d219e2e085b0909713ac278840e83fb17042c24021804207f22dec02115b512e601084b8852300841484549804216f20c6c02103190c560108548847f008418a423d847e0c0411e48498b8e080c40bc1bd03591ffe01081ad02f605fc0de826d06291ff601685e28ff7104c7bb44df89be24c23e0c0e511ad1dde2f383fb0e7f3de43f6473992860fea39bc753042d1b3e4e683248d8f12647bf46c5883e3dda361c41f044a26e2360c2250125195612184531111184e470892701c627fa307c23b02d5177e44788fd01ce23ea2eec3ff0991167614c81ae8aaf1efc3f8855f13a6184a2a2cf0d0a961b2c2a0cf7906f20eac7bf8fc28a77114c39b8fc28a6711c412c44df942a038c4764479894a0fea202c41b06490c4679e8214861b086c004811900ee02ca183c69d12710bfe26083808553194449041ef86da0d220d0c77d0649062e2ae87bf0cb905be22a87f282a707040058166825307445ca40f78c0a1a8204fc223012502260088332805b1ee44ec40218d8e1b0c016808900420d3404f8153173603dc5d38583034e177c46e818b12ae194c3e040f782520c642a7808902a611e407b8ba316ba3c24590809f17360084362830d060e172c5d082390c6a088c2ef89bd127d054e0948153079a04a40a98fc7070a271c0d08129005a022418c86c70d8615d42bb8583178a069c0e482a902de044a0d0c02d03be06842ba8577178a2d2c7e785dc834304a40a983ab0b39062e1a686c50d8622142ab855312cd054e40b8020813f00841a684de8043062c0108873025100f611381588043027c0c581a10e7e2ea40448b9b062e3c247e39005107a2c941c283a703662efc556860f0aee128c20283771526086c3c48f451e9a00f401081528343027c5dd8089013e2e6c36386c31e12160c59281b303de1b3c5dc857513ee06820f7c09f1e122c947e386c70d86160c0d98385075607bc3c48f4d034107be0448b9b06ea0dcc2bb849908f22efa0d0c15b04462d8a0c5c0890eed027e0d085410112027c07b847902523c242a886c70d8a1b0c36085830366177c0c58b6b166a088c4cb883e83431504044809f01ee11e409483191e121544188830d0a9e17245e581a5031503de09487fd0a7614cc263884b0991027e04f82ff07ea022429d85331f8e11e42ee83a709920a64094853b07ea022429984c901ee05be094802d0a760c1c00081ef00220d1c1c6805b01f903de18c8112813f28bc04f80f703422f2a07bc089013e2f140b780f70a8a14ec0948f09200a3f1c59a81b303920e141d489cb1f220eac10d8405068d0bfe04f8655176e0bfc5e586db8b9a1b6a17fc09f0caa06867848b35179e18d42a886c506220c3417f873916a63fbc0d08259030a251a39cc1df005919562a886c506220c341838f65176619545d786351e122c8c11c8b6104462a440d28189127d195601686c30d82172c80281a70cf903de04480f7013e2e9c32a8f65172d19561fa85dd8112151429d85331f8e11e41d484c90aab0a6452340f7813e02245d38ba30d8e1b14361830d060e0c5c2c08fbf174218d42a082a901c22d740948f0904722c8411189b101ee0cac7d645418d8e1b0c2c181a70059101636286c31f8e0ca4301418b8aaa062a04fc4050aa215142a08129013e3eb41b681ef86563f1a0c5c18b10ce258204fc02d0d8e1b0c7cc80890c9a277478481290aa200b4188830d148e3ecc39c8101013e07bc2aa81a11e063c144408bc3173a18243fd85dc8aab1b1c36286c30caa219c3288a1b143e15544a946558d86276c2ee855512be194c4a645dd8d8a1b0c5308653142507be32a80890d3a2e8c58784a913b6164c790409f813e07bc2ee47398252016c54141ef8d82040407a81ef16151b361ec83128bbb1b143608a6310ce28822cec6c70d86402c4e54405825200b436386c30b3a0c643268089005a1b1c361853b0a66))))) (q (q (q (ReplayFast.packedGroup 6 0x4c60a4814b0202057c5ce8b090a860c2c18285470a7a0c3c17e814d00662a147e3813107520c5c58285d30b9e2bb457f8b0d0c8e1b0c2ab88391f62000400880c9156a090c44448398a8605240a5853d029a104c197844b07f201d43d380c901561d4c52c45578a8e14f41d4832b0f86155c0a5814d0f3e0fe420f8fff1569155e1a685568d872bb42a3853d07522c241858149060a0534229845515ea032c50c834900ea2c043e18ab5047618d436141318292052c0808fc715f22a140af8b9d1612150c18583050a7a0c3c17e814d1072153c2e985cf15fe2c340988b3511be249422980cb000201d42258336924b0d341fc879f0aaf155c580835f12662bd22abc6350aad237e209841f1ffa2ad2098c54302be2e740a4814b02023f1c57c88390a9e174c584864d0a7a2bc4223838b14d227f451988df124a0a84280813090732c242a1853d062e0c745788447071629a441c4b058d0225f434145ab8d0219fc2e785aa94d30c2c182830f05fa104c20d842115fe2ad42e98a688cd7160433585ac95f717042a78ff70cd61602542c14902960404573801715091d8e3b1881e8f1707440d8415f8292053c57d814902960404588815f161a2eac58281b103a21b362b986cc82bf06c40f381490296040480181af0386057c57c831b175e05240a5810115e22b842a1830b060a14f418782fd0e32153c58485d115fe111c57682390836088c4db415f8292052c0808b0520062ccc1d58b110ae606c40e883790f163cbc3ea85a302be1682801c2fd0292052c0808b110616053c182830f1f8e2be42518aff00be14d42a386c907a13f1e0a4814b02021c8457389e307823f1a800c5d108d210427fdc7190d613fde2e085ae9feb0f1c4f14fef83f616ea3e6c1fb07be1f3251fc485147d185634e86149fd70e7c1c04fe980522a127f0c63f0ad13f5e31f856a880f101c1bb4fd38496024a098c2c702621d841454fcf89463ca27e3c01b15e924ce00c8a8485530aa432c865312650aa615489189ea3109437d8f50973305241a183bf121e154c5cc48ed91da0f7c0fd877105ea043438680d491db07ec4764fb383f6121413482af1f6623b609682f503f21c344764fb389ce0f7c242852b0df6058c0848094859720dc0a4891902960b4c16580f51efe270a7c9c70d03f2120c7ae4f6d8a860524132826111f2241c2fb86a2979b150c1858149104a207c35086050c8e175c2f98f6c9773150c29a830b05fa18745dc86468d3f0524418814b05860b24485868b9efe03d22b8c1490296038c4188f7f01ea053c42c83df0542150c185813f08fa19245688bc7126219fc2a885d7179a1a2c40d881d11821eec34f85709eff150c29a82fd0c3e2ee45684f7d8d6a1acc7b9c5cf0d013db634589309ebb00ac1ee8f5181b204240374f2d86860daa784c5f711cd3c160a4814b01d2039c32c88a69e07053c0a4885703f6246a5e7c1490296247407288d48f8305240a587c09797053c0a4885707be0f5448d85a5122521b60a4814b029a21b4072887691db058c08480d491d7053c09f814b029a234447688eb10a621c44748283050a1aec13481fb07be1f7c3f385ba925f23ac071892e978f038c273893090f305240a5814d10f2038c4384bc584ba28965128132978711c412b80ce978305240a5865f0ca6137a48fc149029619443e0c7c1123d0e6e1cd8a1e8f2315d414384a9133e1a743c8469389d61a4a5dfc3471f860d342298a2683df2ea40f74bbd8922037a5ddc1df02f52ee67df86b0976f09dc2fb864a840f081c0394bb3887210fc18a4baf87320e025d5c1e703612ea61a483e31f852e9e15c82369747173c3414ba187020f844f14b9d8b961a443404b9b8f7e1ca25cbc3e50b8d12062c284810b112dee21a8ffc96f30244073821696ef00047e9403b807602325b9c3250ef61e8c5b24b718a321ac25b7c41b13a1287618d8a1c96db078c0eb823e874b00341d24b6b8bf609dc3004b67844216660ad8599042d29761ae8fb092830f842e9884b0ba629744a0840e96cb10741fd4b638856116c2054335862e0cd25b0c6ff0e55253e2bb84a307f6253c3334b5d91ae14341c04b5586be15b25a9c27f1ef52d460e883128a670c2c0a482fd029a032429980ca969f114c06543078ae60c1a5a5c41d1f152d1e0a4814d00f6095c0644b418ae63d5259dc1810add2cd62a1853d06620ccc008844a9667053c0a4805e9653053c0a483c100bd2c967a882169647088410b46c98292053403e86c8964318fc2fe4b1b85ca0b9c589c723022d2c3e0d9815a961705240a680c8834306843a84a7b805229ea57dc3ab00bd2bde04283f895b709cc135817c857b0ae415e858895a71c043be808f004a0c92556c3550c6a0c943e8855e9547002c0e7816a8bbb13a428585dc953f129c1fe4a97826a24d403d8a9381fa13bc1c645eb8ad609dc2f5823a952315d47b64a8d83fe080c2b5457183f60f7c2b84a8386320c6c2d283e507a102de134848501ae02dc0364a6784da07fc0bb81a294c7129c1fd4a61891a121c1a44a2f839a072c11f4a298836289e1fc8a219f0e0c923e8c77d0fa1287e1e0837e9437080c4a98997068d27ee1e3837e84ab09540bf49f98e061dfa4f9c17d05ba09ac01049f1835e06c40df81b903ba08fa4ccc1c1133127b64a981c30359) (ReplayFast.packedGroup 6 0x151c18782fd029a20dc48c888310c202e405e810f025a155c35e848502162e7446180f505a614244768a11025e15442e3858b054e28044a989870e3207c43718bc50e8e04c40e9816d04b10a9e09f8101029224640a78861029a220c09685570d7a121408780b90296042c41b8b9d118603d416988ed1422142405e83d5022207d44b7857b09be139c3dd881d0d1d044637187710db20444035410b829a220c0968557090a1af408780b9029e21840a48919106e040409f814b060a14f40858a111f6623b450a82d30d3206de4be80f48217052448c8837020214d40a582fd02160b4c16780f5130e058e2d381178d663c9435a410b829a220c0968557090a1af408780bd0172053c430813f0296151c187812f0aa2171c08587df022e207c4b78035155e01542bc84df09ce1a3a085c14d110604b42ab84850d7a02f405c814f10c2052448c8101027e052c0fa81f112de261c085857d0b4e137c4ff80f509ce1a3c1ed8509070504be35e84010c7a2854402857b0fbe07d44b7412d821e02f405c814f10c2053444181010a860c2c09f82cb025a29d43258551049e28443b2894d00522a62096c1010596043c05e80b9029e21840a688830292246441b813f02962e7446180f50d7204b450881fb11da1f7c290847f103e282434785f3142904b60a4814b020220dc5ce88c3124a03d2087c0bd0172053c430814d1106052448c8837020204fc0a582f104ba09a413081310aae26ac7bf80f50a12043c2fa85f709be2824273847f010a1a3c38f881d006a00dc3dd896f0c260f7c2be8a10821f053444182690aae097409888370a86248205ec14d110620dc2a185d7017a097413481311242155a05ec3050a7a175c0878a150d32053444188370a8602f4040808514123d8c22540bd829e2184097896f03ea02e40a68883020204fc09685270a42121405e85570dae0b2c17a412d860a14f42eb810f142a1a640a78861025e25bc0a68883106e04042a1814902961c244fa812d09ca13843098a0906523d8c223412d829e21840a68883025e25bc39180bc821f053c430812f12de00d40fa814d1106139c0878557090a09a4096808116361eaa096c10f0aae176450485db135605344418269025a053c430812f12de00d40fa85d7017204042a1830b060a14f4120845102a20ca40db89f51f261d0a087c5d7029e2184097896f03ea043c50886bb0172053444181010a860c2c09f864b05961d942b0894d13ea09947c982f4825b175c0a78861025e25bc0fa810f142200d40a688830a860c2c0a589ff00aa04b42ab876514f62532096c14f10c20f6c097896f006a07d42eb80b9029a220c0a489190202150c18583050a7a176c2ec848504d226ac504812d010209042288151063e3e92096c4e70d761eac09687bc825f175c05c814f10c20534441854306160c1408584df09ce045c17781f703f6253450887650afa155c4ff85db090a00dc4d5815d0482020458941178216137c0a78861021e28442be89ff07b600dc08b86d900d5045e0a788610216137c0878a110afa27fc01b80b9029a220c18583050e3604bc39d8081047626aa087c4e70d7602e40a78861029a220c0a48919106e04042a1830b027e052c7d983df0aae192c1658551106a1f943f388c103f21f7c497825d129a04c43518f7f13ea03d424185090f69042e05c814f10c20534441857b0afe28444ff803709ca042c38d81170102043c04189aa821f0c2c182823a8217053c43086d902c502e608082eb05da0aac08782a702160abc4b789ab142a15ec50888e9029e21841ef814d1106150c03780b903f211fc24287e51412155c2df8551176d23a60a78861029a007c44147ad8d1e0f6c1c1424f83f60f7c12747a98296053c42988d1020207d40fd88b10af6237a3b7c579123d1a1e1ed80370ede1e541c740698292052c0808b9d0eaa108c072882f118603d427f86b9029e215c26d886d0bae04fc0a685f30bea02bc48a890308fe02141308068884704043aa886d173a175c0a78149027e052c0a6882b10a22254461850101ea1ae434385f30bea02bc46788b909aa11fc130808700d32b7425484a7158e108c7f587ad0f522a94212876f00d20362343c149029622541698501029e2144436854306161f0448f84d90d0e204c40d882111821a8434486050b1619242a8883511a6158c48488aa8eab2e742eb81010a860c2c0a781490296053407380e9109a20a443488c301ea197c27f82c90eaa229c15181471026206c41088c10d421a24302858b0c92154441a88a30ac624244464755829205340a588690be617d4057889d1126021c56e42298292052c0808b9d105a230c07a88a1058e21e42eb813f05062f0414385f30bea239c45f8261010e3edc3aa822891bf05240a588e901c624b2431c1490296040429a82fd0d6203d42a1830b0c9221e40a785c10ac6158449988df005200bc43149338292052c45680e311f1249638c8924925f00a4132806f021e1f7a492c543061619240a78861029a220c2e08563129a242601488df95422a7434e8a94918714d417e8ffa8aaf04042ab8a1289bf04040a4814b09bd20e62a1830b060a14f40408085010608ec22589a88d87070c0d545578292052c4974131820205240a589c31212039446141018292052c0808131148e2a9a0afc3850fc5)) (q (ReplayFast.packedGroup 6 0x1f7c08582cd0261042e0a4882f029a21dc0a788570a863e4c4878567121903de01b810100c603940a480e7123a20bc0a68877029e215c0a588f7005203dc5ce88c300d203d448f8aa081ef040401b806301ce05340a480e5123a20bc2a1830b0c8e153c30d8619019d02e61ef83dd123615844874063806e04042a1830b029e052c05c84230c96018c07b886d10a2042c1ef83dd11a61584464410b829e052c42888ab005207dc036814f02962144455802903ee09940a488950a020c2c2a1864b0aa204fc29e86f503f21bec3ab87850fca16fc4698561119229bc24183590a56036418f84d50102114446740f78616150c01b84230c961544080814f0292052c182814d01d22134434888d04ca07dc014810b1146158444b8a9909060f7407b873d0322054403686f50eae036404082270482224a07bc14b029e052442683dd01ed042e0a4814d0296040401b80e910d2053c426802903ee0f7c085883480c7040401b80b90616150c211864b0aa2018c3518111029e052c436885111a6043c46441118616150c01b84230c961544080814f0292052c0a680e9109a21a44518897021f07ec1ef88350056042e3f280f783f201b205cc14902962f3c07488a480c700dc2a1830b0296018c46a84230ec9018e01b81010a860c2c0a4814b01d222943aa8764806f04042a1830b029e052c01b882d11a2214c03181f703f622b446f80b90aae1d942b187190c9102e601b80630202052c468814f10a607ec46f80f705de0534438848501ae00dc03187a909be052c0a7885303ea22c408088d103f6237c2be88e109c60f6c17682f30292228409f87070eae099c3d9868d0a0e02e447140f78296053c42981f7115a07c445b814d10e20c2c2a3830f0056236c2b281a303d6171a05ec48504d21d6a05bc97d0d65018e031814b006e2344080814911420b1c0a68871105a04fc182853d016e19341418699118603d435c8509045204b205bc14b006e0534438814f10a6007c03180bd029600dc468814911420b1c0a788530a860c2c09f806d03f2042c05b85570c8e03dc23e8b9d117e29dc14e82f4816f052c0a7803710a602f40a680b710e1042e0a5814f006e214c05e806d03f20534438810b016e155a085c063029600dc468814911420b1c416813f01ee043c17a829d117e0444085410f829600dc416810102921ae40db8a7681ef05340a5803710e220b412e8261118a22fc7bf810a80c702f40a5803711a204040a488a1058e053c429810f0a36018c0b180f503a601b43788147104203da0e9c14d029621c40a7801f10a5051e031814b006e234426f82a30d76052445082c7029a21c42a1830b027e1bcc0fc826705ea051c13485d70c8e155a0b1c0370296137c08781490a36234415186bb11420b1c0a68871105a04fc5e288c51efe04b62ab82691449018e26f8149029600dc0a788d1020214d417e864d0ca602e407a86b303ce018a087c14b006e234426f82a30d7602f40a488a1058e0534438882d020204fc087865301ea02e44718507178a28fc4628f7f0aad02e6326853505fa05240a5810109be00dc468865301ea1ac4359858b105a02e447581118c2e153a087c14b006e234415186bb017a052445082c7029a21c441681010a860c2c09f868d1026207440f88210fbe09741348261118a155c45f8f7f01ea142435087bb0c0a11fc7848646817b052c01b88d102922284163814d10e2053c429882d0202150c09f85290a460f6c1ef83d50c26237c471857d0af2137c45980b90d1a207c3ef826504ba09a445688c50aae158c48640b9820214d40a4814b05fa1934329805581ea169435940378202052405c887901c6043c02a80bd05ce0a1434f8557090a00dc26f8bc704c620643ab80d7020202e40718149029e216443c810f00aa02f41738285006e2f1c26f8263103a3e4c491881b11820b1448082c3121600a447c8a670aa2159441a88de806f040405c887901c6043c02a80bd0292052c16480f5058a2404161890b029e2164150811111be0f7c09685df0afe249c01b81630fca07e40354163829e052442c83df106214d417e8fef025f162c08b412d87be00d40da87431f4e07e43ee806f0b7e00a42a88a6711f104460a488310a6a0bf40b14055829e052408080b901c621640a586bf0d76237c49885790af6249c02a803714e1043e0a78149020202e407188590a6a052c17e81f503e207ec2ef890111be15ec08785a71ef9043e0a78149020202e4071885903f6237c0a581f50bbe15f449380370af6137c33f82a9148e2aca05ec149020202e40718831054221e409f814b060a14f405e851d0a4211ec23f8485090624ac494855712462ee47b680f50fbe2f343268bc10be61a6205ec149020202e4071883110f2052c05e825d04d209844858557120e3dfc07a810b09be2f1c33f8bc104c620744098821021e1414495862110c615c446f410f829e052408080b901c6216409f87bb07be1a8446f860510c5042e2a183050a7a11f42fa8ba30d3102f609f80b905423edc05e87df103e1b8c46086d9029e052408080e310b214d40a582fd022201ac28d8035006e177c309857f0afa137c46f868d1fde1934154858b0d6502f60a78149020202e407188590542052c1ed83df0c26237c2be85df006a237205cc1010616053c0a4813f0296) (ReplayFast.packedGroup 6 0x1eec45185df07b615f444c405580c6040401b802901ce05240a6814b01d221a41348485029e213435e813f0cbe13fc1648055114e1364151868d103a207c3dd87df07b60f7c0fa8899114615f42ef405580520b2401b84ff0cbe018c08080e7029205340a580e910d209a40a7884d0d7a150c09f854700aa135c26a8899113a15e42bf88a30bbe07ec14f824f0fbe15442a98825112e1a2435083290b26181c1b3889b0686227a02ac101006e00a407380e9005613fc0318149029a052c4348269090a1af409f852b084a05240a6814b10d2053c426801f01ad00ae0a5814f029221341ed83df113215e44514029806e05240a5810100522e7401580e5105e230c07a84ff029e215c26d806310da121435e813f00aa1a1c25484a50e1e2ed202ac037020200ac0728149029600a45ce882f118603d427f814f10ae136c031886d04d2121435e891100aa01a42be85df055600d4596808312061be42a785f1122901a60a4814f10ae04fc48d8f0307be03da02ac149029e007c42b402b820200dc436814f0296214400f8149029604040148b9d1056230c07a8037112a14040a788510bae018c4368269090a1af409f802b00aa234c03482ed03ea22bc2be857b11961eb43e04069829604fc0a7885102922254280805511a60b4c05c83db012a1dbc465405583f60f7c05c402b8292052c44a810100522e7441588c301ea0b4c01b814f10a221b403186bd027e136426b84d502221f0446588cf11a615fc2fc81fb115e22e415280bc805300dc080806901ca21b40368101006e00ac03480e50296135c46584d5119e00a4469806300aa21b2036c14b029e007c4284055829e052c42883df03f609a424285430a7a01b437a81f90eae1f9406c88350102154c2288329119100ae0a7814b006e040403480e510a200a446983df03f61404031886d090a1af409f852b0df6007c0364029829e052c01b810100d20394428850100c621b413484850d7a14d40a4813f05fa044401488ab00aa14ac3da87bb0df610943cb881d005622bc0fa806f119615e408587c111661934328877101ea0b3c35985a7116900ae088814f029621444368269090a0c2c182830f0af61f043b988b902ba090404080d9005606942b288c880df053c0a588510a86151c0fa803900de0e44015831f119215941b6410b8222052c2be857911661a343e04055806e040403480e5029600a4455814f10a2018c43682690d7a05241ed83d507ba232c46688c90afa1594457810b03ea03d4169812d012900a6080803701ca04440a7814b10a21404031886d04d2121435e8535029204fc17e810f07b60f5446588cd0af21f04014864d0ca20152014c0e50296053c428813f10da1404088810f07b6232c2bc87c10afa22cc014868d10321d5c06b41118296136426b87c10af2232a087c02903ee02e629586fb00d902560a7814b10a204fc29183db119615f42bc88b30f821f7c40f868c80d3018c080803710da09a42428543029e05240a5853d10ae225426d80b911ee00a403480f5012a04b41ed83df1222246c2be85790bbe19fc155803515661be459683a70a4a2452034c149017223dc0a7885700c600dc080853505fa01a41ed83df1796244448d86b50d6615e47b9406990da05240a78857005207dc0a5889509b620bc13484850d7a04fc182853d1ea2207c29584a100d102e60a4882f029e215c080814b0a8e0c3c05c8f0303ea07c42ef88ff0afa24441ed8095021e169c2e340b9806e05240a5889509b6053c42b8063020221b413484850d7a04fc05c80f509fe045c4878111025a02541ed83df07aa244448d89130afa15e44a985df0f8223fc155868d05a23cca04ac101006e05240a580f5025a13fc44a84db00c621b424286bd027e0c1429e87bb103a098c3e086990d06174c41c8094825b0c1429e864d0d32247a088c149029e215c09f85510aca044208bc02b07ba03de7a8852a817300dc0a4814b112a136c417814f10ae018c080886d04d2121435e813f017203dc2a8810f02231f8448d410f8a6a0bf42e0811681ef0524417814b112a053c42b8543027e151c18780f71236171c085858b1796244c3b6852b0f361bec21283b11eba0ce408740f78a6a04fc17e812f0f9902e60a4882f020200dc43680630a6a0bf428f849f09fa13ec48989170172042c48d80f70292052c44a814f10ae09a42a185470b162e647f787e51f26043e1b5890e8217151c18785a50b8d02e60a484fb122e147c417853505fa154405c85bf1236170407bc6b50c46153a05cc1490942052c44a84db105e0c1429e87dd04ce01a613187c112fa1a62031c0370202150c185814f029204fc0a5814d00c6039426d80e710ae21dc417891d01ee01a4351864b0eca243c2a880b912363c0c24186bf106a1f947c987bb04ba13fc345813080d303dc01b810100c603940a480e7123a20bc26d814b0a8e0c3c2eb8b9d118601a407a87c109fe247c157868f1026208408582e91e061a242b1858b0b8d042e2eb8063020200dc07380e50292247403487c1055e136c347881b1182204c410814b173a20bc46180f5123e13fc07b814f10ae150c185810b05ce1a8430286490aa2158c05c85bf1235042e2eb8063020200dc07380e50292247403487c1055e136c347881f103a052c5ce882f118603d435c80f7027e))) (q (q (ReplayFast.packedGroup 6 0x1f403d8d708f5b01f470347ab852a06c23d4c07b1aed1e1603a8d2e8ee701ec6b5477180f635ba384c7cb01261cbc384476f80fa01d4696476580fa01d4686475b80fa1d6a35cc6b90f951afe03a86be8ec701f46d3475b80ea35323abc41d02e11d5603e807b1b791d1e0a1814501151d1619d83228e0f01d4383473f80ea351a39ec4a50a963c847bc833f0f9d1c8e03a87228e7701d403e8cfc8e4f1d8c14546e381c201fc371472380f633aa38fc4a50fd21c6e20d84788ad715ac7ad470f80ea33ea384c9d30d451c1e03e8d408df70d4463b46f980ea350a37ac07d0dc51bce11288ba8de301ec6c246e380ea01ec67646d980f6367236ac1091175048e09182b5057f0afc0d746bf80f6339235ec41b13110d9e20e83f308021dfc1b38b648343108411281a08d731cbc35146b3898a278a351c22102b11a8600d8a6c8d3f005c630468b8c66157a1f9c72f07e51a260328511099519de1e38bab03ce278c33b85b48d0f0b6c14d442584421092341c7510e5a2d9a33fc20b0c0d197e03d8ce68ca701d403d8ce28ca301d4680464980ea01ec677464780f635a231ec07b1ae518ee069808e8c4701ec6cd462180ea341230dc0751a4518664b381df0249185e03a8d5a8b331cbc3a985988c2701ec6ba460782f605fc12881a48bf337f40c38de08bef15cc2d345f583be16522f9c0751aad17c603a8bf08bbf01d467f45db8032176603a8bfc8b7f01d469245bb86aa06244d345a7850e3d2a2d2cb61011d164e112808e8b1f1d4c408457b928600f2011c023011d15e620e83248ae314b429c83d08ad727e41934567830a062461c45598842279a0a3c001044e051a2abc38515bd154e24384488a5306ec0d745278a1a3f52292c77d1e5e200419145238efa3de4290caf30649147e1aa851e81071dd4041451f83121b3a027c14b029e013a28ec10701dd114624384508a3709fc2c7815a8a0f0dfc282c50d0995140625282c489ff0ae415881ae812f025c02b44fd892a0db227dc2d5047d139633882b70d3102fe06d80bf02fa05fc0ff81a489c31fbc4e844df93c62e8449f41a18342085a26dc6a50cf5135e0a6814b015513560ac831186221caa268c10700ad133e0f08980894309fc0d744238e5e1d4c211447d8446108a23dcf4d1e361ee40ac83250ab21792227c9690bcd11362528376884b1cb43a8842382b2060478c821488031e743d38f4d07e71d4c5b343df9512267a1eec45906910f6e1a88324859b0b341a443d586c20e4622f834887071cb40ac4367893209021acc6330bc90ca62ba82c885eb13a4278838085e7088c36742f1894a2d92177c223171d0bb628785ac85d7002405842e988b61032173c1d10b290b960d989b28593152c3be82cd05910b4625f893b1282278a167c34d02e10b3622987f285970eac7f342c99eb20c92163c44f0a6e1132162ca5706ed0aa620988ee854f01e442a428589463dda141c34f02e1099625185771eed098e13f8f4a84c33d3479e8598849f114c12186330c5909067cb8380846706cc46c4229838a25e2100c287094e3da20fdc4cb005107de11181f083eb1cfc2f241f1850e129c7bd41d3877e271a0dbc52f099506461bf89e3070a12647c541639eee279c0aec499070a0e020a3c0911f92041c0d98056824b04940bf413f93aa0dfa034c3e100d104c61cc8b5c825f081c100412d83aa25aa08bc6bb0da900ae242802a822300442228fb0821f01d45b1410b80fa1c9a080c983128d03de2e7893c81eb139c13140e78a2e2a0a06cc2e316e102f624588fc81730fcc46340b785b627a204ac4951f95011e27a804681070d54192406f8b8215aa036c23302c901a61f1833280c7134429684ce80ab095c0bf403989da1a6201bc2b70cde1a62015c2690c7500a629a814902960bf408080370052039c074805501ea018c015851b0a3e13f444d8039114e0a8c346881b11823df40a5814f029221342c585a51fde228a01cc1490296040402a80f5006e00a407480e7105225f4182853d0071018e0a4814b01ce03a441483050a7a1934782803991861a62015c1490296040402a80f500c600dc01480e7029a03a44348485029e213435e8535027e0bf403482e5058a2244036802b114e1a3440e87bb07be0f54451889b0b4e16ac359402b80c61af408080370052039c0748149029a052c434848500d20b9402a80f500da00ac3a282e9029e21344148535027e0bf403788990072020c2ef4039807206d2037c57f035d01b60a4814b10520c1429e84d909aa229c44e897d0bda1a62034c1490296040402a80f500c600dc01480e7029a03a44348485029e213441486bd0a6a0bf403487e700da177c14f81f50056148c26c84d7114e22642bc88a300de16ea015c81f029204fc0a5852b0d1a00ac453406d8296053c0a4884d027e01b429583db07be22642be88a280db05240a5809480d3018c08080370052039c0a4814d029603a44348269029e213435e813f00da177c034809589b2135c453857f113101a6080814b029200dc01480e9027e018c35e80e7029e21340a6886904d201b42ef805501ea1214414853505fa01a445380838af6228c3e6806f8b1602da036c29f03ea1f7a034c063020200dc01480e7029205340a580e910d209a4242814f109a1af409f82a30d1a1f7c40e81fb03ea) (ReplayFast.packedGroup 6 0xefc4f1837f09320e1444a49d3883611f440049c7836616124e2cb291249270e5a4892493673e6c7c148a58d2222945ce49ab883a0dfc4f18385093226aa4d8c6910c01230e56c89248bdf00142a7831f000217bc49281c300ee230a4d5cf8916c926a63a9892c934f08942b5498b80ea17ba4c4c4a30c2a1fdc1fe48c38a7a151c29a804f035e0ea446189878cde16222f7c31f000a000449281c30bde183a4c1c07b1b0525f603d8d8c92f323dc49281c30cc22ae22f7c54f0a7a151c0b5804f075217bc2c448078f22201c183496f800a01d403d89250386183c7df896b85fa0c1414d81ae92d30884211494d997a39e421084d09287108c42b460f8002183a4a0c221042a1d4c43c460f924a070c182830b0c1d17ae00085c10bd519fe2a1853d088e19fa461c925118614f4265493f89da1602461c92505fa000449281bf118524f659f89251bcd24ce3a98800926315d42b98dc2925b106c400473f87660ef425983148a833cbc2a0452184361a2c2ff41a18836148202ac92d1fbe0d347f383ab00aa01d439f81a1000a153c2e785c91262204c49982210b321e4c3bf899f064a108477549339a8235444cf82230b321e4a498c34d1cfa355477f822108421b3c0c18c88925b3f7c1a6805500f61cfc0d080050dea1bc411087191b9210843678183181d24a61c286850b11243e11189088e7f0684002854f0b9e172448780751fce3f7c1d58929094e07dc4908813138a1cfa494c34d1026054411e831f058e038403189290442107443c89b70e061d4c5bc49278f5e115a0fbc41b03ed243e002854f0b92173c0d0807500f63f7c02a834d124e243c496892f8442166443c492d902624b2487c34d1bba106c111890f0d9d249e6728d8b124e363a496c7230c92128c20d822307f624ae2cc87a69243088420e81f08a77128c29d80a28343001403a807b1fbe0d34490854f0b9e1724495892d050e24bc0d08bad124a38a2497cacb124a1cea496ce2d176a2492495c7b315fa2492490cfdf069a3f9c1d580050a9e173c2e488131241249e20e822510f20c943a9877b042e1e8c3e48b650cb22e4a490c075124e24ac14384a7124210745b281f10f42086c11287110d963e0c4cf8cdf15463882490c921158e249467d49219242194456a8924925724ac7128ba5124924ae4908bc9124a38da494cd4b1242358a493c07b125224ac493877115f22492495c07b00ea194c55a8924925335ec5888924924f10742518b72924b00040e189b0924724841a689549243106c510871a83f70bf429e8305053607ea259c39d09660e0248fc4a51ce5247668b85771a15246e11281f092331a142c1491784fe24560e181ae922700147924911891e1122487c183183116962d2815880ab01d402a42e585ca055a0b1c41d02c5243620e815c921708845dd87690302090c188c3110d45242621187ca8d8f1b1c1be48a780fa229a483c0751aaa172c6a8490380fa01d46a948b18e7e172c458490180ea357a464c8c9112504964e3812511ff0eac5a848fd80f601d467948fb80ea358247cc0751a2d23de03a8d12912b0d1c7e1834d08a622523f3c7e70c5102be09380ae91db01d46a248eb80ea3522474c0751a29238e03d8d9e91c301ec03a8cf091bf01d467a489b894e226a46ec0751a05236e03d8d7891ab3d543fa8614846301d468841bf837e08c2469c07517f5234603d8d86919f01ec6c445eb9156065c18285eb02d1233603d807517d1232e03d8dbe919301d456381011a89231e17e830511870a6c01448c180f635ea45ac5c9116922fe20e8bbe917301ec6d048b780ea349a45ac63f0bfd22ce0e8827f036122c603a8d4a915f18fc31448ad80ea2b2a455cb3d032e05a44f98166914f01d46a748a58cf6228e16d86b4838326640e0804e914318042fd827711f5227e342821b0c012276254889b850e2702441c07500fa34d23b3c68308021c045b28f5b094a13446684761844a385a3aec7490f72274202acfe71106016c02a46d788e20d2a033c7610eba1c3436b876701ae0454033805910b9226603d807d1b8d1e5e20e8bbf075620ba268c001148e072413f82170ea21c043be809109a20c9a385c421044a085c3a887490e021df456987b91eb6023c0488325064e1794086848307ae09a406b838f0f2e1c2a44bc07517e9220e12b847111063f7a44ac3fd1f0e0c8a449c0751a1522461e681e70696030c032488d9686074c73b488382fa02540674879883a200243bc2b10475218e1138861884215ae1c5856a88fb1cbc3a9847c90b310847ad48578aea1f2a428c1890d45213627f8adb046d13461c284d090730f2c1dd831488d711ac1e58fc2906f14942a54835898a3faa384c2210e1120c6252857510563de458f8f20905f12941bc8b1516c920b62ba82cc905715d42a54829898a0e02412c41b100220861118598903f129c7bb467f829a0c140a5830b047202ba0f5c34b079a07ac4a388f30cfe3f923fbcf790fed20667ce83fa90270f04402cb29138d20063d3877f0a411d5e20e8522859b107416687568fd31df47bc815d864e05741fd42cd869a0b323f3c62d05be262a22ec45d06911f9603a8d188fc301f474942f18ef61e8c178465f80ea197a3efc41f07f51f7603a8d1c8f9b01ec6ca464b84e2192a3e0c07b1b211eee03d8d988f67)) (q (ReplayFast.packedGroup 6 0x3841c7841d094e2d943ce8f1b003a0c9c1c285510f421c4408683f507020dfc28684cb09da16242c081c912a600940d8827f1f050076417801d000a0434070838f07ea018c04d8719094e2d943ce87b91e363d3420e8325064e1784241c34d070a120a04dc41d0102129c1fa831f058e08f44db809b0ec237da04dc0811242026c75145e1883a129c08685e1050e248470a89c10fa517862f78e9a8907153c2e0856d0ad216142c081810c6606cc34285e902ae178470b438f924a070c4b5401d86de129c5b2879d1e363d3437e87a10e2203841fa841d021a0c9419389ab070a0e0428684cb09a614f427689250b1206cc0e480251f0600741438f06804b33244908caa803b00740128027011a055c0848caa803b0f5c00e86df0f2a1e0c1c783570212120c046482f894e2d943d08711083a043474f8287124207c47c18e1304362a8c66a482d95ea24946b6481d9582249467c47d397221f4a0dbc4e9036d206e4ec87f31e360cf23fcc01b0c411f4e4928e188f3315dc2b98ea88caf11541d689448c9f3e5c1bf41b7836e112205bca4911ca3d54084838f0f32207407a864f0cae292c05b8a068f2f15dc7aa47659cc215cc733410d87ea04323adc8b90ae6188a3aace490ae6390a3a0c6910b011bd671285731c3d1b5634e86628bdf1bc452245bf926215dc6ec42858ae60a121b9c41d0f4e1dfc3e582ab96ca051e1b88326821b16fc02a85ef021a204c44881471d5a27f475441478de21e5a086c5bf0102015418f80051f7e0b1c3078813000a3efc43c872f0e06020411e864d083a153c0a38df91d56089c01e8fc91eb602440f981b3055604340da81af0e8219bc40d868d1375051e43c872f0e0622fc1d5841d094a1e5c5b285750f421b2c1b983850716224475c8dff028e3332323ce451bc2051c65a45ef80aa17bc40987cc8bdf01542df836f0bde191c37a86d511711bd643c872f117e00142a78fbf0db23f240d981af035a167433785830b5220b46cd45bf80aa16fc40987dc8b7f1bd402a80050b7e3efc50988b68b7f16fc49185750e17224430d46f580aa197a378c5750aee3aea371c1c7051a06ba36ac577059913463d18b40812f3fac1cf81cf012e2a8a1b6c4a50f4e1e4c4ad43239ede2d920eec3f106d9055603a8abc824b00142a786470f7617ac4e6405590261344092815503ba015412588d9036606bc13f82e5030608842cc87cb112200141918c830aea15cc3858eef1f7e3baa191c8990aea1d5202ac155024a088402a84d10b32224477d87cb0aea204c77642338b8215b20aac05509a2077409281550496224419187b31c4e204c70e85750dc5077609281dd044205442688081063e001411985990dea1bc473b807b0f9615d42b98e691cfa3efc2f18e79047a0b1c4a6812308421b5237ac90b024908ce09281dd04421344002858b0b3208cc378888d1cd21bd47df8e7d0e7715dc3e546f5844239e4431894c8467251c0f08243046606b20eec4d10c320772371c0051e7e1b041438e291f7e38b235fc691112919c61cf85888bc707245238feb073e16363388588864727142f741dd968624946f441559c562ec4492412589a225bc39d8055120600142a781250eca22444538155102615d4383415584961bd47b08093050e088c4834125800a13442a7896f0e760154481831f0d7e229c4178707024a15cc48385d70baa25ec0aa8323048605f40bf819b0332077411f867f15950c8e23e877f0446175c002854f108208540d98749035e3d3433c8159070206041c2817d06460d341a480bd0add055623e87f90fde1f4c11188a70eb618d42f186850dc61cac79e8215048605f40c08fbb0abe16341a68ae302a91b8e0ac815b030206cc4ff817a824b20bc38386f50dc619743e587d508fa241c32682871382049424c88c6905f1bd42ba87cb08fa227448346bf915a0402268c6bf125e1342398c07b1b810306040841d063e175c112898f058e08f43a889a50e023de4060809116ca039448244d18d7e13444b78055105e092c00288790ea63d5c4c78731050e204c44889f3106238c47df8e348e630b3400287310f52184c7df8573118120be46d88bf0756204c4488e23105e38ca398c3cd117d0b961728f5704fe06bc0d881b303a2055c3988b9485cb1d2c3a487331e9a0b945ca48ed84da0962391c2e30d691afe35f8a110e4623f441289011136224440988ec920300142a78813116123f600288311426209444886171f7e2402391c005104a19247df88fd142a204c3914a158aee14ea508c0550d7e0014470882511f63efc5088a13102623aa509c5771671284603a8d64941301d46ae491d802e2faa35fc96f0d7d24461d583728d7f1afc409870e8d7f194c41888910bbd134635f892f0d7e18644b789d500f61342439c4a50aea3dda268c41d000a13446f78fbf1be60a1c2538a630f421e743888f1b1f06329c0e48a4710e60a6c34b88c99f2e1622268c41d044a21e426887031eb6329a35fc61912de015435f48958c0217f417a89108d7f237c35f88e9104a23dc4f488950462226c47c48958d7e162c44a88c900ea247459c4a0184861da24dfc573137d27fe50d858293fb15cc16649f993e608942688f5b195927d634b860293e738944f48e2091ab15cc46a49e9800a3efa417c575105d275603d8d66912b) (q (ReplayFast.packedGroup 6 0x30423e841d021a2e045be8e0f044216643d3877f16ca0fe41938325093a126c1eb84770eda1ed43d7878708ae0b94120818306ad030600e847d000a0d9c79280c08bb3020470b82c7047a1bca060c01d08fa04341fa8e19049603044f48e1688fb176423e45db8aea195a2ecc01d13d21c6a2c6c967020111f62f785db0b1a1b6423e8019003a27a42ec86870f2911f622a88930e1e007432680050a9e22c420d847d12b9176e00e85db02a21d522edc01d000a3efc2c6801d000a176c36f86871e4a23aa3adc34f0ce71154513465193c619cc2d645db800a3c9446e458d803a00147df801d0bde1d6c00d84550bb6194420d87e3070a0e043ca81c30b1a06ba3cac97b11be259c0ef8721052a1ffa3adc5db003a1d560028f2511ba01d446146518ca21c6e03a860e8337259c0ef8721177606b414a819b12e9199e34286668bb700740028fbf03e2176c2f746df800a3c9447d46d9803617be2f786de8ce3005c03a8bf28ccf06cc2c445ef821a007400286670ce217bc343c22312561c6a338c0751a65199e00e810d000a07c42f7cfbf0bdd193e03a8d3c884b01d469c4417800a3c9400e43e79cc215d472d41638d22162200ec01d02c604341f3801900f630621f3c07b1b750e3e3f4842482c700741c783e7083a058c13287cc82c7043400e838f0c5e0f9c0b1875b082e006c4e645e9800a153c2e0856d0ad2060401e81570db206cc2f485828c5f01ec6c9408d828602320a2c41d103502360a2808c8c2f107413245e180f635b21c7c6170bc20f9c20e801d00f609941c787708bc30f9c11085e1083a16643d3877f1fe5185e30b83e7135600740b1857300f60f1c1c786128c2f0d9c1f345e187ce007408685e10bbe0d9c26945e1821a128c5b2840109a5177e03d8db08b2f01ec6c044d380f620b21f3c3e7003a134600c88cc882f01ec20b43e7821a007410fc07b00ea33a20f8c41b044616640ae41b788aa0fe205bc5970ab9007605b801c82f30f9c097401d82f2007407081b7071e37ca0bcc179003a07c400e801b11f21074110859906e639cc0aec77f0f4e05720f8c01b1c9106de00d8179803a04340708179071e386a0bcc01d021a05e403a8d3e82f3043475282210b321e9c3bf8373121a3b5a00ec01d016f0384327401d82f202dc00e84a701c206dc20e8b650f3a3c6c192834f00361d543438e40836f02dc3fc801c82f302dc00e84a706461fe205bc005043e17842b9801d0bbe10742538b650f3a3c6c19282870f4e1d4c10c824303e208941a886670e320c9c1eb83850f421c447c187a3010215dc0bc80e1021a0fd418f841718f226ac1c0850d036e132c269853709da13bc23984d108aa02da2efc5e10ae605e410f80e1082e177a0fbc455060d05e6002821f0bc2038449081f70ae6185c38c801d094e105c504845507fa08043ce82431e9a077c0bc862f0359185e20b86168ccf251c64745e1843e0a1c5008f3e843f1e5c2f085d70ce2087c2bb85730f2a24f433383c713551e564bc88de843f1e5c2f08287094e087c20e881e8ce31e5c2f08287094e0384490821f0aee15cc449823103ce2eac1e389811ebe0a6a10fc7a5043e23a2268c4d1071e388c2828cb28bc303842f08671083607c411287950f2f006c00e4795871e237a338c01d0bc2006c070838f1bdd177e1c785de8ccf270c6f645e183ee248400e801b11ed14160e4867089a3001438c421f8b92087c7bb44cf8b9218fc2fd421f88263d5404dcf3d101a085c44f8666803b007408685e1003a0434176821f01360074086800503ee01d45608d3b0e3234f41208794890707843c14417928e133c0f08505036109060c282e4843f007408685e1021a087c20d81f714c61344750421f803a0434176801d094e04341438241082e10542418075158634e469985731056215c7908f290e2a16641e983af071603bc10f87bc8ec30e2c794464f83be26043b04483850e0074253810d07ea0c7c03a8d3b1a7215cc44d8f550f9634f440685990b92199c10d86851129090600e810d14c61e747bc8f1b064e0e1412080751a7220ac69942418136154407083f50c9e0e0428684cb0a7213b442485808137007408685e1048203841c7810d0136106c0fb84831d3d026e00e810d05da090400e809b021a0a1c0028075158234ec69987190aee34f47b08795820234223c1c2550ffd1a1e0f38bab13021a1c7fb4483821a0014531879d1e9a3c6c3dc832709060c92120c01d01c20e3c04d810d000a09047078df7103a38542bb889b0fa61c6470b871f070a0e2c3c18caa84830074070809b094e0434120841b03ee346c74d87991e3e0e141c58cc90f070004523859503920b5c4ca829a84830014086801d0f05026e04d801d04820014086841b0f0701d468d8d3b1a721c6444d8d3c8ec31c843b4850585aa0a6a120ca630f3a3c6c12080e10c9e0fd43b085048c9f298c3ce8f1b0c9d1d8600e839d09da16240d986df14c61e747a68157030200745dd807514c61e9c3a9810d1a363424143817304311b7e08685e180ea2072176c0751a35026e070801d07ea026c1ce85e10b820bb47fa45ef80ea34ea176c37b05da132a2f0c10d0049026e00e810d07ea03841c0837f0a1a132c27685810b82009603a8d36803b129c5b287a301c204341c7801d0f2e3a6c4908e0e803b) (ReplayFast.packedGroup 6 0x10ec22083148f0708140d147818f722e4a3b8c35f03451d663af87588ecf0e2c78f47638922033a3aac49315a1082e10580728e630f8c796472187c21c6e1d484f70b051c3e3878edf095236ca387c4a5094636ea379c3eb07511b7e03e840a81db1294076442f885e191a27dc26b09f51b6620f89731eb51afe3488b9d0cfa143c27484c884ab107c01e8fc91eb602442f381f3055a06d47d180f483d3107c48d412783d20952055c0ab016213d409346bb9122001a22bc1e508ad19ee33d86bb094a129c76446bb9d9a12a4761467b9b5e369c2518da48cc725fc2d7465f8cbe35ec6b884a31add197e7d084a9094e387232bc01302d1194e3298e7d1b0a12a473446538ca6129c2518d828ca7247c6c7461385ea184a1bdc4eb06f6133215fc2bf01f919263248e4f1caa107c68346498c922e2468646498842107473c46478b9a103a31ec3c912e118de2e086238b0a1604160862189e61a6230dc5cd08661032309c48709bd183e27484870a160c522f0c5e11f6117d61c583768bdf1a442fe45eb894615dc33145e984b209c613582710bf9178619b8549081d177e0c084d48bb33ec4199848713210d661ac856e8b7f08d40b4459787821aca020c001008115a61b785be8a3b0c6c7b144e386363c92269c07b0ec506fe00781be89a31734532449b829a052c0568ab88907046407e447d897a278a22bc1d9047d105e348867a871f0e2c66d437383ce165465c4351802e319a178cbf3001e3082163c1c30cc1093e3308d0a838324447e141b786363efa0cbc41b044617941fc824f0429049610a883f0ea206cc3be88c8821b0c6c00340c187820d1a033c5c91641007606081970cbe1074086862f003a001403387bb069e0c943bd87a31e4a06dc47140678182065c32f841d01020434317801d0aa2244c471845507f21e747a68f1b064a0d3403386230bd2006c09240678182065c086862f11c6115403382a10f99065e0e080c1003a065c1638081083a0bc41b9835113d225a41c7875b0c1e18f21c7c2c70182105c178837306a225a400e89e90102183c46d43518382030420b8197058e006c20e88d10eb625f2178c2c7083a065c20b81c100ce0304465875b0e61065e163841d0102105c0e080670182007400281971f7e153c17883730ea60d444b485eb0f52263c121894686a30b1c06080670382105c20e8197000a153c17883730ea61cbc00d8b6712de2752178c0810e6211541fc87a70036260c4b485eb0ee1065e163841d0102105c0e0806701820074002800105e20dcc00d835112d2065c20b81c10182236c1a0861286a3105c0e080c1119e25f41a0c45505410bc6040800500021cc422a83f90f3a1e9c7a6875300362d9c4c181970ee10b1e20b81c100ce030400e800511c211547df864908360fe43d3898b1042194a150c575075a152c3f9878106820c844e541c1821a0304269810d0182087c03385df082e0704150859712d20dca150c221171e1d4c1b94067821a0304033862f0cbe107400e891311c6115451387e306a20e144148c0680cf25bc03341c180f636e2046c5c10ad1019e002801d08ae3c940e0841d0102030432683f5063e0bc41c788db08aa0fe43ce87a70dfa1ee43a98fbf109a02343d482c7044a22245c985e513562114048808f042e090c12282490d76138c31b82a102fe019c145438f838210741c7445788ae0704060836713a9115e00d82f18382030408683670bc10706060810d09a2087a04bc001012d04062d880b900c1030628e810d003a0304080847d0002070422b80050906126c040841d05e2065c193832507160d3c665451d821a0304080847d00362cdc492449b96b62492080c45702010f5e348849c8203126c00e897b07ae040420e801d0182001400d8e3d05e20c9c1b9838507161c0c3978fbf0c8d040606081550fba006c310873d0aea040430d449b818204340008e9b05da129420e849b16c912760e4858889371e843ce87111e360c9c1c2838b1992291c0e4827f0a3a015a22bc96f08ad120e0aa892488fb2d5c492445788ae11f400e897b07af259c1eb447d88fa0304241801b1bc1120e00e85e3083a020406083f5063e0574381801b196a3d6c10d82270482391223ec0c10ff1115e08680c105da1074040801d07ea0c7c6fb815d0bc61c0c6648f5b0436089c1208ea2832f22ac0cb8a5b060a05a47df823a818325bc060435783860b9634885828483172c35f40c1818211f4120841d06ae11541fc879d0dfa21141c2875b08ae0b9400e864d000a27e4439838b090607844428afb195d120e2fa8cb0818311f4120841d06ae115442283850eb6115c17280c1003a00146f38deb10e637b423bc1e715f5115e12082e50182007423e841d06ae115442283f9070a1e843ce83810e221bf424c897b0bc6115c23b8aa907ad11de7c1827f0e41115e6538f5b044a27a46f74357803a090417280c1000a25ec1ab8f25165e0f5e0ef878286af3c946f842e588fa107411082e50b32024404787a70efe0cf457b4241818211f420e801d021a09041ab8b1d1c1e3794439897b090638521abc47d083a0434110876685cb1bfc380872b0ea22d9a120c01d07ea11f420e810d063e0d9c04080e10bc632ac091810913d21762060c01b08fa043406084a516ca005c3ce87a71e9a1d4c5b38c208183)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fa3ffc27b047d1fe614d82d70b291fce2e68437102908361068565132d1fa62b0883a8fc70d947d846438c860c1212ec07510a9035e12e80d68ee30c1420787708fbb2ddc08947d387d20c12022c3ed00891f3615882d7047d1ace2e085ac8b571acc49b84c5053216aa3dec13d026a016c0d8898105351ed624983e306091ebe00d8df68f5339fc0c48dec8f4b30c461f822318351e666148c4f0446323a2fcc5f903060624720479784422fb23c3c46d06091dc62368fc287730ee4182476b874e0cda3a7c74f0442089c75b474f9ab2088c690473f802e1762364c13501f919fe13f8f40803f01e40088435003d195e2868fc28cab13a4213840e81bf032c068849101bd184e09a80ca8c1f3f340858467061e0f542868527175212bc18242bf851a0afa2f0c96f021917662de8c1d185608945f545bd8b7a31441138bee8b7b088c1108bfc8a930f842a3c3630665149e20685270821150e2e68433003d02ae1808273015514f62518f20803f007c2064187830e2ab200fc01f0bc1115e00f84568a6b007c2ec443b803e10ea299c01f0c25137e00f84de89f7007c30744d7803e13ea25cc01f1155126e00f873e888f007c4cc440f803e20e2168c01f05a1101e00f8bb28807007c4f843d1803e28ba19ac01f16d90cbe00f8548862b007c4bb4311803e277209fc01f027d008600f8020861f007c2de430b803e12e2148c01f0521063600f818c860b007c18a423f803e08fa162c41b0589074e00f839906620d7c1ae835b0262074c5d7831509da16042c482fd8412265a12bc3c111ad08ee2bb84a3080d0116022820682cf072c1068166827704ec7dc41fb8aea26120d2c13512a2055606580df84de037a0a7c3170e3105361d6899e8297128c1bb4085800202120a4c00108060cda074c0370b0503962518b4a81c706cc0b140c58aee1d3a027c1c302cd00d611184d48053060c0ac401f806a2a2c00f801916ad007e5948035003e2aac29a814f029214f44af805d018a1b24299800100f6013c2648028803f00d45ad8535029e052c29e814d01c601ec03e815515da2d7c2648109094a214c438801f1515038e0a7814912be14cc06240cf8aea1f62062c535029e05242a38b3300ba079c1e840bd84420c4201ac03500fa0c2c0a482fd029a032c064846912ce0962043c39906650216197840e80a301f479d4035806a01440438799168e03140fd4051810e0144002807b1e4a07ea028c0cf010e02f401a8149029a01440648257010a038c008844681c70c2c182830f05fa2aea042c035019e01440438149029a032412b801b0936021455c40cf806a02f404380e3168e033a071c035017a021c0fd80c5019f006c5a640c58f0e3c92043c0350672259c04340bd806a0ce4062807b01c603145a380350f3205240a6807b0192032c2298243017903160fd8035067227a406280e28053069c01440c583f627a40a4814d0192095c0fd89e90b963dac29a853d099200a413f814d0292032c22980c9048600d43d4801b0f2e3da2043c5430a6a0c2c0a482fd029a11cc12c80ce806b00d4043807b13d207ea043c149029a0324062831b006a1ebc0a4814d0486032c22980bd010d038e2a18535029205345c540c59616090c06287af029205345a78b7f0a6a14f405e8af50992129451a8028818b00d43d78149029a03240658453048602f437081fa817b05240a580fd146e03fa043cfbf03f500d63d7814b029a00d403a8447002202b4042c4d70826086c0a4814d0192032c12184531ecd00d63d785430616053c0a483050a7a112c11d80351582021455a8087017a257c29940bd8616053c0a4830f0002007455f8657017a257c0d1408795aa0c14185823b029e0c3c0a68ab70446038c20d8abf1502021c00080bd159e06940c4885b003e21ea05ec35f1f61021e0a68a8115aa088c0a480c90196090c05e84d503020624567835f0add021656a8149029a01ec29980c901961e941218453017a2b640428ab70446274c10a8abf0e961fc45158acf09aa0d7c59d4085863202141fc841b110e2afa042c14902961e9c3a9821904fe03f201ac03500f61ebc0428b8d12ce14ca042c07b00a305240a680c90caa032a01ac305061608ec29e854308961ebc29a814f029a014457a8b09044a107c42e887d006a2b8459484c9005209fc10b87491e9a3fa40ac4035829e21740a588bb0ed62a9c01a81c312d901463d7814f02960144110822516562e3404281090ed62aba042c22504422cac29e85430896021404384a516522e7a043c14b0a6a14f406288e6810b0c14185823b0a7a150c225853502960c3c0a6841d010e2dd400983350cae1dc40b5808510e2031659484c8810b05340a5814910d21294074886d07ee2e7c0d3886f021a03140bf4051860a0c2c11d853d0a86112c0a7814b029a038c20e841f16ea2a64028886b003e213a028c535029e05240a5853d029a02140848875155e039402884c910fd038e0a4814b1176241407280e31ef5111e2a1853d088e052c0a680ad001e19fa3d7c14f12c21eba0fdc53503f5023e017808e8f5f2a3c00b8b428f5305240a680c90196095c2388b4300362e123d2c149029a2f0a3ccc01b16851e5e59f8b43094a2b9a3cac0030a9d1e1e2a185350292053418c8005063a0324065825708e5136e2e784da8877) (ReplayFast.packedGroup 6 0x21e1cc8087175e0cdc4058777089503d607a871d02291d8e24387628fff08143ff468993f63fd41e384eb11521a22293c4671f9a3d947b58526915f005c62248239cb2128c727402183ae078c01087cd035d07d620d81f51045195e23686568ce7106c33948ad802e2f6a455c817047d1fde41187f7145522960d087ed032d228e2298950913f01fc168489d8342152a44dc41b1035226620e84a51f15205616b8814838b07140d7417784da05da44ac703021200ea449c6010b12104c7cb488f873e27ea025c635009522365d08381073a0c12438c01910e10f161e28304910b006c6b6405380b2014a1eec35d07b922066f98017185d15162bb854488bb0d7422e473f8e7e024a43fc24b01791cde1b682870e6d21f622f83048bbf090c2ef487988a6294201ac24b006921ce12180bc9007005c63147c7830202f22bdc57b0fbd1ea652687de8ebb12943ef47598496061401a472785b20172391c42d035d1bde25583048d1b088c36a46598bfa18042478fd881e718d40798a2a833f1964393868c82ef07fc0bb819e845306c4114833486d318fc7eb856f07de0da236ac18902b11afe35f80e68a23175c28846a782a21ea2349c41f0eb91a062bb8fce834b01ec0d2413b8a6204ea240c4810fd5198e2b986d48cab0c6c38c45098aee1f1a169c2d30a1110c603b84308c1f01dc30740978636025a321c8730629187e2e488ae874b10cc1d2442b80f210aa309c07b0c251876002854e82cf004c0b341d583aa198a1bdc50d06f50c3e03e830e862b13ac18a44e589da139228cc5190e45171e2e588a48b5b01ec065420d91020e9c0e78153041a1612264c96f000d0b0e18b8f84853b004c43c8fd0849b000429a405f8002019402f824d09923eba144c48b0609093629e8fb884230b0c14e8211049a1d64144424d8422093228ac5130a2a16b2284c509026515b624483f106091446436841f08423a4a287c43d01cd09a617d819e805709a401544c987da0cca242c9270ed90b8617082d70cf90ea628a88a285c71a04287867c85731bdc16a825884ef14dc29f83a8841308242e3420f8036368a0dec01b1b65039e2e586910caa17ec13b80e703330ae40de823f052a19f40d882e1004103ee32185c681cf172c34885fb02c6160c1f58fbf06360c64002831d0ada066407d851901ce1a0434983050992125c30940e78332058c7df831b063a03ec17186910b06039c2e585fb0caa09dc158823f0406083c03040fb8d22172c33e841709d6144407d84c88333172c34885fb02c6160c1f58fbf06320c742b680050caa0fac34885cb01a2032c24b81990cfa12141f0419984ee0b7c30f87e91fb206642e086b48adb122c25884170c3a1ada258c4eb0a160c12257c49701a2144418241998d22172c29881990a1e19f41f081bd0b0612162e185c51091066613b852f082e2e7416f86a707c23f6412c85c5033215b21d9c50d09620ecc182402b8056121440180d4889f113c10b4431895e10c420540878732021c246833681130e6446b8131011106863be8f7903411ce62e884108ccf129c4d98a628a931524333873881133ff404483e308751ce639c8fc8812f002c04b800690f70a5411f474587161d144e5404583ce06b4022806090f3013c10689ea8a6b0d7c29a42fd8d220ccc0b182fd0b0121d618e85d10a9d011e18e8047000d1d3e0c4874e90e714bc29b8fec90e3006c60d47a990e21ea461e48718306061464547fd84461ff2437c7d71bd121b668f8d2508363462435c48909160232185c30b060921a61ad83a10661218e1dd835b06890c2e29785310616174c431439387260c1232ac5cb1361105e2e5841682873f9c23885d111de042c32a814290c7118c03e841090bb10cc323485b876628f23bbc131080e0edc46b460f8232223a016c02d13a1152620f82270eed14f61f183f100bd14d61a483470a9214d20a1ca6103de01f4527860e810b10cc2e68331010a3ec20a0c7dd126a0ad41c640ed8286050407643c98aee14f21dcc3c90771214e1a6841b1e45213e18d831918cd213661185751851211e28584cc908b1444265806300b613ac1bf48418256114c068483f88ca104426bc40d1f862ea428684e914c20c121f0c2b109ad0c5628683e106090c260ff830905f60c5229ac5130a6920ee20d8a2904460c94400877b0ea61f2410a860b0bc91d76112875d171d20e63d086cb108d0aee50c8a3b06be144c15d442b88560ba227cc10501fe0ad427c40699fd63f74286839f001a021c0348337091a202c18243bf877e201217bc26b036206bc4f08020847309ac12c82f7047116fe00785be905b070c0278787835e06b40b589a103fe1f3215ec3471f860d743c342bb80220ccc7d883e1087502fe15e816a815b02fc05880ad15b60aec11c473186aa06240ac8b9b0abd040e24c8f1e808f3f14261859d0532011c08145af85322eaa2b8c02d0bc90bae23484671da902be17580ae89cf122439842af84f2067a08ac4e7055e0452216c29b05ae06b21d2c5cd14d50d0e17086b081b308841128d76817310b4198882d0a7214dc1a183a514d6207c2e985d1070215c40f38539068614b42b880d9017201cc2d782fb0d61036602e80d91fed20be00b8c72905b297c2054821935a2d5413d8a0b1431207e1b58330903b12241824815856e)) (q (ReplayFast.packedGroup 6 0x90c00b85270b9a03cc60842e7824a182c17381990ad10b9e09282e71e690c4e11181d108c90b9e305865d0faa005c0cc81f51f9a0eac2c88c1317a60b9c1894625824a189443446358716279a312c37d1e691196109815b04fe06cc0d5437d9f9a1ef41be41f5802e30620ccc31d0a9e18942e682dd11da166a0c3c029181d051e00d8dba824b051c09281871b5a36a46b58d7f030a06646d580351b21061e092814703ea061c6bc8d8d1ba206646ed801b1b7224146cf418783ea04940a38187033211946c58d87083635f4480875b1b0111960c3819908ca1d640c28017182a090c2028aeb0fed03ce0c280f288cb23ec4f240f38cba1efc3f8801701e63052138c0171821061e6b38d73110a0c647df8d770836061c60141f583ea3d946e541f5824a051c232819904e2362c6c3863503ea35f2138c147024a11940cc82708bd30e2c7948f2713cd09c67b288f71b9106662e586910cb209c40cc82b904b207940d6446591f2359a092c14711a23ea40928d8d0c1617a46ed88db04d3006c6dc415f803636da092c7310c1617a413481251afa36040af845505423622134c60b0e6217a41348d8b08ca19ca134c3190c161cc42f484650a9e23a420d826911d6366a134c59b04da09a412c46739b1235f433983828e63359c30585e9110a02a423288e68ce706042cd45e99eca172c34886bf05aa17a20a3c781028e36e400d8d8c828f1e040a38f4683eb088c3988c0482bf11542e0815f1b16088c33981f5069a18cc046415f81ce1a44209815f0b01051e4718885041e051c092c01b1b6e364c20d8124828f0fd42e58fbf01ce1afc13f801b082600741fa860b1b26092c79f82190ea217743be8147106515c62b880e68813088c2044759803636d46db87591b25241e3e5872f003636d46db8f2b1b2523f61118fd291c73d940de478186321e0447188fd1af236346d68dd11b3e24147df8dda920b06141c148fd863223f46c38d671afe35f44808fbf1b15240620d822316de148c3f648fd863223f46d48d6b030a364401a8fbf1b5523f647c88fd030a0c647df89010496135411188dc9203367420d8187180d23f618c8fbf11f7373c4d48d9905de373a47cc0171805238e4718dcb11cb174c26bc467021601f426b48e38f020c644718f631b09238e18c8fbf11c6239447bc8f70496088c26a81851eca371247bcf651b2d239618c8f631b91238e18c8f631ae11e0630586e111a21e046d68ddb11b7236c6eb831911ca153a3c0cfa90c161b8446888e30f0123ae49982ee8f030c642a7878111cd15be41d856f07051e0618c854f0f0223946c447818632153c474841b11d60496125822305de04943a486850f0123ae4728d9a91d323946ea456f830215ba473cd7511cb17045d586750cde3e647fb48e38aea11946d58d6b1afe3d5479e82ef1b21236e20d832888cb0c642a7857511b63d5479e88e31afa362c111846513dd238e2ba8f551e7a237420d89e7070a0e2c47082ef194523860e48987148d237600b8c1491b722746bb48d19eca3614434c017181d1f4600b8c068eab0c6479246259fee189443345a98826039a2b7c34d046502ce03a80b287cb28ec50c851306be05ec5aa856f040616a41f280fb080e0e8c19845218f9627640b8872f0f6e104c29081588c5b172405443838836088c29183828c171864468459b84661d540374571882605ba268c35f1fbd101620287d11e15125e238898d03de125c31644658b36182c2b8446183061ae2204cf0b173605621eec40909a20f7418a8fc288b311942308459086613dc434830491a323446c142cf88260b3a468c017181920fe2e8883e8c57104c24c88d08c533d9427185cf0d2218fc7f086bf00ce15bc2e283e1056209cc31586a9047d123e00c8c02885f12b421740f78d4a03dc24786288b4b08842d243ff87fe154a468c4670dbd0d4e65f8cbb06a63312144c50b05112076285881c919f0eb42c848cd90463932464c4950691231e29884cb1741230e00b8c548c4b145c31248b9882e145c2e3464b943228ec22983ab018917762ee84e9166203422b8c41b0ae118c60e781fc8903070c24046298c52192c318487788ce01f40aa478d987232040c28c248def0f9446b418d886613440c68330878b003402b43b7850e085a01ccf71175e00e42c242c1876e0f1201cc2c1007113ae5cb88d686fb01f43c640b9895602e41be43b586fe0e041da86f682ab0554068443590ee10d403c84eb0a1a3f0245bc07d01bd21de21a80790815102621985cd08111fae3f589a110ed2286005810c89ef173445084f709da0e92042c35f010922a63768f1287270e5c1c9487d830a21fa1d9c37f07660e02258c39d072a12c426f463d83a6216c27d8bae8bcb3ed4454455f94760f54207435386a6156e009882c86a732d46538cc3044622e46638635116e15d46608bd70d1a0624394872b0f7e1f242af855b0bca0d341a985b708260cc465c863d07420e8c43e8348916f1f2c39788b6917322e465a48c1870a1a0245cccc30e761cbc65388b78d1a2f5a458c1c30fd5202e21980e68e73174c50245478742151a081c8ef08d2104c08187388fa7174400f46258c4a276a37bc4b70ded1d3e1ce839506091c763a785bc8acf159c0ac446d868e3f0c23687d28327064c0ca823e83d707ac08ac35f11e1) (ReplayFast.packedGroup 6 0x15fc39141a99776077c30382fb0606081414d81a8818f286429a8a3b001a2eec3b483bb0416031c4af4281974e161a0cbc815030f17042c14125883e00b206cc57501b103ce25185770a963c847bc833f017503661d682a110360fdc79040a38442250a042c4ad14fd00d647985df128d00ae1dc846c8053186430580350052021401580a3029e363c6c584a30aee1b143408ce5070a00443fd833680c73ddc20980d88057182c01480851b1e15dc6b380351afe00ac03184a301e635fc2bb85c90c5a36041a7852103123012031cd851afe363c0a18d810c1615dc1548282805700a46bf860b010a363c2bb803501460fd42518063005603ce7ca8d8a8057359c6bf8d8701e618fc6c784a30aee1c646be81250056057e1f987ca8057361c31f88430c0a3394015882701ba0abc1b44125951a205a079cd8f0c5a362c20d84a30aee26d43ce88531071028e0148d8510ea00d2042c0350b9e281405180291ace021401a85cf1afe03cc6c581251b021af43bf877b0ea61e8c3e481971af904966c58d7f0836359c2e78d7d044611ec3a4879d114903ce6bf862d1b020d3c30580e70d22104c192877b0efa1e8c41583fb024a3622051c02902bd02160148d87006a173c04285cf0c16057c0518d8b0836153c18c8d8101e6206a051c60b014603ce07985751b11057e7b28d84810b28146bf402982be182c01480850502061c04280350c16005c2048c188627173c502420f875a0f22014c029062e1c6401a41f593ee1a320dec72f10ad063e21988ee82bf00a401a84d11e69051e03a82c2805300d43058085030e00a40a3815f1ad636bc6d48d911b5615dc4ec8f4d0d1a30220afc60b02be06f42048da11ba624146ee4147810a00a401a860b0b92051c6b58daf1b5215dc0c289d90f6e083c36b8fdf06260d343454147806a17240c380850052182c0c781470aee10244f2818504ca1a041908520831f0fd43058d7b0cbe35a42bb8f771eaa152c2098f2f013617d413f8a47193d057e1fa860b1af6197c0c78d76805302140c380350c16057c6b58daf0aee36440fa8dab04461f2c3978029181107d61be8dae82bf02140c380350c160f740fa84350c16128c2bb815e886b182c204c2cb07910f760a3837d8aee152c7868f791296099405d841308a6133c30f86850d3617aa0a3c62d028d0c4e7f384710fcd057e7ca815e859f088410a4187810a00d40c3860a85030a040dec1470aee241a0c3c18710ea06f20c3c3190e3202a42e88d971ae237346e48577044627647a681868503123c6b64085810a00d2092c49909b503ce35281e71fed028e07382cf0c5102162e780a91e6900d63058035014636140428d8f0ca636342bb8f550f4615141be8d8081b33ce419b4085806a3d1c01a8c05006a03cc6c6883d1b1602146c38d670312182c6be868d0e521cbc3df88571e1636241a688f0814700d40428d6701e61ce47a381251b1630143058d871b1e1cec397868d1af9021601a8c05006a3634079860b01b236140428d8f0aee192c0518d80810b021418b8fbf1b1604546c4857506be3d543d182bb069221e467240d9806a0214079835f1589021600c8d80806b102401a80f311f202141fa80d90baa281206cc60b01b2182c00b8c111832301c0c2857709463ddc35c841317d223047fe40d988ca0d7c08881f5002e301c5f48221171e1d447bc8280810b23e401a80f30c160214189860b01b2005c1ee857718310f7600b87cb0ea60f7400d8a4287bb092c60340d98c1603641bdcb7b062e119c21a8fcc810b21a401a80f311f2021403e8268810b182c0428f34862737346e48d970aee23f2042c0850576036606c8577002e301c60a8be904961b0206ccda1183233cc12580d903061352042c86906be10cc0428a3b06f60cc2138c3ad0a1109a6219861b10ba13dc4234035881203cc47c8269107a09c40c288dd006a1f42134c40901e623e430583171f7e3cd41af88dd002e301c12580350446060404982330aea304a092c45907b903ce7d481250c1603cc1898d8d04d2377c2518577003a3d542a587a31e5e2d942fa8cf105ce3292204c017182d0c4e09280f30c160c4c6c78577081214ec6c044d787920eac58380ba86270494079860b062611960a38b45081315dc051437d88aa02ea189c12501e6182c0fa85770946152c79785f51eaa1e8c5b2801d002e0c4a140c28106910c4e5f48bd305cf00247d642ad87161492140c453017506661e681e710cd028e22a80a2831f15dc7ca40f3824a03cc6bc8dcb1bbe363418e860b0aee153c2e687cb1bb6367c39782230052305a079c1250c1603cc6c78d85031e361c7a3873b0e5e359c6be84d70b9a362c3468c04831f03cc6c281250c16359c0c782811b02363c2bb865d0faa1cec3a9872f04860c740cc854f1b12173434e83ad1b1635f418985a28503359c6c7860b0aee1cec32e872f0ea61f54121831d1b1e06642a78d890b9a362c6be82231f9a23fc232418f81e636140928d670aa20c746c7860b0aee2ba4572854f0b9a362c6be822306fa36044ec873b1e9a1d4c0ad81b3031e1284109418f844615dc4ec8f4d02b605640f98f55101a09141248019031e0ab414087fd0c121992079c62510d2049447c82e70c163cd403e80f30aee374c0c28da10a4e119c2e683491bba0d3420440f380fa))) (q (q (ReplayFast.packedGroup 6 0x18be2ba87fb13b20e147a6803d02ae038c628445f9e0e117c31f819903ba005c62283dd17b2313c173857517de10747bb85550c5d1dae0cc876a88bf0f740cc81dd002e31246228c4f07161fea0eec1e706960f34478845f03ba01823fdc57503f63ca401484990fcb0a6449a47d1889a00a23e0c01717b11eae3888f8e8f3b104c20f80e71d8d1dae00b8c4c8dfb06641ee868b802e31da338cf770c5f129401445f187ba0d422efc01717e10bbe59c80288333006c2f881990bbe0bbc3178005049a1bf4338868a8dfb079c5d58f651f7e06b413f876b1db519c61268883044215d403e824d000a3c947e98edc8c8b34d402a8d2c8c5f17c40cc85df05de19c411087ab0c5e005c322462f8c5e3af44728eca8c8b17c42ef81990c8a3d94634468b80fa3b62338c76f110619167b280548be3006c2ef8199000a0bbc1ee85f1049a19c43ae86450ff63c5a322c4a501c215d436280170c8a31ba338c5f10332093433845f18bbe0664177801d0c5e005c2f8833f18bd18be00288910f3917c600e85f08bbf177c7b28b688bbf0664177801b003a177c317824d0f81177e2ef824d1e0d177e00e8e910d161f92177c19907ba177c177824d00361bf2177c5df00360bba3aec07b00511bf603e8ed085df01f417745df803600743ac824d06a10bbe2ef8ec28333006c44282c305de1d740cc86fd05322eac0238843002e1f42421c6fd05de1d740cc859d03660a645d58555002e227411188a51086317a452c22308363f8c0ac838b0aea2f8244ecc6118de2f8c647888987161afe2ba883685df006c44282c307ba1afc3ae83dd002e31ec62c8c67109e106c79285230ea20bba3aec1991112221237ec01b110a0b0c0cc859d03660a645d5804707ba3c1c3148b690eba27647a68a310dfa3112444c93703c60a645d58691095a0b841178066910b214c0cc487980362d62436c41b17f921a600b8c7490a70a642aa88478dc62a5a421c1bd02b51d762ba875c908321b4288841d1d6120e608980a70fb920ce00d8350904f1c1440bc7dd09ea05022afc70506be0c5c09a855f096a13e43ee84f50661179609a85e48fbf04d424146fd86323efc44e8c5089e313c422446738aea233a187c25d17c1066600d87df061e1f7c37e867303320c647df80170ffb312c3e8cc830fa232123efcf650fbd1fee0f38bab1f7e06b413f81b3002e1fde6238f5318dd1f9e6238c6d18de1f462ba87d08fbf19cc5ac47d1844605623cec1e717563efc0d6827f1d7e1dae0d98f5288b306cc22c46fd8ce60f7435fc351002e0c3c63a46738ce60f7401486bf0ed61f4400d8017062e193479282c30bb21f7c3ce87a70dfa3d343dc8753171e325412a8bfe8fbf12943e78453143231bc3ef8bf28fa320f435f476b8d7e19cc00d876a8f1b005c63e476b87ba20f418b835114320aec2298f25002e31ec63e8bf50496222235fc01b0ed619cc1ee80290f1a079c5d581ad04fe06cc35f87d11ea6066475f47d18d0e005c0cc8c6e8d7f0f7435f80288f1b1afc3c6801718be20c462b47ab8aea05623c6c6870f1a07ec00b8385071631bc5f188e101511e3600b8c8e8d7f1294322c5cb07ea039c35f8645082609fc7c0476b80361daa322c5cb0d221afc2fe82950c8a12b23b9c12f00c11dae33983dd0eb21dac1a887730f03005c63d477384460e0c0d08173139d1dae37083508ebb005c627475b80363eaa3acc01718b11cee1738be48e63005c5fa469b802e2fca339c3dd005219cc314869b058622ba34dc01b094a1a6c783831910aa005c6288bd90d7b0e2c7c6469b894a172c05480e708263e2c1c2838b07ae3322339c3dd0052189431f86730d161a3600d8f068d17193418c8fbf0d161d74113879d0dfa3d343dc82548d173a5c1af857f11e215d475c4673894a006c20e8f8b07160e1433980a916ca1e7478d8325069a23c441c857511c23332339ccc907ae1524751463f87ba18a600b8c488c4b005c5f7461f8932280a0acc7cb02b2024a20bc2210d7205cc04941598e5e05cc0ac43d995260412197c3d90b410b8e348861f082e3f84197858085c31a442e58299126e0b8c33e82e10d690ea65ce83a9082d0b862e5869105c118261d388e11409033e1d680ce8c0b01d469845df803a3b4402a8ea68b570c747df45a3863a3c92042c5d30109164622b87ab047d0c26119808d061209ec4bd823f08ae1ab47fb4587848621020c1c16d03061e322bfc35f12a90bbe6248c7b05de31f22b4c27f0aa3172c35f4545883a106c6a3453b8036288a024c11300921f72293c01d0ee5136e03b810c87bb13141ee44cf826a13e21eec3dd10263cd2262c07b098a20a414c859d020a15fc09b85aa808b0f1c02289fa895b25ec11f8335102d0f7600d83dc891f005c60e43dd90260f74511447b8e32321a236c07905a10f7600d881307b90ece3a783b288cb12643fd43dd86360f747df8f0f08ca07c478344658bc611920c8c41b032111962328017188e315c6378089175e088c5f984990db111966678089175e327424c8bdb030615ec21a8cd6810f022404344598496236221ac77701cd102600b8c6a87f701d469443bd877a12ec4f143f7802e32021eec51d0793204c5ac437d83ce06b21b4c44501cd0bf61d382fc867f0fcc42b4321886e039a157c0d30b490aa6006876a8543) (ReplayFast.packedGroup 6 0x3c02185c5750aee38d217ec18906aa1482179c38b106d0bb63f98d0685d7152c797877d08ce0d247e6834d07560c943158378833f13640cf42b9801a0bf2157c31f1081060e0a8818285570e64311425b886613da01cc3990071084612d8210815709e4055410b80f6042a144c5270f65094e1f8812e845313a41ff42138732162205cc3970171081e03b84828333000c3c3400582a20012056c0750159061620f854882eb09ac15c4133851212ba094c5770aea3a22085c4711fbe184c5d4849509fa0b0c0d240f7800a288a030c0050fad010e18c86bb079a23c40f385b100c206b41f78043040d035e1dd8a3c816b005c611408b80ea022a053c7531ead022e002891d000a005c612801d183e30741898c2d0d2627a46154085828e316a023c25d17b9009603f8046800b066401280050036005c1fb88e518d5018e23488ef019a104c31d4005803602d42e9831d014e00140c2806307ba022c042842b061614c400b8c670216119c20784c31f821fcc431834508260d3462c82f318f5022e053808b07ba1cc2069cf3d1ead02d601283dd10d2029e00d80a711ca005c053818500c602d40698c7104961354111832118dd034e00b808b17e502d600b80a70ba6022c0cc88ef08d22fcc3f980f70fcd029e0458005004a066400d801718d2029c5fb82e70586320c5ee888918b5022e002818500c60f7411086a310fa1ca439587331e7a022c05a85d300360bac0698243042622cc0ba40d3881a033420982ae816b022c01283dd10d1022e031887d000a06141ee808b0036005c05a8047005102d62e980b508ce103420985a501a621cc06640b58ba61a8c39687150e0208840408c7111de11a420988b7082216947ad812b0932034c5ed80f1019a09fc12982288117018c012819910fa005c00d8c69014e0c6423d87fc800b00941ee808b0e0e0094045800500020614031801b11061aec48988a7120615d47b087cb04fe1b4c09481b08117018c01283dd011621f403e89131dd9022e1ee875d0116174c30e408b80c6006c1108017030a1a8c3958f3d0e5a1c5438086ed0e5e000401282ab05da04247ad808b082611fc05a827f175606bc0d98f13070a0e2c42b83371d9502d610980ef01d6091c24f8133016a035a176c0050002334c35d885719c10aae0318017030a1a8c3958f3d0392018c01281af122609fc7ab8c8680c7006c03141dd89863f1405bc839102d029e18c86bb03ba00343b940a18a7a1792031c06311ca3c1a031cb69004b006c05083dd0eba0aac05380a1033200940c280630442057c351887f002e15d43958f3d042e09fc5d589131921018e0cc80a1014e0aac012818500c6005c05b889111a502de0c28005084a079c5d58f25035a09fc32781b31eae3d3c0ab4063894a007400085751056215c03189d91e423de436987b707560ff422983fb12260d14302834d016e2e52012c005004a0cfc1768891002e322a176cee103ce3c940d684591dc5009617685f311220092176c01d0f0a1294000857500c50aae00d83dd01421d740cc80a1014e12941558185003a00041768063115d0bb6252857505da15ec187889113d23ae21c4c4130f563e0a187c2ed0af600147df8ea285db1c2c17642ab80360aac2ba87bb094a007474a800100c50aae74f88911d69038e2528062814f02840cc83dd0c7e006c053818501c621fc00b891318f9038e00b8896814f0074000864d1d8a1be44658ed3044222444898ef3171e1d443a487011e9a1ee412a8ef101ce0bf42098f5b19b9028600d82ab030a029c050845f002e038c110841710fe1a8c2ba872b1e7a085c13f8bab06263242071c0a108be029c15582c30e0a005c0c283dd17e61dcc5fd857510ae1fec0ac872f070a16f407181568557066422f80a1014e0b0c00b870518d62fe43b9833f1915029e050845f03320f743458185002e0b0c5fa887f062631f2050c01b014e028422f819907ba0aac0c2801718ae077462f857510ae1fec0ac872f070a088c0ab80e318c10aae05381990ed5029e00d845f01420ea41ee8199030a005c15584090632001c17381dd014e29f453c830f0aea215c415872f1e5e3de40ab81b30b3a06bc014827f094a07ec3ec87cf1ec23ddc1c38389075e11d424240a7802e117c1ee838b0ff6125c01482990b3a04d40d980fd114a029c0738c8e892f12943438f8b0b52323a204c40917b6125c01482990fbd125e3438c6f039216541eb82e503ce075c4a4440987161fec63681e7175624dc0d6827f005206cc3fb84a508110aae22f80a10752005c0c282ab03320f7424b81dd17f615d442b872f02ae06cc2ce82ee892f117c050801705562fca204c5a91f150ea600d8199075210241738bdf081202841c5819907ba077400b87fb191510260cc84088753117c05082ab03321b42155c41d082e1a0c3be8f79055502861ee87590036117c1ee86fd030a02842f882e70e62088420e851f0d9d028637e818508be0fd40cc83dd002e17c418c80071086077424b84d50436088c63d85cb01ce1a4438c82e10142196406685dd0751125e121824b18fa173c24b484386320054003476b802e3172368c01717f11b3e5fa8221083a21fc36786d118f918be110841d0a3d117e00d845f1e0e1c143b9863f05860f743b58185002e2fbc3178c4e8ee7079c1e68ad70ee5)) (q (ReplayFast.packedGroup 6 0xb9c5f3838b00861afc6494031804e200c0138017004e092c002816d01be0dbc63284a30086317c4c482a508a6117c01440238e06008a013c1b50c3200c4013806b03f3010c094406b8082015406f836f0632152c59c8f790a4600a420e806b10aa0ab40fc8cc680d701ac68b4027836a186401880df0dc2082c2ba821d061e009c1adc0431d0d0c3e0218e84843b310461f856f1879082e370804100aa037c1b783190a962ce43e580d50efa0684014872f0f4a0e5c2ce88550366330c1058156836b186406f81b5043a3962152c287100d08762bb836f1672152c0148f7903f3102405d41bd86c206920dac0df0dc2395411180d50aea0dea06ac36f16721f2c014872f161e1672013c383004e20ea035c0bb07aa114c0d240318c320c3c1ad80430082015406f8319006239fc2ba854b037a343c42a82ad197d00c60c483550c5e00c47438d11080a21547428cc107161a047df8e8880630d5431781890aea20ac42b865d02e21b943be872f0f7e10544cd89b912c61b542ae8387054a08742dc81b50e8607e4386806b01aa00c21adc30f0c32395c0218e5100820c64729857510ae07d43978e5512c606cc0d7827f1f7e396441189c0861f186461d8c331882037c1ad857718861b8461f87a5061d0d6e2a5835b17ae0e2c31a86810826106c62180e7187d0d6e0208055063221543ab8bec842b15d42bb8c8f0dc2324a105c027137106f6110841d15a50566146838d01fd037e0208047184a005c0208047010b18646f44047808606f40428047002e05b4020843119060aec50c8bf708a608842688c87049618547fc8214808f010c0de8017037a010400280df0632316c2a5852502b20e2c110804717ed06f6021842d010a010451d83ab037a39dc2ba820b09a2010473e80d70a6a003451d83ab14320aec126835f06de0c6473d879100520d6c19884fb016d0d6e32184ce8417010418c86e11e4a39e441085b71e1a3d2c4e4827f0f1616820dec0c70109060e105813512bd028e2e0871b03f9021602180a3002e010400280df03060c64641882b10ae1cbc3518bf7010a0ab4023412f80ee0b0a051c041014610b430c8e75008601041b78e770aea06f40fa8d0d1cf20044088844506b60d7419b8385074e0e8c1b48f29025e103c3e28652885b010430c842d1c9d028e0208c3908ce01042c681470145119e0208c5b085b0154216443198720014644442d808210b42188619197a010c4448e768863010418c88550c3237a46868221008639dc2ba867f148d06f60de88508147320c0518bf6885b010430c8e4e85bb107c16e440988a6117a1ffc7f10c290f7e19a81b087970e2c340430f83420c3a1ddcfbf1cb10ea6251838b1e622bac11d437b8086394a187c7ed16dd0bb620f84e085bb089401642b1843622c20f7c41d050e199a0a1cf831a0d037e2bb85751df901ce38b836c80970e2c7c5404188ce293c03980410096182a039c4670c263f0c1a48ba9079612542188304809701f418c804b110e012c06f83d51f9a239418c807281bf012c0f788e501c2070c48a81ad085a075c18082b103460592025c041009618a403e883f08ce0d2c02080df11ca0b747118ef51dee17dc0a142dd85ba005c175cc790ae631fa16ecf61002e0a1c63f404b8082012c30c8e3c8097037c02088e508ce0d2c30c8e730856379c2d38e6e80832394020804b08ce0d2c17585770aea09be00b8c928083012c0b6836f11ca01f4233834b0632010413786f105ba001c00980291e1a1b2c1ef88c285bb012c457826f809605b402082ec80e71ef42048876808301f441f8467063204d4089861312a209bc12c82fb05ba0b54032805d00820eec03942ed80fa0c64187888700fa012c472883f08ce0d2c1d482ed1f3d0c3e025836f11ca01f441f846706960ffc30d8a1906f611fc18780170bb20564616447f82da0dbc125873f0aee15d41858d5f0d4e21fa1ffc36f0052012c472807d107e119c1a583a905db0bb400b824b18c50ea62bb85751d9d0bb679f8287002e3192025c4670696012c30c836f11ca10ac175404b80fa0c64176888705da0dbc472807d107e119c1a581ef085639647298e571c72037c72a804b1ca20f545d48fcd0ee20eac21887911afd012e34e8f0d0096252c12189511afe0a1c1ff40df91ca01f423385cd0c721fcc20686571faa04d406f41ef88ce3f0c0f784b907aa2cf4007805b10ed0bb61b788e500fa20fc233834b0c3210ac176861b1432051c22f802913b23d341d48c310bf239146f0803d1a090ea6233834b1432239421583a908f727647aa8f4d1e7a0edc19f445f8c26254413789e104b10cfe6f98e830daa310a176c46706960dbc4728619085601f441f8e591ca6395c71c8c3305da39441ea8fcd081e0eac218833e85db378c42b81f50e5e395442882ec886310c40d243a988ce01f430d83a9072d07be03e84671f860d240f783cb0a6e298424a86130f6111660af8d0684c327641308f5486170c2c37a442b825239b42b98e72884b39642b98e52875301e4161434390ce0d0c3594397872e08841d4440980f21cd21ffc69d0cd10fee1c5872487ef10844d3414382863be21d7c221076d0ea61128dee872f33d41118d12867f1e44014417582ea19620b5c1690f0605aa192c1c3088e1c844f543218b822082187c5750aee) (q (ReplayFast.packedGroup 6 0x5662c5806a824b0f041cd805e80e701f4800406b80d63d94039406b8c32082c124807303c201ac1b7861903ba04944188028824b03842aa815880d701cc12481e10aea0dbc30c81dd00d6214c01484a50626049400b8beb184e30b4362808b049630ac38285cb01ce1a440918bd502ea04242ee88c4824b37c40d4856919ea04946f5406b86de15fc126806a83c3186440981e083bb07a41ee8de8835333d46f58df1024a0ae40738389194d04966f783970249060e02d84f882f716a470b407383e601cc0208244816f163c4df4073830607742b98249016e204c32f802903d206a40398201040a05ec00b8287046214044a781c91251081667d83231c09080614387690486080410c84530ea21d4c1a4877d06da0d3467d85791c0901ce0f48287002a3eb402a8e0519ee01cc65441e981be38720d4c0b70492204c014865f03ba07a40d4828883d30a1c2b9857f040a07a467d428b9f062bbc4df4289942a0782039c0731f0508162b98a190afe114c7108307029e388a0eec619110102de05b8183983a1864102417b894615d45f58c1f16ca3e543d08c2b1296291c316827f137e30b205bc249016e186444080df0aea3d543d180bb08a60694464861282b3005418c8289000d02de12480b710260c2c67d8e1d059a3812082c159020902de0bd886f02f609240c18573016e308c2b980b703b9099e268810a816f0f0436e80b709320d7444583448307204c712417b84920c6406b817b001a044a0bdc1df030605ea124c1f3048b308430c80171bc908c667a841d1bc5087627784c6842b126c402420b983a081600b8de083f30f0445f407f863a0a9a01cc0ad175e04c41cc8039095600ac21383650661012603f804883e7186443841eb81b60cd402e41e19846077600b8de683ab14dc29784c68337129c14381f6816f0dfc4f184bd0725012618e8007009202dc0cd41c188520ba20dac31d03b906ae29984108337130409a84f905fd063620984990c8d012618e84c1009102de18e84c1016e2ddc087840b0236137a024c04905fd05fe2c380f0822b0fb418a87c482230e6449d40b98582278a00fc5cd003d021e0008086815b0e6405c80ac81ab115c45540c78e9e0ed201cc0390dee212205ec4e50b1102b60c688d6814f14ec50740318036383a015c2c10e9e0dfa013c02b000a009c05385770159009e013803106be00ac00280410496029c2bb8575140a17540888017192630043e38232814f037c0138a17006300ac0538030815b005c64b40a78aea15dc00b8005006b010c6494031806200ac06f8017000a285464b40318056005c1b780df0056009c01880350052092c0b68043082e04bc5fd8409131100d614380a706d900c60028c8d10fa2ce4600812f183100ae013802b006200d405685770aea28147478e870b960c82056c02b006a00c401380df143228ec05684530756031474740ad86de009c018824d01be0aec2bf806b8abe00a201ac027018e00c60158619006215d41ad4031806200ac30c8e810312009c06f836f063207d42a586b91d163cbc68a844500223ff41c2900f0fa100c60158027188200d42bb8575192e00c4648403580560dbc620802701be2ce43848029025e2ffa015c027006a00ac03581f901be0aec50c845314760eac29a800d049a0d7c1b783190afe196c0148499026a209c056406b804e00d429a800d1432114c51d82bb049a0d7c01580df06de01040358221084628143d385d507fa1f3c1fc83e5093200a42098181066202f427c824300b605fa056c4f9066101ae013802b006a14d40068a191476144c1d584530576037c1b780ad03d6357c2ba857f121e01ac01440ad8c96037a035c24d06be358c06b84070cb60cc424c84ce806b186401580df006a07e4110836f0a961f2c23d80931ef21cbc0148243067e228c05d40358c3200ac01381f901be152c7bc84d706de0c6468b8011201e0bba015c02b0c32009c01a80df00d62864229840114a101ae0af857501be02b40218e7e806b00ac30c802702be15d441e830e805700d41118619004e037c01582bb01aa15d408a8d10805700ac0358d0f03ea15d40218d1080d7009c0358575008608c4161406b80d6037a01ac619004e037c3708d1300d615d4187403180622812015c02b006a15dc2ba8c430b1a324a01ac02b01be152c7aa89d90e023de479e880d1e9a00d411086b90e8e024c10b815b0302090c122824903e60a7c0be8a8718863edc25182650176099c36284190c1a1a3c2f5403581be009c2a58f7900d6135c600402b804e06ac0158575004e037c01a8c3d0dc230fc0568321187502b620f822113a20fcc3f74035844215d40cd8035084608541768c8a805715d406f836f015a2fb461e8011057604bc3708c3b005230fc3d284a5133a104c7fe8a5d074600aa056c57501be0c640cd883d0a9e00c410a8c8b0f32108c3c98bfb06de00440978029094a26742098ffd015a0e140e041ab81be27647a68f551e7a152c380864d0356088435c87471212024c0ad8217150e091412481f3053e3edc3af8b39051506ae01380df00d62fb4487883d17f901ae1b7812f05dd00c60f088f30c0e08140ea86750355009e01380df006201ac00b804100aa001464b85770946105c2a58bff1e5e17d439d406b802e092c06f8941142a010402a80051802) (ReplayFast.packedGroup 6 0x6b40d782d712de02dc0eb86e3047e08b40b2827904da275a0ecc1c3062206bc0d683570482080c11687cc832f07640cb4247826a0afc02e83d900ca069c0ce40b7835a1c8c0eb8246806b02dc0cc80350e6102de05b8351006a0a8c005816d02ce0e241e140b7833200d41c7804100a2156c04a83c50c5a005c05b8bd117ee0f2c60043c59936347c68c83cb1a4d0e560e1819d122a06b40eb83350042205403689a30b0608ac2b189f4871f0664028855b012a00d400d8c9d1a7e34a41c585770d020e3c69a414b8aee052a1c7c3f500a2220c0c64351806a0f92151c1990c4a00d60288199054600d41ca84470386156c04a838f002e31fc021891505d60d4463c4395806a0a8c028862d0f190e3e01a8628833b08b40ce8164816f005c48b80b686a31a740d6827f03a23d5c3a987db1022167c33285b7123100d622382a3008201440e1862d105a004c0d7839504fe0d4400b8041071e02dc1c583c50aee15d401a43c593ce3d8420e8c86816f010462d8c6518c6010c2518f57016e317a1c7cbe714a62f921a8c01717b2312c62283cb18a90d3e143828a864b170c0d142a3888e20cc2ad8051033202542ad801b0eb622b41c581c3064a0a8c1c78b58864b25bc0e18051031a0a8e2bb857506fa3b920c6c9e7031a3ca2123c301034601b2112c13500b9028e0e185c103fa028c192853107d23f841a140958386039c04a820d92de070c1ab842f0de6058a028c2251026111c0cc80510e62066402882250546083412383c5069e15d400b804317f50d3e00b886d0c69091e0cc80510bbd08360cc822500820144106422587ca0146028881300a2006c78781c3035e09fc09f8f07022a3eaa0cfc27902c9060e26082ff0306287208ac42100c7089403140f5896e0d3a028c44700a21e0402882a30eb2108407a8225122e018a07ac0510c51018e22782170d0a1d442ab89a280a30a8c03180510036005c6428be318c210741c589e70aea323c0218c6e80c70a8c028801b01ea070c0cf8017048e04542ba80630eb6010c62f4063883e08941c586bd0ad60c9c3bf877b0ea61f24031898e848f005c5ac8c5b00860e2c64185750ab1067e02881990a222da41328017188a1af42528c550b3a301a08ac41f044a3d5436286c11e7a1f24252806281eb006c02887c1044a005c5ee80f50aea2f6c0218be081eb107c1328f550d8a1bfc3e484a501e9018e1238217033e179a028c35100c6002c028406380c6010400d8f0e80c7100420482a31eca089402080630aee006c7608cdb10c236ea031c2250332024c7aa824304961bfc79e801b044a0104031811510b20edc76040638082018c66c42a38332070c1514409803610240208f0e881310040128225038606bc13f82171e7a3d5402084058aee0c12151c2a3035d03d62f380f501211006020868c83230f040c841a9847e170c0d443ed8b0619b42d943e583320f3a1e8c1410a6e06921e7c01b0d350f1600b8bd0878706642ef438f883a09941c789e6841b005c5fb4167801608340b3427d882611e208acce900c636e204ac22b02c502361e389fb1fea04542f2406f84fa023404a806e87730e8c21f8336872b172c3ca413f873204fa164c421059109de00082d0837b11c47ef81bd021508061008140814304d447883cd014108ae13b84f0842b0f5410a41b9878205e60bc837e836317941f687c482f30e542f24169801e136a058c00f045602c2055c00f045602ac0b44065866a06c202ec06502f201720d8c1b1037206b21dac0db13ad046e49a835f023604ee09d84c6873701047d5435180360d421c9c01d02190e3618c900e871301547d64387863226f20ccc00f0386013c0cc89ae86b7010429d4167874e073c0a989a102ce1612106c3870419081e15580110a8e0d6c35583cf0d6504de09b8206870f0e9c318435180820d420b3c16703450dee0238b688163036c058436990ce145c7fb4305803620ba06bc46b08ba035c18243658c66180a1adc01106b50d8656b82bd14c229720bbc1770b3506e60dc8293047d08be2e5822e8547004c3f5419f8546067a1afc07b0d9107a602081e8822b14fc08a42398c3208e2013c151004d011e0a8804680ab010402a4255844e0952031c07d00c5040e03e8102814f0104053430386320972155c3a308823ff2104c3bf03a618f41558a1909d60824181862086bb00341d38a4703920cdc1e2858909ea0ad434c423387861704037823309261ed43a7893f11190d6e21d87e306090d3e1e189e284133dc437b8208865f16dc197433f801a0e9c31b833685c71704171432384460eda187c1b304fe2c92185c4a91f050c1e26081aa84331c4c79e8218835717340d5864685df191400e8d2885db12541b542198f4605fe14384a7153e05fc10c42e98ae615d463f42bd87720af2166c00d0a850b0e1cc88288573312c00e8c44855f056467f42ad8eea266a153c1070fb90a960ac8e1e845f08bc2f7429f89320612144c41301ce15143ce8d2a8173039c21e8443005612ec05c421382ae1c740ad4209842608247b842458826039c157423182b2389a105c1591c11049652780c3024907a60f48dfa840b0e2c11d42018a72179209dc50d027501ae0f9806b1c29078621c833083bb0d3c37d41a987a216120aac52d0a6e11cc0aa40eb8e2a03aa0bac5751bcd))))) (q (q (q (ReplayFast.packedGroup 6 0x54403c808f1cba01f423487d30c360572047c3171eea066a03cc0791cba392c18e807d0ba209842f4822119720974684407994da01ce30f807280930064725402f82a2186401780491c7a390c2ba8e4700f2010471f8c31011e392407c83190a961f2c7aa87011ef21cbc3e481471a0a03fc72282270d8a107c12a849901220a9c6be40ff85c2039c13e802881f3010471f81511c7200742a58f791f5a03e418182f3196903e671c8e3f048a005423c85551af9023e0478e39008238fc25185750c4e27644e08f791e9a09fc05d81af08a606cc50c89631c81023e0208e3f094615d430b86271a0a3cbc18185f5196901e630c8f43005f012430c80790856023c0138e71186e00bc03a80f91c9a00447d640f9808239a43708e6f0446106c28f8e6b0a460e0c41d87ed03020d341ac402f804e39c40208e691a16088401786e11cde107c1f987a70fde0fe44e88453143239aa017cd0b186e01047348e4d05121b844008e6f0e060e0c41d802f0b25023e0478619009202664ab8e5a811f186403c85751cc2186403c8575170d01e6024861900f2009c736808f02be342c0088319135d023e01386191c9a098411180270c3230dc020854b1cd2023c685826100aa3eb47aa87f51ef21f2c3a987171cde02643708e7281331864738817f0c1603e409a845f0932114c07f86150132277a047c7cb0e06088420e86b9011e05c203fc07b027501e630c823d0092186403c807f02be05060a38d0880ff051c0a0815100fe23d424c81f102be342a0f8c54b1e5e09c4067801900521f94621407f8f961cbc0cd8d0b0442056c0d9807e8337066c0af8d0c83370eb42a58f2f02a22a441bc838509320e940aec39704c101e630c8079033600643cb826080ff1f2c3a984a1042d01e630c804902ba01e47308e6d1cee394c0c6807f198106362a5877d0e8901e630c81f11cb6392c72e8079031a01fc65c418d8716063473181f7844609820f8c619170618640f8801900fe30e20f8c61903e219cc51641f18c32255a0aec619071e1864024815d1cb6392c0e9c0750a961df4130821b0446398c0e98cb90392291c2ca825d04fe075c2a68f3f1126090c15b8691102a0ed43fc41d387161a044f384130209057600c8c37068230ca082ce6301ce399a024c61900923cdc4098e3a815f051c0a0404990260122029c1110071012602986190f961cbc0ae8105015e074c02987cb0e5e05743a981510c3201640578019009207c425f859913c622e41cb41f18c3230e2024c15103e21b6c7468397076e01246c541f19cfa34341d78b231b0a09fc4234105815e014c0a886190f961cbc0ae81d3020a02e42368e7883a7397436d8e6282bb088c28d8f4a820b1f2c3a98019188630e436d80490f4a0edc60240af80a604140578baf08ca074a057c0af00b2014c30c845902a200541c941058c320e3c30c8059015e014c082815d175e12641cc83c482bb186411e861902ba066e0af8d0882bb2ebc24c845507fa00643cf8c430faa066c1088f46820b0504082815f1a2a34242b882b88283057c688410580b20c6c0828e4b1cb2395c0cd8d7f0dc612cc54b814104fe12640fb4105803a057c68b8d151a12066c47a8ce5093212cc09a810481bb342400c8bec815f054430c805302ba25ec0f883570a1e14dc26286dd0932152c7bb8f7908260ff4229807501ba08e405741f1811207c20aec61900a605741c78089077a01641c4865d0faa3d5400e82191e8e084411ece6500323102108c179026a0eac5a8805c82bb186402c808900a60f0450f86dd070a12642a58f7907fa114c1a2834d156239647298e570d3a264c14381791afd03e610d8f55101a1fd434e89931eee198c10884130d0a0d9430840538c32204c7a1805300b31654282839f1fd63f74276805901f1014e0ae851d1026014c0ae823d0c3229b211ec6190a3a39720aec61900a608f401c815c847b1864029881304820cd41888425047a15cc73b833d00920d4219ec221075e1d4438088590db63a1211ec61900a6204c12087651cfa0124212831104420cd40a883510246042436d8e8d047a216421086ff11761dec17a8451067a22f2120c3b308da29ca0aece770ae639f2029c61902ba014c2f1806906cd014e00481c90b2a0e7c0298fdc82bb186440983c302ba2ebc1cc849904820f1621a82f900322fb40c28c3e85f334240c28e62848305745d7849907ea021c46b81310c32204c1e183110d063de41fe845308be1ef40aa84ca82bb054430c881307860fd41b384c512f605742e580e70d22090420982f50892086c11b852f05f2171c35a849916a619f21b3c42506ce0c421e1c089076607c605c81f1077b2e0c72541f183e23ef21d9c3890ae60e3e5c38e608713399c1adc019188508e611c80cc86af0ef41d9420990b60824098840703a50d466c785731b110cd6663857319810c4668885731a2d05760a883970c920ae434183f30e02057465b8f5b1afd0ae668981f11a0d0a8e01a828182b200d454d422d806a288a101c5c110d6145423941ed83da1c9a09dc13502aa04ec0a040b78fd20a02036c03506b5014600b82b8806b00d40b680510db6066405b8655038606b40d7819d05ae0964188896f03ae0cd4010881500da268c2c18563073a27d42a98bbd019902de01a81c300a205b436d819903b2) (ReplayFast.packedGroup 6 0x214252881881d7084c10b872d021203aa07fc0b9024e2814199848d011a03fa093c31708ed03fe199804306d502361f783e30cd5013e05c8013011a070c4f5804f134207f419240bf817207940448031017e004c04680191cb60d8427989a2817f022418b80b91f7e079430c8de71cde061471e40b983ca022405c829d0c3208f205cc1e5053a08e2046c127039a02fa044c045011218640188813002e0eca044c045025a186428e802f01fe070c046808503e6022405c8de51bc606446f740ff8c3206b40d782d701fe12b40c9817d04da09ac0b2419384ea067a0bec1ad0c3206bc07f896f0192016c4f186791ed505e60e181df0359049e0ed8127047e0944093819302f9023630c812d00c60c6c4fd83c70afa19442a7404b844a023413c822504de08bc04684c5039205e41e0804b0ae62952112c031002e186413e842b045e07240f3822484fb09bc30c827d0b5e08f213ec26f0c3215d42d781fa811b223c046422f835a16740f3826f045e09dc02c8179078209e402542778c3209da117c57304de18640188017045d09e60188017005d09de0188017085509be13786e300c909c600c83e684df09bc136827900f6275a137c07b03860594135827513ad098e73385771cb5095600c8e5a83cb005c0184197803200c206ac1e501aa071c0cb81ae848b315c0a38bf2846f13fc11b41d385b6074a117c02f1bd9012e0f98e1a806318641178031008a30f44098a38806300c42bb8619009630dc021883280631864018804b1886010c182422f845e18644098573006231cc00d8c4284832ebc1cc829e845f00c4174404b80620ba41758577192500c630c8031025a012a0cac02f00c504b601a83dc80c705646f6404b8062012c60d8045005d012e01885e1038604fc13b800f035e30cc61c81d917da09fc618841d00c630fa018c04b025a00c401a81c312de111c2ce80ab13422fb400981af1866025413f8c31022a30fa025c22f0062012c096c031025a06540fb8402832b00c40ca81c315b605920fbc28f10f503be0e1837c809700d40fb40318062012c077423d805e379a11cc5750c3207ee0f88dec81df18640fb404b83f600c60258005008600c407787ae845f25ec06a82fb0b2106161118184842f34147a98d128097163460d8c310b1a0df40f38bab186e06cc49b827f005207245eb8f53187e172c0738413042e30e450284a5009630ca10bc58d06fa06cc5d5827f1ea630fc073843717da08461108184841f0c64792802683f7001442641f7986e15d461e41f1800a00ba0e8c5c101ce1d04172830903921f0a0bdc6a505c5034e44f82c31c9d022e00d8035000a03bc0458a22811f022c01a800501a619340bd813b06de38440478e171f2a126425287e50051023e00280351c2201ac4bd836f03a215441ef808f05c107460738413006a0dbc14c867081a7022c0bd864d01a505ee01a8005062e051c0358f2517562b3470c408b8086022c01a800502f6051c5208035000a05ec17380df06de0c6400b8bd507160744014871f0a0216a461541d1806a00143f284990d7a3efc615417b806a00140218280811700d4002804100aa022c03a820b02b2093471740ef83a2006c01a80050aea15dc1b7817b028e07ac021837d03ce2eac304831319f206cc49b827f195638640148f5702121d4437687151e260dc407741eb806a001454d417b806a001454d80d3806a00141b7804306fa079c5d5813b0366072449b827f195600a41c5817b1c220c7403e8007002e0bc42d18f131c32034c375417b871612947c586bd02f5074e1b486b11fed074620285750aee09bc2bb8035002e30bc00b83bf18fe315436b8026833731940a38c00830b2eac187837c82bb006461d413b806a380c0028ec082530014182410383ce19dc34440ff87ba00bc0f988131bc903e62838380805f00bc4ac802f015e033c0208e3f01fe38e407c8e3d0c5a0c4c7228e490946035c1d182ab030a341207fc0af01f238f401780cf0c5a39140208e3f08360ca472140f99026033e7a180af80f200bc06780af06323c943168151072e10ac13040cf80f200bc06782ab01ad033e017807906323c9403c80af005e10ac0a880910c5a0c640678e551cb23934111873700521b8c43284711fbe184c09a825303d5033e0a8809100aa0b9c4128e6f1d1a0ea466140af902601e2048c04101be39a203cc38f00e701cc03c8098811f19041174079805e138c039802f00f2396c3b2826104461954731407980e600bc03c842b011e024472683170e3207dc73740918a961df4130821b044639bc45a841307b630da047c08f062e057c7ba8d0a811f39ac7268261044639bc2e482fd186d01e603c857306b501e601782610caa00645064073871e00bc03c8073011e0c4c725408f805e01e4039857506de054404781031cba07ec014855505321b8c0e98a96811f0e141c58cb9148e0f5c057407380e60eb42ba836f02a2023c2a58f2f0fb200a430f87e480e701cc2ba854b1e5e0eb41b7815113963c841c2849901221f9401480cf1c9e19cc65e40af84c6398a048c1c90b2a16140e8832e80f301e47308129012202bc72940919d1204a401788751cee057c688818d04ca1cf41308cc108260c346c44079805e04a403c87cb0e5e1d4c0488b671a12074c0a38e4a8123083c1ad40798252)) (q (ReplayFast.packedGroup 6 0x6c4266401f84d610cc19883a51012173400f818f02920d8c40e84ed16d617ec05b8600829309ac1d2850b08660cc40c78149015a0464326825b09ce09a42b687c48137026c0c9426b80fa186a11fc6970541071668889bf1a29046630c880b023206ee02083888233046400d8005026f00d40208a228233010418240db81320e2c2238cbc80e30fac424402180e2183c03b8595004209ac4eb4071826e046400480db038a0a3411f81bb00e1071606d8137038a14a411f4137852604da088c197014500e6088803884e31074129426f8836094a136c41b038d023e49b81e7005d00c6018808e84c700c416e418d80620632130c03105590956018855881c700c407140838062020a129c0310c6909460188766849f00c417941f5806207d20a2c031028908f601885e8847300c4230422f8062196a016c0310059089601887a8842f00c42fa42138062264a108c0310589083e018828283fb00c42a0409b8062026a0fdc031103507e6018836c83e300c459c41ed80621f620f5c0310a0107960188f9483bf00c422641db80623f6a0e8c0310d89071e01889e6812700c404941a780623d2a0cac0311eed064e0188f54832300c47864189806224e20b7c03106e9057e018837681c300c41bc40b980623d82051cfbd00620c6402180411cf200bc6f789bd1a26028c04c80b91b160db42528717088e330c48b8f8281730c640218041005e37bc4de81bd0386153c2ce85d4816300c43b040a98946295c0a540a58062057a051c8131f7900e601c839913f502660c980a30132379c05c8c36814700c473580a31c9a1f2c397855b186e379c4b181b306fa00ba051ce3d014602640ca40a3814a106c0518e6e814b00c47358083186d028e0188e6b186e020c0518de7003a104c20e8d0b001e02c2051c0311cd630dc1aa8189055a1f2c0b783850e5e16dc4e38962813302640e88e4c8133029465d8099014639ba052c0a9014a3932054c00b038d02960c88e69003a002c4ab8fad1cb502660c980310132342c05281451cb5029601880990592342a04cc1a70131028e2ad8033058e342c04a8c37014639b44ab8e5b008202a405280e083a3004c0e34195832a379a0e3c5350131069e61b8319137a379c05cc0b9005d05c6021802e81c3182c2e585c91c7a39cc329834f1ce10296223854d01c206447348957014a396c4c18fad026a06f4009805d057e39340328a9702e20a640d38e6b033a175204fc031013d06fe1118088835300c47a4419f80621f2a0cbc0311135065604c8043015d064e7348191808202620c5c07d059905c6018835502e2106c20e81c3049e39ba0bec2df01a1032616f80c882f300bc507417780621cf20bac035187105be018818a82d700c45584155806205ba09ec03104c104ae01889d8824f148c05f40b1816208d40b540ff834202fe018854a811b00c420b408980623e42027c03108423c8419d81708097010471f404983f2082a018c03100fa0c740468049009e0df400381c303920052018c619011a0794018819700863972018c08d0c320224018804b0173006405c404b8c3202340258031003202fc0218d8081d7104c0738648817f18640468049009e00c400c80cb017e010c68440cb8086392a05fc0310032129430c808d083a3e2c1c580ab80860dca046c08d03ca022430c823d03ca18640558089085601240468d0b009e111c04a8e6f1c7a245c08a408d83ca022407f804903ca02fc0f8808c817f15d40f28049009e022402580bf088e02540bc80ab1982362468883f71d0902fe2ba81e50c32390a046c61900c501260f2861901120124215808d00960df45d581e7038e017409e829a809318640448049017e02bc71e80bf02a2012411c40bf809218640448199019502ae02780891c9a15d472940498c3201240558043032e3792055c08d00ea013c044804b0156070c0df84570d860a540fb81a90b861c841f640498c3200c402780bf01d638e4107804881d700c400c861901d6010c71d40eb817e022430c808d041e32e4018838b06fa06140d98e630b76074472f40bf811218640cb80b98086396a046c619011200c4181808d03ca0952046c031002e00c41818619011202e42ba81c9088e18641be81fa809f051c02781e5011a065c30c8d08811b156c0f2804f0112186401882710c3200c400c8e3b04223792027c04f07420e8c044808d04ee013c1d183a1011a02fc01a8147000a05640f540bf809e0e8c1d0808d062e022405f86190196004c26440cb82ea37b205fc04f07460e84017808d86c20af41958390809f02fc021808d017e0c5c0938f25009e039c19b80011ffa202457d8f65040601bc0bb80cc811b02fc5d5827f009e202405f8619024e039c04483171e4a05540028337001a0d4c0008ffd009600a4198854f011a19bc40f82ed0b12122406581b3025603aa0aac04f1012186401881e500323792093c04f017e012c19b800d0662094c5d5837d056607b414d40bf809e3ff4404861903ca0652027c08903ca013c05f80ff8c3210aa05fc04f03ca022401886190032010c13140b98032098a027c739062e02e40f2804b009e18640448029017e3efc79284130c12049c1a980ff0002004419681550896124424380cb06fa06cc0be41558c32104c2798589036605f4478815482fb04ac5d5827f01d6) (q (ReplayFast.packedGroup 6 0x76043809d102601f400e8075006a0324002807b005219ec028801d006a0324002801d0eb207f43a8801717e20ebc63240c98086082a04ec619003a02744b78de2813b186403e8073010e00740424087803a186404383bd010e18640698099013a032202dc05b108a278a043c01b010d0326043801b0c3201ec7a340878c3201ec0438d81043e364c01a80a51ad9021e00e861900ea01f40438e9105de392c01a813b0192380a043c07d010e186403a896f013a383c04c8e9b1a66001411080cf1dad034e03e8086819f06a41db40938442024a064c1a9075d02c60f88028815b00d4014409d8002038a048c5db1c96162c0178de30632129422381c3196e07e438b81af137a09fc0a140858672032c057406f804e3cbc165816e80d3010406f8e3e80c30f8417b404f8e4613fc0b24033806a39847328199088e00d465c896f1a1200cc6c0855b1c9630d41c5825504c2398c1238e5e806712a4145402d806638ec2238de5015602ba012c3a702ce3794027802d1cba01a40128098809f018403787391b02013c72e40619cc20aa42098e6700c2397403482850131018600f835c805b007c05181671bca0e9c5bd8d09044e0aa420988751cca00b472f8f65067d0096030804f1b02008401282f90946399a030c3a705520c5c2f6849c809f01a404c800d01c5012e04280411bc900f616381d88047027430c803d0146012c011806f032e2e0a01ec09d007a18640db804e807b186404e8f370047012c04e806f0122186471c80250dc2028c20d80c9015a018465a80211a0a30c41138ad30e5a24b4011803c80c30274048806f0c3238e403080250dc2028c058804a81930274048806f0c3238e403080250dc2028c02583f500e6046465a80b184da0e2c10a80988097027430c804b0162013c44f8a6c8163186404e8f651c7d012e04e80250122012a056c619013a033c6f0409d806a001404e8f650fad027600b8005006a006c6108035000a005c04e86e101fe30aa04ec017000a00d40378c1e80c3027402080c900c2034c2cb8005015a01bc0738c1f1846064c79e87a3021630b47ab827f126a12640588b6517aa00845f540e7802e0322069c0c9000a02b424740c9813a010419c861900de024471f8e391c8230c404184130836039c72240ad806a027419c80910c323904020806f00e638e47d6800f186203ac041409d8c320274012803501ed027630c806f00362e0c00d8619013a013c0ae8829070a076a04ec6191e6d01de0838b7680c300d403040739c7e007471c404f812202640398153009e039c20981fb009e16ac3508090809f01bc0488021009e04443508fc51e2a114427a8b771e21013e01080910932130c03b80a303ca028c0278d0c80ef008403784c301ce12d422484910452184a039c09100de2e0c03780d300e63d9404c80eb04a501ce03b80d3015a0264048806f023a0fd40a981970146172c073869100e616fc11a81cd0bfa1ffc14b813901fa19f404e80c882a702440378b82823b01bc08e81b51c9d0476048838b14da3f1420981c681a7034c7b28cbc81a702440378cb7032e028c073841303f502b604c809100de02b465b81b5197a065c06c80a31982039c2098155041e33140bd8cbe815b026406780d3015a028a069c09100de2e0c073841304a5033e0f98090815b088c0c78088812302b418c8f25012202b430c8041063201bc7df80a3023a033c7278d071cae098c72883d50292103c25a87e4819f024408e806f01a602b430c8099008203ac0a483ab019e0e2c1938f1d02dd033e02080cf197905263e2834707e21792069c0ad00821864037811d01d620a41c281c7015a186408e83191f7e028c03780d31a0e395c13182151ca104760568813015a186418c8fbf01460264013814901fe04740f44149815a18640378de3023b003c1c640cf817e3de41fc8453032a126418c83d0812302b430c88350132033c013804100f601bc01080eb023202440938de282330c6442f40cf8eaa02b205bcc7b049e2f8a056c619004901ce07381630cc208aa012c06f1c9601cc6f280251cba033c65c8021039e02b468480b702c5033e0128e5d00e637940378e4b019e028c08e841b02d2094c04c40cf9cba01bc725864d019e046404c40cf81ce1a442e5806f1c96397400e82711a1216fc11a8661087a17f40e581cd04f61ffc148867d0d521adc356851902f901ce2d780ce80df0b0c30c83130292054c04c818b00de06c401380731cc106c6037818b0c320b0c0a98099029238ec7218c310362390412682bb0abd06c642b872f036101be0c5815302920c4c30c883d00de38ec1908c311c8204ac7a681b192c6063e0d9859c80df062c0a986190e7220f405182c3013205241898027031e080c0d8806f0c2506c60a481530626062c30c82c30132009c41e80a3040e063e72f81f51869062e0a9814906261ce42ad86191bc202146f28df1025e33d4031883d0642028c1318dea82a7156c0a3800502b216bc54d4149803618640a4883d0145052630c873914da186418980190226107c0aa8c4082270c5c089801117d9047601a8e5d015b34245818e4b015a0e14414809904e232e40058153039e2a8c139811d00ad04660b48d091cce20a405bc385015b10740e3401f8316007c056826b023219342e6807d08c6116c42e884b062a) (ReplayFast.packedGroup 6 0x2a4037401f80263974007809903d60142009c041006e38ec019801f01460c741fa80070026012c0c280ce8067010401b8e4b00be0c7400780331c7602bc6f28447122a02d44de827f014604546844033808200dc725805f1c7600cc13f8915019d00ce02080371c9601bc43a8e3b00be003c04c8033019d017e01b804107ea003c04c8bab06fa079c0d980ef009602ac1c5805f1cbe16ec61a405f9eca21d40e98ff6806f006401b8c1b00be1b6c1be81b302a21e94044405f808205e401bc037063a013e00c8007002630ca01bc31d001e026400c8037031a2f5a000c001043100f6000823c8073000409940378002217a017c0010199007600080d0800f0004003400f810618640078a6d10263972007c0010082003c00e803d035612dc01780010b9a0704063401d80020104007861905a201bc01c8037003a17340d58307093212dc6bf80af050e031c214809a806f000416880bf0efa013c0d98037035e17341838723056e13fc449404f800201040078619011206fc10d80a3035612dc02780c700f1013e00085cd085217fc245840c801f003c30c8a0e807b00f42e88f6a807b00dc30c800f014e00f40cf872f02ae17e4618403d806e18640cf872f001e029c0ab8181005e000416880f504660d0a01bcf6b036600f430c800f009e0e740d78041006e061c0bc404f836600f47b5804f00bd00f601e838080bf06bc1ce807101d1013e0d9837c807b02f40d7401d8c32028c01c800f1bc6032c71c400f800218640e1813f012e20b40d681af001e00f400e80410db6028c0c18723056e268c1c2805f04aa037200ec01d0106186461c813f1c9e39d4130838506fe27b44f5401d803a1b8c0418619038606bc13f882d001e343409f8e4f1c7e0454051819d00c900760418619038606bc13f882d001e343409f8e4f1c7e04540518c39012e32f401e806f035a0b5c0a88d85009e1c8c091810903fe058418082b70346019c06a8583102639ec3578e770aca007434e8ff0807b00040e181af04fe20b4007813f010618641688e3f1c9e00f40438d0c8107186404180e480bf017c1de408381063d0c0008151007e004c0864083800203940a8810d002600fc1de800101ca0c6c39a8083003205145f64083800203940868151002600fc61a831b0e6a342420e88a119720fd40418e5f122a09fc08a80a3007a091c03781ef1e8d03961fa80e5020600ba072c3f50206283c0318147007d033e03c8a0e8187054406140cb844604f203ec05f1c9501be0dd806f013239f403e8df306b6033c733407d82e20e22037c35b0196331c73380411cfa095c72c807d083a345c06b800f00dd035e000810c80df37cc03780be819701cc72c80cb071101be7338e4901ae02641c5806e81af399c1df802e819f033c72c80d3802601d2067c0010632217c6638075001e09c468b407d9cce010403e40cb808239f40938001008239f420e82e71a2d030e30c8178816b007c1064095858e0252058c021023500c600d80308123186422f40858dde225203ec1271cf901ee373815e80eb00047d6407380021c1201fc05f007e01ec03a80011f5a003c18c885f00e600047d6800f0632217c03e8c99083a02141c289a3122a1a1413f894f198e058c65a8087822a028a042c899194216740728cc680fb00047d6800f008601041c581af035a09fc0eb807d010a16740fb808719ca03ac0f540878716107444c80831b0e09b40ce80a2810b00041c5836f1f5a003c18c885f0082345c20e808304da3a0c1ca80a280fb0c64251814b04221e3c05187a3101a1c645b281c480f7017c409809900023eb402180630012093c653403f8366070c01f80759026026201fc0011f5a010c0318009194e02046f68de1007e09bc051403f80020e2c18c85d70c5a37c47df8df30946052c0fe87890f1e1d444078f450e261e8c331817f022e00fa039cbd704e22fb202fc8130015015636688b31381002e04c80411c9e002c71c80851bc6015424c84a5119a1f946bf4055800201047278319137a341c02a8fe7037a0eac6bf81ed044a1e3c05182190775015619c80411c9e032c7298e57012235fc09a8149075608bc22985ad069212540d2400b80020c641818007001603240428e3880a3008c6c0401d9c2200d472e400180fa00740008051006a01543f0805f09a501560288001003a01d403e80551a3e006c322405580a200d400e807d00e637ec02a8ac880e7029403e801d16d2014202fc76f0f5a001411080cf1d99014630c807d003a00040398e4f00aa29ca000c001003a186403e8a730002007403e887880030074000853500fa014401a805f1d5e037c0928ee880bf00740288035024a07a40958f4d003a186403a807d0ace0dec75382211a81014630c8051024a0262028c001003a18644168068803b186403d8001003a014402f8d7d0162038c04c405f803a186402f8167016a01440008087003a14d430c807511be018c6f586d706c237c41dc82631bdd017e05a8001105a014400e80870c3201d4031834b079a030c02f40b18162021a05ac087003a095c0a88051003a021c30c800101321d740138fe7075607b43c787a308f2104c19b83a301ad014604380510163095c00e4051806a021c03d80b10c5200d403a80d300a202d2069c07b015a07c4043409d80860a92028c08d0e61)))) (q (q (ReplayFast.packedGroup 6 0x2fca00fc003002e000c1168005032631cc000801e80670c6c015825d007100ae024802b006600b4020c00f18d100ce020803f006604f40078223109e1c6463740418082000c0c886cb0946085c4564041800604a401f4033800600d4023808b006632ac70d838b040a114c0a580910f1e00046b640338006011c04581910d9600cc7738cd90946085a019c02d0006064436580470116010405c803304fe2eac005804f19b6085c058870e809f000c05f8f79008e010405d828708a6012e04880ac808f00b40208003006a3b54707824b000a3b5c04980b91a66011613f82870162182a020c003025a003c0228c7118da31cc12580b911aa0a1c2298091181500f601a8c1d000a315201dc02d18b500e60168103000d00be15a8722805b000c00d802c8027079c0098038805b0104025802d063e003c122402d8096000c020869b005e011c06580410076000c00b804f0b9a00b401e8041063a09745ed404f8736000a025c02f014a011a024cfab0005011e00180170082311a01fc22d000500e60f381008067092c049402d8006006c016402f80da000a016c041005a003c633402d8082011400f8007028e003c01682ff09820e1405f877d005e0c9c20986df021e12c2016c003025a00b4020800f18e601040cf875318160c8c36d8c6e805f010462b402d826e000a00ec951126a0d7c237821c8033007400c802b8022007a00cc00b014a006200ec00700820064001801d002e31d40238c4a803b002c00c801d014a008e4578002803b002c0038003000a107405280171892099462a40198546000a003c00b000600d4096800700d6010410480490461001e001800b1026006401f801d0066001a00ec01d005614fc2598023000e2ebc1cc81e1103a0242015c4b3058211f4015401d8006002c4098019007e012c016801d1ee216041ce82c100363a444d58e9c805b000c0968695047e03e200ec003025a00fc01688490b8a012c4098023006a007409883990eee11cc19885610c0608dc0308275005d007601f80030016204c00c8023003a00e42be837f07020eac24c801b000604b475280551d4100e6001812d007e00b4025816d004606b42c4872303c60e74258830109fe0b04224825913c627d401c802e8097000c096803f005a002c4098019004605b402c85370a5e03e411f804b035a1c8c2c181d703c6016c18084ff01f609643b186028097000c096853701f20e140d98011017e33244548d92807f014c003c0590636001a01dcf0f0005008e00c800b1026000c01180530caa00ce00d8ea304823a72011c0190016204c0018875017e1df47bc801b00463a42016c539118d0096001812d0412016401a801501ad008e4868e9c803f003c623401d814a3acc0c987a302563c6c48680a51d31001e0018035002a001a00cc0a50015004e3de805c8023006c001400f802e000a005c003006a0abc002800b03261e8c00b800f10262fdc60084d717e9003e1e780028017000c00b801b00822fca001c619001600440018013001e026400e8de1003e006200ec00f0132002c008800300260ce406785af003303cc037401181de0094009800b001e026400c8c3301b230f2001c00b00460044007800300460074037844701290076009800f013219340168bab03ce260414d82d505b60b642da83ab018a114c00e402d8026003c04c800b005a30146188c3d00021e3c0a640238026002c00780230131000e0018013802629b4005402d8032002a012c00b00230c5c18f804e80070044051800b032e00946f1882d0006013a012c00b032e0ce45078317009e002a008c1510016003c04c8011004705dc0144011811e004200fc00b067216bc06140118016006403780a3001e026425181e50016003c04c801102ee3012008c1d1022630ca005c00b001e026400f8023005207c40084023803e002c0088023007e010c0978062804705c4008401f8016004400780690131002e008801f0026054401f800b070e343200fc0d30021002e0a8800b01a600fa005c0430632004c00780991cee111c65e80d30016036c03a8175003e008c7978fbf0c4e01ba011c00f0132004c2238cbd01a6002c06d808100ea05d400f8319042e05bc24c83ab04020254329401f81021924128832709321de43bf86e90e06021401d80771b090046016807d002220f40198385005a01f42408de5001e008c037801f1a12009465c8d810132012c18587110e9a2c8c71d404b804636041438e3a8047007c016807d004a003c00980110046053c18b807e8067007c684802d00fa009465c800f0132004c72e801100663604011806f0476053c01bc453012100ce0078099094a04240ef807b0f1e06cc38984a11f0500b600f8d09002639740078099005a09c465c401f801e026400f8d810026051c7258011006600b465c40338bae3974252825108260fec082401f828e392c0108cb9001e02641c580110bae004c72e812b1e360c9c2098681020900460098e5d001e0264051802d197209bc03e801f070a00442ad80231bca01bc251812f05f10046007809900263974051802d197209bc03e801f070a360425280111a120be436c82b11bc900460098e5d1b02003c04c80a3005a32e4137807d0022038a00fc00f0132004c72e80a3005a32e4137807d003e107c0a0401f801e02640098e5d003e) (ReplayFast.packedGroup 5 0x27c13f8243005a0072010c003007e18b40034019801e0056001803f0006051c0128035000e099c014400d800e000c0068147007202b400a8267003d0056001803503e50036001803500022902003c001000600d40068147000e35ac0108249005a000c01a80011c0e382c00a8e051bea00c4706824b0086382401b8988802b000c00d81b9003d001e0068147000e003e0008022800f000c006800f000e0022007c003007e008401381b90006051c0008758801b000c006800f002e314a007c00f008d004e0398012801f00340018035001e05640218e32801f00940068003004e352411c8c7c801b003400c802d001e312a006c003005e011c00180190066005401a80290082000c05f8f79000a0c5c007803d017601d4229800d005501060078c488067000c01a81591ad200e46ff8df90b5e010c5d581e71c02007c13f84a30a1211544b28188803300540018035007200640ac80ad0036005c039801f014230a2017c025007d006600180050496005418b801b002e01cc00f8025004e182c5fa8c7f00560284167845318f20ffc3a540158002000c01a801b002e007c01280c9002a009c622401580021d640014009815a000a003c813007d0006016800f00060124000803d1896001c62486170796002c5ec80090042301c03a8032800f00b4008801f0082312a000c02d000600d40078007009207cc00f8075185230940ac800917aa00541368c2b1026308c0188c2f0476052c229878f000218b40254015800600d400783850716287c61140078006012400a812b1e9a001c004800b012605cc351400780920c7c00c8049000600540028007033e1d4c05f8f2f006a00840268413005e05ac028841b00a631fc3058c7b00ea01141db801f18fa086c45a81dc80a7077c0564051805a00a4644872518e900be00a802100060014017404d800600140e3802f870a072402b802f035d001e016812b1e9a000c00280070042002402680510166104c17a81c7070a03e2028c003000a086c27f815b03661c8a026c02d0042047c0908723009a03e200ac02d0006012400a8c83003600b4001803517ba01441e48c7480a3037c339801e802b0144008801f017e01040018005063e00d403a8015008a31f40d0862d18f501160168c7f008a02e2028c003007e02fc1b78027034218b405b404f800600d406f803e8093010c023c011003d01060c987a3078203041a6816b070a1b1c527403f8036007a019c177003d00ae01681a503aa0f4200fc0031e0e000c01f801f063e005c0528244803f00b402080330056000c01a801f008e0084014404780060124019822d000a003c6338c730c2e)) (q (ReplayFast.packedGroup 3 0xd40028001028e003c04e88328003003c0028001000600d4702802d0002000c01a800516322c5c0068009017e3de4797819f0e2e001c01884a503be03843e784791c1a0f4c26e850308ea0a1c295821301e2097c169400580060004002800f0eb20044005801e801f0044409801e8017001c0f88008800b0034003800f0006051c002819f0ea60ebc009800a801f000c002800d0002005c046819a801b003c00180070012051c01c801b002e007c0f88c48801300b40018b69000600240a3802f009e00b443480028013000400180170075001e01080030002005434f8011003e001c40980090032000c0068005034e) (q (ReplayFast.packedGroup 1 0xd40028009000e067c05f87171e5e3de4000814702b2002c25281df01c203b43e7847907a6137428184750022007c1d880430f362c9c3b6400b8006) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32675 : (runProg 6 (evenMask 217) (s32675,get4 s32675 0) p32675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h71 h75 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32675 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1235 96),Z5727,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2112,(R Z6763 u68 68),Z2112,Z2112⟩,⟨(R Z2997 u114 114),(R Z7521 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z459,Z5001,Z459,Z459⟩,⟨Z1473,(R Z5962 u68 68),Z1473,Z1473⟩,⟨(R u48 Z2259 48),(R Z6863 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),Z7621,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z5230,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1648 96),Z6326,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z7212,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3418,Z7851,Z3418,Z3418⟩⟩,⟨⟨Z989,Z5529,Z989,Z989⟩,⟨(R (R Z1922 u69 69) u117 117),Z6571,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7414,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3880,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1315,Z5751,Z1315,Z1315⟩,⟨Z2156,(R Z6797 u68 68),Z2156,Z2156⟩,⟨Z3035,Z7543,Z3035,Z3035⟩⟩,⟨⟨Z500,Z5068,Z500,Z500⟩,⟨(R u32 Z1522 32),(R Z6026 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,Z6933,Z2311,Z2311⟩,⟨Z3234,(R Z7701 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z715,Z5267,Z715,Z715⟩,⟨Z1723,Z6372,Z1723,Z1723⟩,⟨(R u48 Z2461 48),(R Z7242 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3462⟩,⟨⟨Z1037,Z5584,Z1037,Z1037⟩,⟨(R u118 Z1962 118),Z6620,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2810 u51 51),(R Z7443 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3701⟩⟩,⟨⟨⟨Z284,Z4696,Z284,Z284⟩,⟨Z1359,Z5829,Z1359,Z1359⟩,⟨Z2180,(R Z6816 u68 68),Z2180,Z2180⟩,⟨Z3082,(R Z7582 u89 89),Z3082,Z3082⟩⟩,⟨⟨(R u75 Z550 75),Z5126,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1560 96),Z6198,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,Z6967,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7740,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5353,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6420,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7265,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3531⟩,⟨⟨(R u85 Z1127 85),Z5652,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u71 Z2016 71),Z6692,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u118 Z2867 118),Z7466,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z4854,(R u71 (R (R Z349 u67 67) u69 69) 71),(R u71 (R (R Z349 u67 67) u69 69) 71)⟩,⟨(R u32 Z1425 32),Z5866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R Z6845 u68 68),Z2226,Z2226⟩,⟨Z3125,Z7601,Z3125,Z3125⟩⟩,⟨⟨Z618,Z5160,Z618,Z618⟩,⟨(R u96 Z1607 96),Z6294,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z7018,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,Z7783,Z3341,Z3341⟩⟩,⟨⟨Z923,Z5411,Z923,Z923⟩,⟨Z1852,(R Z6508 u89 89),Z1852,Z1852⟩,⟨Z2671,Z7290,Z2671,Z2671⟩,Z3595⟩,⟨⟨(R u85 Z1187 85),Z5698,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2058 112),(R Z6727 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7490 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1242 96),Z5733,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2130,(R Z6783 u68 68),Z2130,Z2130⟩,⟨Z3006,Z7527,Z3006,Z3006⟩⟩,⟨⟨Z478,Z5055,Z478,Z478⟩,⟨(R Z1487 u21 21),(R Z5980 u68 68),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2273 112),(R Z6868 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u54 54),Z7629,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z676,Z5247,Z676,Z676⟩,⟨(R u96 Z1652 96),Z6338,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z7218,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3434⟩,⟨⟨Z1005,Z5569,Z1005,Z1005⟩,⟨Z1929,Z6580,Z1929,Z1929⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7419,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3661⟩⟩,⟨⟨⟨Z158,Z4124,Z158,Z158⟩,⟨Z1330,Z5782,Z1330,Z1330⟩,⟨Z2165,(R Z6802 u68 68),Z2165,Z2165⟩,⟨(R Z3046 u115 115),Z7549,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z504,Z5072,Z504,Z504⟩,⟨(R u32 Z1532 32),Z6046,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z6949,Z2315,Z2315⟩,⟨Z3250,(R Z7708 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z723,Z5293,Z723,Z723⟩,⟨Z1749,Z6388,Z1749,Z1749⟩,⟨(R u48 Z2468 48),Z7248,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3489⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5601,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1972,Z6632,Z1972,Z1972⟩,⟨Z2823,Z7447,Z2823,Z2823⟩,Z3708⟩⟩,⟨⟨⟨Z291,Z4732,Z291,Z291⟩,⟨Z1373,Z5841,Z1373,Z1373⟩,⟨Z2184,(R (R Z6831 u68 68) u89 89),Z2184,Z2184⟩,⟨Z3103,(R Z7587 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5138,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1576 32),Z6204,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2343,(R Z6983 u89 89),Z2343,Z2343⟩,⟨Z3318,Z7747,Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5362,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6434,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z7270,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3553⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5669,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2020,Z6706,Z2020,Z2020⟩,⟨(R u113 Z2921 113),Z7471,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3773⟩⟩,⟨⟨⟨Z366,Z4904,Z366,Z366⟩,⟨(R u32 Z1432 32),Z5870,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2231 75),(R Z6849 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3131 u57 57),Z7605,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z634,Z5183,Z634,Z634⟩,⟨(R u32 Z1629 32),Z6299,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z7193,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,Z7797,Z3375,Z3375⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5416,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1866 u68 68),(R Z6528 u89 89),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7400 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3615⟩,⟨⟨Z1192,Z5702,Z1192,Z1192⟩,⟨(R u112 Z2067 112),(R Z6749 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2973,Z7494,Z2973,Z2973⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3872,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1255,Z5743,Z1255,Z1255⟩,⟨Z2135,(R Z6787 u68 68),Z2135,Z2135⟩,⟨(R (R Z3021 u51 51) u57 57),Z7532,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5059,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1502,(R Z6004 u68 68),Z1502,Z1502⟩,⟨(R u112 Z2281 112),(R Z6879 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3189 118),(R Z7688 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z680,Z5259,Z680,Z680⟩,⟨(R u96 Z1656 96),Z6346,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7223,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3445⟩,⟨⟨Z1015,Z5575,Z1015,Z1015⟩,⟨(R Z1950 u54 54),Z6594,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2791,(R Z7434 u89 89),Z2791,Z2791⟩,Z3668⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4236,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨Z1350,Z5788,Z1350,Z1350⟩,⟨Z2169,(R (R Z6807 u68 68) u89 89),Z2169,Z2169⟩,⟨(R Z3051 u115 115),Z7561,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z509,Z5097,Z509,Z509⟩,⟨(R u96 Z1546 96),Z6092,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6955,Z2329,Z2329⟩,⟨Z3260,(R Z7715 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u7 7),Z5305,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R Z1759 u114 114),Z6396,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2474 112),Z7255,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3498⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5614,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2002 u7 7),Z6646,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7453,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4757,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1394 75),Z5854,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2188,(R (R Z6836 u68 68) u89 89),Z2188,Z2188⟩,⟨Z3108,Z7591,Z3108,Z3108⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5143,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1581 32),Z6212,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2347,Z7001,Z2347,Z2347⟩,⟨Z3326,Z7769,Z3326,Z3326⟩⟩,⟨⟨Z883,Z5370,Z883,Z883⟩,⟨Z1822,Z6444,Z1822,Z1822⟩,⟨Z2628,Z7275,Z2628,Z2628⟩,Z3560⟩,⟨⟨Z1148,Z5684,Z1148,Z1148⟩,⟨Z2024,(R Z6714 u68 68),Z2024,Z2024⟩,⟨(R u113 Z2933 113),Z7477,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u71 Z382 71),Z4916,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u96 Z1446 96),Z5879,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2235 75),(R Z6854 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3141,Z7610,Z3141,Z3141⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5189,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),Z6310,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),Z7200,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,Z7805,Z3392,Z3392⟩⟩,⟨⟨(R u3 Z942 3),Z5505,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1879,Z6548,Z1879,Z1879⟩,⟨(R Z2679 u115 115),Z7404,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3619⟩,⟨⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R Z6754 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,Z7499,Z2982,Z2982⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3876,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5747,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2143,(R Z6792 u68 68),Z2143,Z2143⟩,⟨Z3028,Z7537,Z3028,Z3028⟩⟩,⟨⟨Z496,Z5064,Z496,Z496⟩,⟨(R u85 Z1512 85),(R Z6018 u68 68),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2295,Z6904,Z2295,Z2295⟩,⟨Z3207,(R Z7695 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z702,Z5263,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6363,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2437 112),(R Z7238 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3452⟩,⟨⟨Z1022,Z5579,Z1022,Z1022⟩,⟨(R u118 Z1956 118),Z6606,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2801,(R Z7438 u89 89),Z2801,Z2801⟩,Z3677⟩⟩,⟨⟨⟨Z263,Z4596,Z263,Z263⟩,⟨(R Z1355 u89 89),Z5825,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2176,(R Z6811 u68 68),Z2176,Z2176⟩,⟨Z3075,(R Z7578 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z541 75),Z5116,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1556 96),Z6182,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,Z6962,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7727 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u71 Z764 71),Z5338,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1765,(R Z6408 u89 89),Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z7261,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3510⟩,⟨⟨(R u85 Z1122 85),Z5635,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2009,Z6660,Z2009,Z2009⟩,⟨Z2847,Z7459,Z2847,Z2847⟩,Z3761⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4779,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R Z1408 u89 89),Z5859,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2217,(R Z6840 u68 68),Z2217,Z2217⟩,⟨Z3115,Z7596,Z3115,Z3115⟩⟩,⟨⟨Z591,Z5147,Z591,Z591⟩,⟨(R u96 Z1601 96),Z6226,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z7007,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,Z7778,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5392,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,(R Z6500 u89 89),Z1844,Z1844⟩,⟨Z2648,Z7280,Z2648,Z2648⟩,Z3574⟩,⟨⟨(R u85 Z1178 85),Z5692,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2044 48),(R (R Z6720 u68 68) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z7485,Z2958,Z2958⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4932,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1456 96),(R Z5953 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R Z6859 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,Z7615,Z3150,Z3150⟩⟩,⟨⟨Z654,Z5203,Z654,Z654⟩,⟨(R u96 Z1644 96),Z6318,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z7206,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,Z7817,Z3397,Z3397⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5524,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6564,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2774 118),Z7409,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3635⟩,⟨⟨(R u32 Z1219 32),Z5715,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6758 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z7514 u89 89),Z2991,Z2991⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1236 96),Z5730,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,(R Z6779 u68 68),Z2116,Z2116⟩,⟨(R Z2998 u114 114),Z7522,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z471,Z5007,Z471,Z471⟩,⟨Z1476,(R Z5964 u68 68),Z1476,Z1476⟩,⟨(R u48 Z2260 48),(R Z6865 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),Z7622,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z669 u69 69),Z5236,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1649 96),Z6328,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z7213,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3420⟩,⟨⟨Z992,Z5530,Z992,Z992⟩,⟨(R (R Z1923 u69 69) u117 117),Z6572,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7415,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3652⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3881,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1316,Z5752,Z1316,Z1316⟩,⟨Z2159,(R Z6798 u68 68),Z2159,Z2159⟩,⟨Z3037,Z7544,Z3037,Z3037⟩⟩,⟨⟨Z501,Z5069,Z501,Z501⟩,⟨(R u32 Z1523 32),(R Z6028 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R Z6935 u89 89),Z2312,Z2312⟩,⟨Z3235,(R Z7702 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z718,Z5272,Z718,Z718⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6376,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7244 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3465⟩,⟨⟨(R Z1040 u68 68),Z5585,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u118 Z1967 118),Z6624,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2813 u51 51),Z7444,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3703⟩⟩,⟨⟨⟨Z285,Z4700,Z285,Z285⟩,⟨Z1360,Z5830,Z1360,Z1360⟩,⟨Z2181,(R Z6817 u68 68),Z2181,Z2181⟩,⟨Z3092,(R Z7584 u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u75 Z551 75),Z5127,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1573 32),Z6199,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,Z6968,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7741,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5358,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z6422,Z1796,Z1796⟩,⟨(R u112 Z2483 112),Z7266,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3533⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5658,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2017,Z6696,Z2017,Z2017⟩,⟨(R u118 Z2870 118),Z7467,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3767⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),Z4863,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u32 Z1426 32),Z5867,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2228 75),(R Z6846 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3126 u57 57),Z7602,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z621,Z5167,Z621,Z621⟩,⟨(R u96 Z1608 96),Z6296,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z7188,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3342,Z7785,Z3342,Z3342⟩⟩,⟨⟨Z926,Z5413,Z926,Z926⟩,⟨Z1856,(R Z6512 u89 89),Z1856,Z1856⟩,⟨Z2672,Z7291,Z2672,Z2672⟩,Z3596⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),Z5699,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u112 Z2061 112),(R Z6728 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7491,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3869,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1244 96),Z5738,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2131,(R Z6784 u68 68),Z2131,Z2131⟩,⟨Z3009,Z7529,Z3009,Z3009⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5056,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1490 u21 21),(R (R Z5986 u68 68) u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2274 112),(R Z6870 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,Z7630,Z3181,Z3181⟩⟩,⟨⟨Z677,Z5253,Z677,Z677⟩,⟨(R u96 Z1653 96),Z6340,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z7219,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3436⟩,⟨⟨Z1008,Z5570,Z1008,Z1008⟩,⟨Z1931,Z6588,Z1931,Z1931⟩,⟨Z2787,Z7420,Z2787,Z2787⟩,Z3663⟩⟩,⟨⟨⟨Z159,Z4148,Z159,Z159⟩,⟨Z1347,Z5784,Z1347,Z1347⟩,⟨Z2166,(R Z6803 u68 68),Z2166,Z2166⟩,⟨(R Z3047 u115 115),Z7550,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z506,Z5077,Z506,Z506⟩,⟨(R u32 Z1533 32),(R Z6058 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6950,Z2326,Z2326⟩,⟨Z3251,(R Z7709 u89 89),Z3251,Z3251⟩⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,⟨Z1751,Z6390,Z1751,Z1751⟩,⟨(R u48 Z2471 48),Z7249,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3493⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5603,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1977,Z6640,Z1977,Z1977⟩,⟨Z2833,Z7450,Z2833,Z2833⟩,Z3710⟩⟩,⟨⟨⟨Z292,Z4750,Z292,Z292⟩,⟨Z1375,Z5842,Z1375,Z1375⟩,⟨Z2185,(R (R Z6832 u68 68) u89 89),Z2185,Z2185⟩,⟨Z3104,Z7588,Z3104,Z3104⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5139,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1578 32),Z6206,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,(R Z6986 u89 89),Z2344,Z2344⟩,⟨Z3320,Z7750,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5363,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6436,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7271,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3555⟩,⟨⟨(R u118 Z1134 118),Z5671,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u71 Z2021 71),Z6708,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u113 Z2924 113),Z7472,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4908,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1440 96),Z5871,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R Z6850 u68 68),Z2232,Z2232⟩,⟨Z3132,Z7606,Z3132,Z3132⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5184,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),Z6300,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),Z7194,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3376,Z7800,Z3376,Z3376⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5417,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1869 u68 68),(R Z6532 u89 89),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7401,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3616⟩,⟨⟨(R u71 Z1193 71),Z5703,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u112 Z2070 112),(R Z6750 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2976,Z7495,Z2976,Z2976⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5744,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2136,(R Z6789 u68 68),Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z7533,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z486,Z5060,Z486,Z486⟩,⟨(R u85 Z1506 85),(R Z6008 u68 68),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2285 112),(R Z6880 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R Z7690 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z694,Z5260,Z694,Z694⟩,⟨(R u96 Z1657 96),Z6348,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7224,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3446⟩,⟨⟨Z1016,Z5576,Z1016,Z1016⟩,⟨Z1951,Z6596,Z1951,Z1951⟩,⟨Z2795,(R Z7435 u89 89),Z2795,Z2795⟩,Z3670⟩⟩,⟨⟨⟨Z247,Z4496,Z247,Z247⟩,⟨Z1351,Z5797,Z1351,Z1351⟩,⟨Z2170,(R Z6808 u68 68),Z2170,Z2170⟩,⟨Z3052,Z7562,Z3052,Z3052⟩⟩,⟨⟨Z510,Z5100,Z510,Z510⟩,⟨(R u96 Z1547 96),Z6098,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,Z6957,Z2330,Z2330⟩,⟨Z3261,(R Z7716 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5306,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R Z1761 u114 114),Z6398,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2475 112),Z7257,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3500⟩,⟨⟨Z1095,Z5628,Z1095,Z1095⟩,⟨Z2004,Z6648,Z2004,Z2004⟩,⟨(R Z2838 u115 115),Z7454,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3758⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4763,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u75 Z1396 75),Z5855,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2189,(R (R Z6837 u68 68) u89 89),Z2189,Z2189⟩,⟨Z3109,Z7593,Z3109,Z3109⟩⟩,⟨⟨Z565,Z5144,Z565,Z565⟩,⟨(R u32 Z1582 32),Z6220,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2348,Z7002,Z2348,Z2348⟩,⟨Z3328,Z7770,Z3328,Z3328⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5371,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1828,Z6448,Z1828,Z1828⟩,⟨Z2645,Z7276,Z2645,Z2645⟩,Z3561⟩,⟨⟨(R Z1173 u7 7),Z5686,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u48 Z2032 48),(R Z6716 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),Z7478,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3800⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4920,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1450 96),Z5942,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z6855 u68 68),Z2236,Z2236⟩,⟨Z3143,Z7611,Z3143,Z3143⟩⟩,⟨⟨Z648,Z5191,Z648,Z648⟩,⟨(R u32 Z1640 32),Z6312,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),Z7201,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,Z7806,Z3393,Z3393⟩⟩,⟨⟨(R u3 Z944 3),Z5518,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6556,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),Z7405,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3620⟩,⟨⟨(R u32 Z1212 32),Z5707,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),(R Z6755 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,Z7500,Z2984,Z2984⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3877,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1307,Z5748,Z1307,Z1307⟩,⟨Z2144,(R Z6793 u68 68),Z2144,Z2144⟩,⟨Z3029,Z7538,Z3029,Z3029⟩⟩,⟨⟨Z497,Z5065,Z497,Z497⟩,⟨(R Z1515 u89 89),(R Z6020 u68 68),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2302,(R Z6906 u89 89),Z2302,Z2302⟩,⟨Z3211,(R Z7697 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z704,Z5264,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2456 48),(R Z7239 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3455⟩,⟨⟨Z1024,Z5580,Z1024,Z1024⟩,⟨Z1957,Z6608,Z1957,Z1957⟩,⟨Z2802,(R Z7440 u89 89),Z2802,Z2802⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4632,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1356 u89 89),Z5826,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2177,(R Z6812 u68 68),Z2177,Z2177⟩,⟨Z3077,(R Z7579 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z542 75),Z5120,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1557 96),Z6184,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,Z6963,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7729 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u71 Z765 71),Z5339,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u3 Z1772 3),Z6412,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2479 112),Z7262,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3512⟩,⟨⟨(R u85 Z1124 85),Z5636,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u71 Z2010 71),Z6664,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2864 u54 54),Z7460,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4786,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u32 Z1414 32),Z5861,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2219 75),(R Z6841 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3119,Z7597,Z3119,Z3119⟩⟩,⟨⟨(R u75 Z594 75),Z5152,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1602 96),Z6228,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z7008,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,Z7779,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5407,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R Z6502 u89 89),Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),Z7287,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3579⟩,⟨⟨Z1181,Z5694,Z1181,Z1181⟩,⟨(R u48 Z2045 48),(R Z6722 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z7486,Z2959,Z2959⟩,Z3825⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z4939,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1457 96),(R Z5954 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R Z6860 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),Z7616,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z660,Z5211,Z660,Z660⟩,⟨(R u96 Z1645 96),Z6320,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z7207,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z7828,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5525,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z6568,Z1899,Z1899⟩,⟨(R u118 Z2775 118),Z7410,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3637⟩,⟨⟨(R u32 Z1221 32),Z5716,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6760 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R Z7515 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1238 96),Z5731,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,(R Z6780 u68 68),Z2121,Z2121⟩,⟨Z2999,Z7523,Z2999,Z2999⟩⟩,⟨⟨Z472,Z5020,Z472,Z472⟩,⟨Z1482,(R Z5970 u68 68),Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R Z6866 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7627,Z3158,Z3158⟩⟩,⟨⟨(R Z670 u69 69),Z5240,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1650 96),Z6334,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R Z7216 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3432⟩,⟨⟨Z993,Z5531,Z993,Z993⟩,⟨Z1924,Z6574,Z1924,Z1924⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7416,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3654⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3886,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1317,Z5767,Z1317,Z1317⟩,⟨Z2162,(R Z6799 u68 68),Z2162,Z2162⟩,⟨Z3038,Z7545,Z3038,Z3038⟩⟩,⟨⟨Z502,Z5070,Z502,Z502⟩,⟨(R u32 Z1530 32),Z6034,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,Z6944,Z2313,Z2313⟩,⟨Z3248,(R Z7704 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z720,Z5278,Z720,Z720⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6380,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7245 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3467⟩,⟨⟨(R Z1041 u68 68),Z5591,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1968,Z6626,Z1968,Z1968⟩,⟨Z2821,Z7445,Z2821,Z2821⟩,Z3704⟩⟩,⟨⟨⟨Z289,Z4708,Z289,Z289⟩,⟨Z1364,Z5831,Z1364,Z1364⟩,⟨Z2182,(R (R Z6829 u68 68) u89 89),Z2182,Z2182⟩,⟨Z3093,(R Z7585 u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u75 Z554 75),Z5133,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1574 32),Z6200,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2341,Z6969,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7742,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5359,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1812 u115 115),Z6424,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2484 112),Z7268,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3534⟩,⟨⟨(R u85 Z1129 85),Z5661,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u71 Z2018 71),Z6700,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u118 Z2879 118),Z7468,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3769⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z4900,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨(R u32 Z1430 32),Z5868,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R Z6847 u68 68),Z2229,Z2229⟩,⟨(R Z3127 u57 57),Z7603,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z622,Z5172,Z622,Z622⟩,⟨(R u32 Z1627 32),Z6297,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z7189,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,Z7793,Z3357,Z3357⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5414,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1858,(R Z6520 u89 89),Z1858,Z1858⟩,⟨Z2673,Z7292,Z2673,Z2673⟩,Z3613⟩,⟨⟨(R u85 Z1189 85),Z5700,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2064 112),(R Z6729 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7492,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3870,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1245 96),Z5741,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2133,(R Z6785 u68 68),Z2133,Z2133⟩,⟨Z3018,Z7530,Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5057,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u85 Z1500 85),(R Z5992 u68 68),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2279 112),(R Z6873 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3182 u54 54),Z7631,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z678,Z5254,Z678,Z678⟩,⟨(R u96 Z1654 96),Z6342,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z7220,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3437⟩,⟨⟨Z1010,Z5571,Z1010,Z1010⟩,⟨Z1946,Z6590,Z1946,Z1946⟩,⟨Z2789,Z7421,Z2789,Z2789⟩,Z3665⟩⟩,⟨⟨⟨Z160,Z4172,Z160,Z160⟩,⟨Z1348,Z5785,Z1348,Z1348⟩,⟨Z2167,(R Z6804 u68 68),Z2167,Z2167⟩,⟨(R Z3049 u115 115),Z7551,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z507,Z5083,Z507,Z507⟩,⟨(R u32 Z1534 32),Z6080,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z6951,Z2327,Z2327⟩,⟨Z3252,(R Z7711 u89 89),Z3252,Z3252⟩⟩,⟨⟨Z740,Z5303,Z740,Z740⟩,⟨Z1753,Z6392,Z1753,Z1753⟩,⟨(R u112 Z2472 112),Z7250,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3495⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5605,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1989,Z6642,Z1989,Z1989⟩,⟨(R (R Z2834 u115 115) u117 117),Z7451,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3715⟩⟩,⟨⟨⟨Z293,Z4751,Z293,Z293⟩,⟨(R Z1381 u11 11),Z5849,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2186,(R (R Z6833 u68 68) u89 89),Z2186,Z2186⟩,⟨Z3105,Z7589,Z3105,Z3105⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5140,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1579 32),Z6208,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,(R Z6988 u89 89),Z2345,Z2345⟩,⟨Z3322,Z7753,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5368,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z6438,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z7272,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3557⟩,⟨⟨(R u118 Z1139 118),Z5679,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u71 Z2022 71),Z6710,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u113 Z2927 113),Z7473,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4910,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u96 Z1444 96),Z5872,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2233 75),(R Z6852 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3135,Z7608,Z3135,Z3135⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5185,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),(R Z6306 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),Z7195,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,Z7801,Z3378,Z3378⟩⟩,⟨⟨Z936,Z5436,Z936,Z936⟩,⟨(R Z1870 u68 68),Z6540,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7402,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3617⟩,⟨⟨(R u71 Z1194 71),Z5704,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u112 Z2071 112),(R Z6751 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z7497,Z2978,Z2978⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3874,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5745,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2138,(R Z6790 u68 68),Z2138,Z2138⟩,⟨(R (R Z3025 u51 51) u57 57),Z7535,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z488,Z5062,Z488,Z488⟩,⟨(R u85 Z1507 85),(R Z6014 u68 68),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2286 112),(R Z6881 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3201 118),(R Z7691 u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z695,Z5261,Z695,Z695⟩,⟨(R u96 Z1658 96),(R Z6360 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7225,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3447⟩,⟨⟨Z1017,Z5577,Z1017,Z1017⟩,⟨(R u118 Z1953 118),Z6600,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2796,(R Z7436 u89 89),Z2796,Z2796⟩,Z3672⟩⟩,⟨⟨⟨Z261,Z4512,Z261,Z261⟩,⟨Z1353,Z5816,Z1353,Z1353⟩,⟨Z2171,(R Z6809 u68 68),Z2171,Z2171⟩,⟨Z3054,Z7563,Z3054,Z3054⟩⟩,⟨⟨Z511,Z5104,Z511,Z511⟩,⟨(R u96 Z1548 96),Z6174,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,(R Z6960 u89 89),Z2331,Z2331⟩,⟨Z3262,(R Z7719 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u75 (R u71 Z761 71) 75),Z5309,(R u75 (R u71 Z761 71) 75),(R u75 (R u71 Z761 71) 75)⟩,⟨(R Z1762 u114 114),Z6400,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2476 112),Z7258,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3503⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5631,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2006,Z6650,Z2006,Z2006⟩,⟨(R (R Z2839 u115 115) u117 117),Z7455,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3759⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4767,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u75 Z1403 75),Z5856,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2203,(R (R Z6838 u68 68) u89 89),Z2203,Z2203⟩,⟨Z3113,Z7594,Z3113,Z3113⟩⟩,⟨⟨(R Z588 u11 11),Z5145,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),Z6222,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z7003,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7774,Z3331,Z3331⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5372,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,(R Z6496 u89 89),Z1834,Z1834⟩,⟨Z2646,Z7277,Z2646,Z2646⟩,Z3564⟩,⟨⟨(R u85 Z1175 85),Z5689,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2039 48),(R Z6717 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),Z7483,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3820⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z4924,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1451 96),Z5943,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),(R Z6856 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3144,Z7612,Z3144,Z3144⟩⟩,⟨⟨Z650,Z5192,Z650,Z650⟩,⟨(R u32 Z1642 32),Z6314,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z7202,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z7813,Z3394,Z3394⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5520,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6558,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2693 49),Z7407,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3632⟩,⟨⟨(R u32 Z1215 32),Z5712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R Z6756 u68 68),Z2083,Z2083⟩,⟨Z2985,(R Z7512 u89 89),Z2985,Z2985⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u7 7) u11 11),Z3878,(R (R (R u3 Z113 3) u7 7) u11 11),(R (R (R u3 Z113 3) u7 7) u11 11)⟩,⟨Z1309,Z5749,Z1309,Z1309⟩,⟨Z2145,(R (R Z6795 u68 68) u89 89),Z2145,Z2145⟩,⟨Z3031,Z7539,Z3031,Z3031⟩⟩,⟨⟨Z498,Z5066,Z498,Z498⟩,⟨(R u32 Z1520 32),(R Z6022 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,Z6908,Z2308,Z2308⟩,⟨Z3222,(R Z7698 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z705,Z5265,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7240 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3456⟩,⟨⟨Z1030,Z5581,Z1030,Z1030⟩,⟨(R u118 Z1958 118),Z6616,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2807,(R Z7441 u89 89),Z2807,Z2807⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4644,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1357 u89 89),Z5827,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2178,(R Z6814 u68 68),Z2178,Z2178⟩,⟨Z3078,(R Z7580 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u75 Z545 75),Z5121,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1558 96),(R Z6190 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2336,Z6964,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7737,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 (R u71 Z767 71) 75),Z5340,(R u75 (R u71 Z767 71) 75),(R u75 (R u71 Z767 71) 75)⟩,⟨(R u3 Z1774 3),Z6416,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2480 112),Z7263,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3514⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5647,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2014,Z6668,Z2014,Z2014⟩,⟨Z2865,Z7461,Z2865,Z2865⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z4831,(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,⟨(R u32 Z1419 32),Z5864,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2223,(R Z6842 u68 68),Z2223,Z2223⟩,⟨Z3120,Z7598,Z3120,Z3120⟩⟩,⟨⟨(R u75 Z595 75),Z5156,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1603 96),Z6230,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z7010,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,Z7780,Z3339,Z3339⟩⟩,⟨⟨Z920,Z5408,Z920,Z920⟩,⟨Z1846,(R Z6504 u89 89),Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),Z7288,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3589⟩,⟨⟨(R u85 Z1185 85),Z5696,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),(R Z6724 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,Z7487,Z2962,Z2962⟩,Z3827⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),Z4984,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1458 96),(R Z5955 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z6861 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),Z7617,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z665 u69 69),Z5217,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1646 96),Z6322,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z7208,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,Z7829,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5526,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1919 u69 69),Z6569,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 Z2776 118),(R Z7412 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3639⟩,⟨⟨(R u96 Z1229 96),Z5718,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6761 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z7516 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3866,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u96 Z1241 96),Z5732,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2128,(R (R Z6782 u68 68) u89 89),Z2128,Z2128⟩,⟨Z3005,Z7524,Z3005,Z3005⟩⟩,⟨⟨Z475,Z5053,Z475,Z475⟩,⟨Z1485,(R Z5979 u68 68),Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R Z6867 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3179 u54 54),Z7628,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z671,Z5242,Z671,Z671⟩,⟨(R u96 Z1651 96),Z6336,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z7217,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3433⟩,⟨⟨Z999,Z5537,Z999,Z999⟩,⟨Z1925,Z6576,Z1925,Z1925⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7417,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3656⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4104,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1327,Z5781,Z1327,Z1327⟩,⟨Z2164,(R Z6800 u68 68),Z2164,Z2164⟩,⟨Z3041,Z7548,Z3041,Z3041⟩⟩,⟨⟨Z503,Z5071,Z503,Z503⟩,⟨(R u32 Z1531 32),Z6042,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z6946,Z2314,Z2314⟩,⟨Z3249,(R Z7705 u89 89),Z3249,Z3249⟩⟩,⟨⟨Z721,Z5280,Z721,Z721⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6387,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z7247 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3488⟩,⟨⟨(R u85 Z1070 85),Z5597,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u118 Z1969 118),Z6628,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2822,Z7446,Z2822,Z2822⟩,Z3706⟩⟩,⟨⟨⟨Z290,Z4720,Z290,Z290⟩,⟨Z1371,Z5836,Z1371,Z1371⟩,⟨Z2183,(R (R Z6830 u68 68) u89 89),Z2183,Z2183⟩,⟨Z3101,(R Z7586 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z557 75),Z5137,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1575 32),Z6202,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,Z6970,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7745,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5360,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6428,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),Z7269,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3540⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5668,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u71 Z2019 71),Z6704,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2891,Z7470,Z2891,Z2891⟩,Z3771⟩⟩,⟨⟨⟨Z365,Z4903,Z365,Z365⟩,⟨(R u32 Z1431 32),Z5869,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2230 75),(R Z6848 u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3130 u57 57),Z7604,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z628,Z5173,Z628,Z628⟩,⟨(R u32 Z1628 32),Z6298,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),(R Z7191 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,Z7796,Z3372,Z3372⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5415,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1865,(R Z6524 u89 89),Z1865,Z1865⟩,⟨Z2674,Z7398,Z2674,Z2674⟩,Z3614⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),Z5701,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u112 Z2065 112),(R Z6730 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7493,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3871,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1247 96),Z5742,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2134,(R Z6786 u68 68),Z2134,Z2134⟩,⟨(R (R Z3020 u51 51) u57 57),Z7531,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5058,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u85 Z1501 85),(R Z6002 u68 68),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2280 112),(R Z6878 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3184 u54 54),Z7632,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z679,Z5258,Z679,Z679⟩,⟨(R u96 Z1655 96),Z6344,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z7221,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3439⟩,⟨⟨Z1014,Z5574,Z1014,Z1014⟩,⟨(R Z1948 u54 54),Z6592,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2790,Z7422,Z2790,Z2790⟩,Z3666⟩⟩,⟨⟨⟨Z161,Z4212,Z161,Z161⟩,⟨Z1349,Z5787,Z1349,Z1349⟩,⟨Z2168,(R Z6805 u68 68),Z2168,Z2168⟩,⟨(R Z3050 u115 115),Z7553,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z508,Z5091,Z508,Z508⟩,⟨(R u32 Z1535 32),Z6090,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6953,Z2328,Z2328⟩,⟨Z3259,(R Z7712 u89 89),Z3259,Z3259⟩⟩,⟨⟨(R Z747 u11 11),Z5304,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1756,Z6394,Z1756,Z1756⟩,⟨(R u112 Z2473 112),Z7251,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3496⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5606,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1991,Z6644,Z1991,Z1991⟩,⟨(R (R Z2835 u115 115) u117 117),Z7452,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3716⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4755,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1385 u11 11),Z5852,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2187,(R (R Z6835 u68 68) u89 89),Z2187,Z2187⟩,⟨Z3107,Z7590,Z3107,Z3107⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5141,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1580 32),Z6210,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2346,Z6992,Z2346,Z2346⟩,⟨Z3324,Z7765,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5369,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,Z6440,Z1821,Z1821⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z7274,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,Z3559⟩,⟨⟨(R u118 Z1140 118),Z5681,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u71 Z2023 71),Z6712,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u113 Z2930 113),Z7476,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3794⟩⟩,⟨⟨⟨Z379,Z4915,Z379,Z379⟩,⟨(R u96 Z1445 96),(R Z5875 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2234 75),(R Z6853 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3138,Z7609,Z3138,Z3138⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5186,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6308 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z7199,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,Z7802,Z3380,Z3380⟩⟩,⟨⟨Z941,Z5459,Z941,Z941⟩,⟨Z1871,Z6544,Z1871,Z1871⟩,⟨(R (R Z2678 u114 114) u115 115),Z7403,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3618⟩,⟨⟨(R u32 Z1203 32),Z5705,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R (R Z6753 u68 68) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,Z7498,Z2979,Z2979⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3875,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5746,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2141,(R Z6791 u68 68),Z2141,Z2141⟩,⟨Z3026,Z7536,Z3026,Z3026⟩⟩,⟨⟨Z491,Z5063,Z491,Z491⟩,⟨Z1508,(R Z6016 u68 68),Z1508,Z1508⟩,⟨(R u112 Z2287 112),(R Z6883 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3202 118),(R Z7694 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z697,Z5262,Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6361,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),Z7226,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3449⟩,⟨⟨Z1019,Z5578,Z1019,Z1019⟩,⟨Z1955,Z6604,Z1955,Z1955⟩,⟨Z2797,(R Z7437 u89 89),Z2797,Z2797⟩,Z3675⟩⟩,⟨⟨⟨Z262,Z4536,Z262,Z262⟩,⟨(R Z1354 u89 89),Z5823,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2172,(R Z6810 u68 68),Z2172,Z2172⟩,⟨Z3055,Z7565,Z3055,Z3055⟩⟩,⟨⟨(R u75 Z539 75),Z5110,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1549 96),Z6178,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z6961,Z2332,Z2332⟩,⟨Z3264,(R Z7720 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z762 75),Z5335,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1763 u114 114),(R Z6406 u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2477 112),Z7259,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3506⟩,⟨⟨(R Z1121 u54 54),Z5633,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u71 Z2007 71),Z6652,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2840,Z7458,Z2840,Z2840⟩,Z3760⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4773,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u75 Z1406 75),Z5857,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2214 u11 11),(R Z6839 u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3114,Z7595,Z3114,Z3114⟩⟩,⟨⟨(R Z590 u11 11),Z5146,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1600 96),Z6224,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z7006,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,Z7775,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5381,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1843,(R Z6498 u89 89),Z1843,Z1843⟩,⟨Z2647,Z7279,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),Z5690,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u48 Z2041 48),(R Z6718 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,Z7484,Z2946,Z2946⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4926,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1452 96),Z5951,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),(R Z6857 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z7614,Z3147,Z3147⟩⟩,⟨⟨Z651,Z5197,Z651,Z651⟩,⟨(R u96 Z1643 96),Z6316,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z7205,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,Z7815,Z3395,Z3395⟩⟩,⟨⟨Z967,Z5522,Z967,Z967⟩,⟨(R (R Z1896 u5 5) u33 33),Z6560,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),Z7408,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3633⟩,⟨⟨(R u32 Z1218 32),Z5713,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,(R Z6757 u68 68),Z2084,Z2084⟩,⟨Z2988,(R Z7513 u89 89),Z2988,Z2988⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3879,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1312,Z5750,Z1312,Z1312⟩,⟨Z2146,(R Z6796 u68 68),Z2146,Z2146⟩,⟨Z3032,Z7542,Z3032,Z3032⟩⟩,⟨⟨Z499,Z5067,Z499,Z499⟩,⟨(R u32 Z1521 32),(R Z6024 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,Z6932,Z2310,Z2310⟩,⟨Z3228,(R Z7699 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z714,Z5266,Z714,Z714⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R Z7241 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3460⟩,⟨⟨(R Z1036 u68 68),Z5583,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u118 Z1960 118),Z6618,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2809 u51 51),(R Z7442 u89 89),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4648,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1358 u89 89),Z5828,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2179,(R Z6815 u68 68),Z2179,Z2179⟩,⟨Z3080,(R Z7581 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z548 75),Z5122,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1559 96),Z6194,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z6965,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7738,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z777,Z5349,Z777,Z777⟩,⟨(R u3 Z1783 3),Z6418,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2481 112),Z7264,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3528⟩,⟨⟨(R u85 Z1126 85),Z5649,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2015,Z6672,Z2015,Z2015⟩,⟨(R Z2866 u54 54),Z7462,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z4848,(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,⟨(R u32 Z1420 32),Z5865,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2224 75),(R Z6844 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3121,Z7599,Z3121,Z3121⟩⟩,⟨⟨(R Z617 u68 68),Z5158,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1605 96),Z6232,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z7013,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3340,Z7781,Z3340,Z3340⟩⟩,⟨⟨Z921,Z5410,Z921,Z921⟩,⟨Z1847,(R Z6506 u89 89),Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),Z7289,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3591⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),Z5697,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u48 Z2050 48),(R Z6725 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z7488,Z2965,Z2965⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4986,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,(R Z5956 u68 68),Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z6862 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),Z7619,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z666 u69 69),Z5224,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1647 96),Z6324,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z7211,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3417,Z7831,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5528,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6570,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 Z2780 118),Z7413,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3641⟩,⟨⟨(R u96 Z1232 96),Z5720,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z6762 u68 68),Z2110,Z2110⟩,⟨(R Z2996 u114 114),(R Z7518 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32675 ok32675)
