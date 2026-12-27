import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s39938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700960) (lf 8707655917696434176020) (lf 57349)) (node (lf 123708011454621) (lf 6641530511643681980440) (lf 103360401817660) (lf 123708011454621)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (node (lf 13134568226422340206628) (lf 1062952878165819452) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 95118293082253) (lf 3260721) (lf 8707655920994969059354) (lf 95118293082253)) (node (lf 26940786647049) (lf 7896161310237346398232) (lf 129749754937438) (lf 26940786647049)) (node (lf 139101174472885) (lf 9150666023434607001652) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835670185) (lf 720650711867850760) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5838659603) (lf 3309929) (lf 1062937480237989920) (lf 5838659603)) (node (lf 90673421238057828838834188) (lf 9150449837458353291292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569869) (lf 963862688898400296) (lf 8117360119431282688042) (lf 51131384569869)) (node (lf 106114751766697) (lf 8264952085320225423400) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120770585) (lf 1112518859728715788) (lf 8120770585) (lf 8120770585)) (node (lf 114852675792886373586534460) (lf 9445579719443640451084) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 990873288056635412) (lf 2483101701)) (node (lf 11208532131) (lf 7084306412609045069848) (lf 1044938474623057980) (lf 11208532131)) (node (lf 94905178124558541550665770) (lf 8412724198492798189612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 61029942616135) (lf 12013387856) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456909) (lf 3244349) (lf 84669777969178) (lf 11879456909)) (node (lf 101716705222793) (lf 9371954879332323426328) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362592287) (lf 8265096213702441074752) (lf 4362592287) (lf 4362592287)) (node (lf 1135039063399366828) (lf 6936741458422261956616) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1677893641) (lf 3375481) (lf 8707908125872637149216) (lf 1677893641)) (node (lf 130304007577741) (lf 9298239962830412316700) (lf 130304007577741) (lf 130304007577741)) (node (lf 663565) (lf 9372026976508780085344) (lf 663565) (lf 663565)) (node (lf 8121131061) (lf 693631314737446924) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682637) (lf 864790094165835828) (lf 1044928579018293290) (lf 121506840682637)) (node (lf 434227) (lf 8855301938875533361192) (lf 434227) (lf 434227)) (node (lf 138553297895580) (lf 98416223698964) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513899808129212) (lf 8707854071681992327180) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122439) (lf 3162395) (lf 1153002877058138132) (lf 1122439)) (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 1062970465587003462) (lf 88255274414891845003001860)) (node (lf 35738222026797) (lf 8265006131814288850990) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642343) (lf 630578719991365640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 3244369) (lf 738678306127511584) (lf 14161191059)) (node (lf 1342104577746755618) (lf 8855193845887406506012) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 35738221944865) (lf 9150666030031676768320) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129856913489) (lf 846751501434454024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437673615379) (lf 702645114417414168) (lf 792723701753053220) (lf 32437673615379)) (node (lf 11142328850567594852390) (lf 7896161313535881281566) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14295916693) (lf 806234502379896840) (lf 14295916693) (lf 14295916693)) (node (lf 974935) (lf 6493992581253686394892) (lf 974935) (lf 974935))) (node (node (lf 10805829787) (lf 1135012668878323776) (lf 8707709976285125509168) (lf 10805829787)) (node (lf 103916265447573) (lf 8855446054063609479208) (lf 103916265447573) (lf 103916265447573)) (node (lf 8657838175) (lf 98417028759584) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841401) (lf 693635712783958036) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 84122371432581) (lf 3260709) (lf 8560027925209495666714) (lf 84122371432581)) (node (lf 8412526040113757855876) (lf 8855247886883911794712) (lf 140746079060048) (lf 8412526040113757855876)) (node (lf 68723570810925) (lf 7896107282434980642868) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807456308923179341512744) (lf 8559955857719852957704) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371656237060) (lf 3244383) (lf 792721501656055840) (lf 83418980840616371656237060)) (node (lf 33538124898341) (lf 7896017197248293535772) (lf 33538124898341) (lf 33538124898341)) (node (lf 7121298999747529801888) (lf 9298239987019668127816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141303419347177) (lf 1044909887320621064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537319477275) (lf 774704907478728732) (lf 1044925280483409956) (lf 33537319477275)) (node (lf 62125695672361) (lf 8855211866882985787432) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167513) (lf 806241099718197260) (lf 5839167513) (lf 5839167513)) (node (lf 8523849851) (lf 6936768482219049484300) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756950164884652056) (lf 1117015862554853472) (lf 8560280138883256778800) (lf 10625756950164884652056)) (node (lf 1466535) (lf 7084333445201925619756) (lf 1466535) (lf 1466535)) (node (lf 17181712604) (lf 135801095192618) (lf 17181712604) (lf 17181712604)) (node (lf 70926084087873) (lf 738671709057744916) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 286727) (lf 9482770504547611443392) (lf 846758099175309332) (lf 286727)) (node (lf 123708011454609) (lf 7895909108658213191704) (lf 1153024867290366012) (lf 123708011454609)) (node (lf 12953526441) (lf 8486403088396713525292) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681061) (lf 120958292295750) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 94568470151309) (lf 3424565) (lf 8117414153830718210074) (lf 94568470151309)) (node (lf 57727649128457) (lf 8265105198911463276568) (lf 57727649128457) (lf 57727649128457)) (node (lf 103915996946589) (lf 8265006138411358617658) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941613) (lf 8707583853505326350344) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3211631) (lf 87967239110688) (lf 14429659287)) (node (lf 130304007577771) (lf 9150485866255372320796) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028807) (lf 8855464093750886432854) (lf 7047028807) (lf 7047028807)) (node (lf 2023651) (lf 6936642381429482881036) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638235) (lf 810742500590780460) (lf 846770193132126250) (lf 103914654638235)) (node (lf 132504104607917) (lf 9297969753449839362088) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449651839000) (lf 1153057303689166860) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 139105067180221) (lf 1044912086343794700) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 81371243085844) (lf 9463472261)) (node (lf 15235113123) (lf 8264898033328603856920) (lf 8707908141265799938108) (lf 15235113123)) (node (lf 103916399583387) (lf 8855473077860397006892) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798886) (lf 1062970470351863900) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 88520417976457) (lf 3350935) (lf 990876587799576602) (lf 88520417976457)) (node (lf 6789194545579406164104) (lf 9298239960631389061144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8523341871) (lf 8486466149786613104704) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 765686709752250376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954929289) (lf 3506553) (lf 1153009474127904800) (lf 88520954929289)) (node (lf 130304812884109) (lf 9372080982320913285148) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756680) (lf 9150621013826612281444) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114405) (lf 6272613637970259607564) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730837) (lf 1035926880006225972) (lf 990885382818857002) (lf 121508719730837)) (node (lf 1482931) (lf 8265042157312772997160) (lf 1482931) (lf 1482931)) (node (lf 69825498701855) (lf 806241100657721370) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023824991) (lf 1062926485121908748) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 1368199) (lf 3293467) (lf 720660608143589402) (lf 1368199)) (node (lf 125905692565667) (lf 6641611576436974796824) (lf 129749620604998) (lf 125905692565667)) (node (lf 33539064504349) (lf 8855473078959908634670) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500754985) (lf 8707493781512778776584) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1220629) (lf 3178841) (lf 6494019613846566944800) (lf 1220629)) (node (lf 102815948431523) (lf 6641602571436743295004) (lf 102815948431523) (lf 102815948431523)) (node (lf 70922862469153) (lf 9372062987713613070400) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129856716849) (lf 8560136001704948105224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1270046982634954770) (lf 783709907710230552) (lf 846766896207855652) (lf 1270046982634954770)) (node (lf 12819243183) (lf 8855446048566051340318) (lf 12819243183) (lf 12819243183)) (node (lf 16443416725) (lf 98415418064904) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 738667311011233804) (lf 2023639) (lf 2023639))) (node (node (lf 12819095707) (lf 963886878154211412) (lf 96763332050992) (lf 12819095707)) (node (lf 6936804533563976614036) (lf 8486529186987256873000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 70925010329633) (lf 1062947929088426016) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808609) (lf 6272613642368306118676) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 92919001391241) (lf 3162411) (lf 6936741468317866606618) (lf 92919001391241)) (node (lf 6912598055) (lf 8264979098121896673304) (lf 129749754937424) (lf 6912598055)) (node (lf 95509714830349899919622172) (lf 8265105214304626065460) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 132506789404873) (lf 6051225685288554807304) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525703317) (lf 3514795) (lf 9445525687243228184608) (lf 117108525703317)) (node (lf 59927477723179) (lf 9150395794262824747036) (lf 59927477723179) (lf 59927477723179)) (node (lf 9445602264933327044768) (lf 9372081006510169096264) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140753663525096) (lf 990866691121184776) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 51129237069845) (lf 963856091828633628) (lf 990882084283973668) (lf 51129237069845)) (node (lf 91882494649641645491191848) (lf 6641611585233067819048) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120885321) (lf 76971183071244) (lf 8120885321) (lf 8120885321)) (node (lf 16980598971) (lf 792710506539778060) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631641) (lf 1080990364070707302) (lf 1044931877553291312) (lf 88521357631641)) (node (lf 2023615) (lf 7379508371979579588652) (lf 2023615) (lf 2023615)) (node (lf 140752589652128) (lf 98418102419504) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358904001) (lf 9445471637450629873684) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 846758101188575252) (lf 1204357)) (node (lf 8265006124671624741008) (lf 8855139800492854706200) (lf 1062952873400860732) (lf 8265006124671624741008)) (node (lf 16711622825) (lf 8486457131592242069548) (lf 16711622825) (lf 16711622825)) (node (lf 16443580645) (lf 120958292295760) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187975) (lf 3408183) (lf 84667764621338) (lf 1187975)) (node (lf 128104984289447) (lf 9150548914451132366872) (lf 128104984289447) (lf 128104984289447)) (node (lf 7084401006900703232156) (lf 8855446063959214129210) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104396091621) (lf 6936714436824497684488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429708439) (lf 3342703) (lf 1153009474127659040) (lf 14429708439)) (node (lf 103915460059277) (lf 8855401011470265925660) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416009) (lf 9298239994716249522262) (lf 5436416009) (lf 5436416009)) (node (lf 2056403) (lf 666609716973174796) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230805) (lf 963864887921655852) (lf 8707709972986590625834) (lf 121506572230805)) (node (lf 132504104607889) (lf 9150422822457658785832) (lf 132504104607889) (lf 132504104607889)) (node (lf 12839492374438441811996) (lf 806237801720135700) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653501) (lf 990868890010124300) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 8707854076080038838292) (lf 10000375941)) (node (lf 29140078338083) (lf 9297915701458217795608) (lf 120952453726278) (lf 29140078338083)) (node (lf 138001260044443) (lf 9372026947921477763116) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108013067185963174) (lf 127550731649075) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 792721505079361672) (lf 3211591) (lf 1062934181837635610) (lf 792721505079361672)) (node (lf 8560118009301034123400) (lf 6420223628153316507676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953575583) (lf 9371909865326282195008) (lf 12953575583) (lf 12953575583)) (node (lf 13503584177088541540398) (lf 792708305905909768) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 765702102915039268) (lf 6789122479188201341064)) (node (lf 8707709976289488486540) (lf 7895981169550786134046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 9372063014101892137072) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 720652911562194956) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939732) (lf 1008908580776837178) (lf 8707908131370195288106) (lf 8117414157133615939732)) (node (lf 1482805) (lf 9298059825442386935848) (lf 1482805) (lf 1482805)) (node (lf 1576329145255452702) (lf 98416626106394) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 115457138711704186634747966) (lf 1044912086746726412) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740205143286557491204) (lf 3211553) (lf 8707583863400931000346) (lf 9740205143286557491204)) (node (lf 125906229469349) (lf 8855220865286147522584) (lf 120952588042320) (lf 125906229469349)) (node (lf 68723570860061) (lf 8855274923874838855732) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 5903624711100845686792) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46731190542357) (lf 3342681) (lf 8117333092335960277024) (lf 46731190542357)) (node (lf 102266259734699) (lf 7895981168451274506268) (lf 102266259734699) (lf 102266259734699)) (node (lf 106115691323553) (lf 8486466154184659615816) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084186193) (lf 74772159971336) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 837756402579759250) (lf 900803498022076440) (lf 990882084149575716) (lf 837756402579759250)) (node (lf 1450033) (lf 6420241649148895789096) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 1062947927477813256) (lf 6376054855) (lf 6376054855)) (node (lf 113643749955258445950943288) (lf 6936741460621285212172) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 35736342749213) (lf 1008923973939626070) (lf 1153018270220599344) (lf 35736342749213)) (node (lf 9002857884217955877012) (lf 8855473075661373751336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 70925010313297) (lf 98417297195044) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 8560009907512451268628) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 8707628899397204787226) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 8855301930079440338968) (lf 1062970465587019868) (lf 15503532199)) (node (lf 139101174472891) (lf 9150548929844295155764) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506789388489) (lf 8117261021547782684680) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6641530511650192507012) (lf 3424613) (lf 846764697184600096) (lf 6641530511650192507012)) (node (lf 59926672416805) (lf 8264979100320919928860) (lf 59926672416805) (lf 59926672416805)) (node (lf 14228717700) (lf 8855446078252865290324) (lf 14228717700) (lf 14228717700)) (node (lf 140753663492272) (lf 1044909887320735752) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 33537319477269) (lf 963857191340261406) (lf 1044925280483524644) (lf 33537319477269)) (node (lf 97318524526761) (lf 8855220874082240544808) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967253) (lf 990868890009886732) (lf 8120967253) (lf 8120967253)) (node (lf 70926889492573) (lf 9445525676248111906828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863954585) (lf 1144046256412147824) (lf 8707908134668730171440) (lf 123705863954585)) (node (lf 9076653869361316282518) (lf 8855247897879028072492) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15369789603) (lf 98418102616112) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 765693306822017044) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 81370169262100) (lf 1335443)) (node (lf 2885984291) (lf 6346436649659320827928) (lf 8560280145480326545468) (lf 2885984291)) (node (lf 33539064422427) (lf 8486466138791496826924) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906676901) (lf 127555362160720) (lf 15906676901) (lf 15906676901))) (node (node (lf 1433759) (lf 3440955) (lf 990876586591518746) (lf 1433759)) (node (lf 128104984289445) (lf 8486511163792654336024) (lf 128104984289445) (lf 128104984289445)) (node (lf 9298010295745849426076) (lf 9298239979323086733370) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138554573168868) (lf 738665111987978248) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 18143619768341) (lf 3391859) (lf 990879886334459936) (lf 18143619768341)) (node (lf 97318390243469) (lf 9371954881531346681884) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 8855473106447699329120) (lf 15638012041) (lf 15638012041)) (node (lf 1728691) (lf 9445399575458545303564) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 1116987275252531244) (lf 1062942977796128810) (lf 88521223348365)) (node (lf 8855301943827497320592) (lf 7822284270745919422504) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103053717661) (lf 98416223453204) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 76973196574732) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1220741) (lf 3195157) (lf 81371243200532) (lf 1220741)) (node (lf 55528894341157) (lf 7084324427007554584600) (lf 7382630470) (lf 55528894341157)) (node (lf 9224218816401005428890) (lf 7084360467899201519662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454243941) (lf 6272523563778688778248) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5570207763) (lf 3342663) (lf 6936714450018637217824) (lf 5570207763)) (node (lf 32438747488291) (lf 7379454319987958022172) (lf 32438747488291) (lf 32438747488291)) (node (lf 17114325179) (lf 9150593972437638709312) (lf 17114325179) (lf 17114325179)) (node (lf 70926084202605) (lf 8560081958509419560968) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 828750302635278472) (lf 3359103) (lf 792723699739787300) (lf 828750302635278472)) (node (lf 61026184060971) (lf 8486285987109820284958) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241820693) (lf 806221308240166920) (lf 6241820693) (lf 6241820693)) (node (lf 16443416757) (lf 8707583855704349605900) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 963875883037933632) (lf 846773491667009584) (lf 1302559)) (node (lf 64325524299797) (lf 8486466136592473571368) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332690051153) (lf 806234503990509600) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153061709118619838) (lf 1152998479011627020) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 9740205152083657170948) (lf 3326241) (lf 6936714446720102334490) (lf 9740205152083657170948)) (node (lf 8412526040113757855906) (lf 7896017195049270280216) (lf 1153042459476590672) (lf 8412526040113757855906)) (node (lf 35738221912093) (lf 8265006135112823734324) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642313) (lf 6936642379230459625480) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 6936768493214165762080) (lf 83418980732527781374738436)) (node (lf 26941055131685) (lf 8855220867485170778140) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197728417) (lf 9150593976835685220424) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084153393) (lf 74774173237256) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 102265185853586) (lf 1080947483117223960) (lf 90167336026148) (lf 102265185853586)) (node (lf 35737416622121) (lf 7379472340983537303592) (lf 35737416622121) (lf 35737416622121)) (node (lf 135254360342678) (lf 806232303625043980) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410315284664) (lf 765688908775505932) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 1117010364996714582) (lf 1062946276331094064) (lf 53330676293663)) (node (lf 1515687) (lf 9372026945722454507560) (lf 1515687) (lf 1515687)) (node (lf 6510223393) (lf 1112518861339328548) (lf 6510223393) (lf 6510223393)) (node (lf 70926889525313) (lf 6493992585651732906004) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 7379454317793767399558) (lf 3522863) (lf 792718202181648410) (lf 7379454317793767399558)) (node (lf 1384489) (lf 8265042148516679974936) (lf 1044956067211837532) (lf 1384489)) (node (lf 139100906021037) (lf 9150593965840568942644) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474212521) (lf 6051252706886319079432) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957683957892) (lf 3457383) (lf 9445579730438756728864) (lf 7822230220957683957892)) (node (lf 33538124849165) (lf 7896071240443822080028) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687899719) (lf 9150666041026793046100) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007715) (lf 1044909887723470856) (lf 1007715) (lf 1007715))) (node (node (lf 51131384602653) (lf 810740301567524904) (lf 8707908128071660404772) (lf 51131384602653)) (node (lf 132503030849705) (lf 6862999535715749363752) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 135799082041356) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419804) (lf 846753702068322316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677893785) (lf 5829873772398985314328) (lf 9445795912016963928112) (lf 106113677893785)) (node (lf 4362543129) (lf 8855274919476792344620) (lf 4362543129) (lf 4362543129)) (node (lf 59930162520101) (lf 103366106153020) (lf 59930162520101) (lf 59930162520101)) (node (lf 141303956250849) (lf 792714903646765076) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700928) (lf 792714905660030996) (lf 155653)) (node (lf 106113677861009) (lf 7084252369413516525592) (lf 1044938474622861372) (lf 106113677861009)) (node (lf 12416622761) (lf 9150449846254446313516) (lf 12416622761) (lf 12416622761)) (node (lf 13134604257418583777316) (lf 1112518862949941308) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 774704907479523460) (lf 3309873) (lf 792718204194914330) (lf 774704907479523460)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 1062977062791118952) (lf 57727649128485)) (node (lf 106115557073053) (lf 9298239976024551850036) (lf 106115557073053) (lf 106115557073053)) (node (lf 9150666052579048063176) (lf 720650712538939400) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893331) (lf 3195245) (lf 87968312770592) (lf 10268893331)) (node (lf 97318390292645) (lf 8265042150715703230492) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 9298167937122211463254) (lf 5436416071) (lf 5436416071)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 85837127663781805736280084) (lf 1080956279210246184) (lf 792726999214194730) (lf 85837127663781805736280084)) (node (lf 97318390276241) (lf 8486313014205142695976) (lf 97318390276241) (lf 97318390276241)) (node (lf 12691900407449786155080) (lf 98415686828044) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141304224768237) (lf 76971183226892) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 81370169344020) (lf 1409392645)) (node (lf 11476967587) (lf 7379454317788934766616) (lf 1062952873400975420) (lf 11476967587)) (node (lf 94905178124558541550665754) (lf 8855446056262632734764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731273252903) (lf 16576790608) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715081) (lf 3277117) (lf 1153006175592775706) (lf 10805715081)) (node (lf 128105521225897) (lf 8855464059666025971736) (lf 128105521225897) (lf 128105521225897)) (node (lf 4228341791) (lf 8486457142587358347328) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574823) (lf 765686708141637640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214797321) (lf 3408249) (lf 1044923081863004192) (lf 2214797321)) (node (lf 103915460010125) (lf 9372026939125384740892) (lf 103915460010125) (lf 103915460010125)) (node (lf 893021) (lf 9298276029010826690656) (lf 893021) (lf 893021)) (node (lf 8389566565) (lf 8559982881516640485388) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719763613) (lf 900818891184865332) (lf 1062942977796210730) (lf 121508719763613)) (node (lf 483379) (lf 9150449844055423057960) (lf 483379) (lf 483379)) (node (lf 1135030266232471708) (lf 806232304564568090) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9335178535360133824700) (lf 990868891218182156) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3195163) (lf 6051252716781923729434) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 8486276976612030644248) (lf 120953661784134) (lf 88255274414894044026257412)) (node (lf 35738222026781) (lf 8855337970971087274030) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454243913) (lf 8117197971152999383048) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403111059) (lf 3260753) (lf 8560027928508030550048) (lf 10403111059)) (node (lf 1342104577880973346) (lf 9150341751067296202780) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 70922862567473) (lf 9298239982621621616704) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856913457) (lf 846751502105542664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404224882845128286226) (lf 711652313672171544) (lf 846766894597242916) (lf 10404224882845128286226)) (node (lf 97318524510375) (lf 9150539910550412492830) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482325) (lf 806237800914829320) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 738667309400621068) (lf 2040055) (lf 2040055))) (node (node (lf 10805829783) (lf 1144019868133081152) (lf 9445579739234849751088) (lf 10805829783)) (node (lf 101716973625493) (lf 9150593959243499175976) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338081) (lf 87968916832288) (lf 6510338081) (lf 6510338081)) (node (lf 70927023841393) (lf 8707556838504631844884) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 92918464454789) (lf 3309861) (lf 8707601877799440515098) (lf 92918464454789)) (node (lf 1368103) (lf 9150395792063801491480) (lf 1062977062656868432) (lf 1368103)) (node (lf 68723570810909) (lf 8486403092794760036404) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751488355205487591464) (lf 8707529810309797806088) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 99516071190675) (lf 3277151) (lf 8560081971703559094304) (lf 99516071190675)) (node (lf 24741897609229) (lf 8264952078723155656732) (lf 24741897609229) (lf 24741897609229)) (node (lf 9445602264933595545776) (lf 9372026963314640552008) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057856689) (lf 1062924286098538504) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51129505521691) (lf 810733704497758236) (lf 1062939679261327396) (lf 51129505521691)) (node (lf 62126769446957) (lf 9150359772062875484200) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272585) (lf 846775145632071692) (lf 6510272585) (lf 6510272585)) (node (lf 8389615675) (lf 792710504929165324) (lf 8389615675) (lf 8389615675))) (node (node (lf 87046201075363972919820312) (lf 1135030261064368224) (lf 8707854091473201627184) (lf 87046201075363972919820312)) (node (lf 1466519) (lf 8855220876281263800364) (lf 1466519) (lf 1466519)) (node (lf 15101296800) (lf 990890335721455658) (lf 15101296800) (lf 15101296800)) (node (lf 116061638501487749844697152) (lf 8560027921910960783380) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 286739) (lf 9482761497348356702400) (lf 8117414150532183326740) (lf 286739)) (node (lf 7084274890716363292816) (lf 8264843990133075312664) (lf 990895278289190972) (lf 7084274890716363292816)) (node (lf 12953526425) (lf 8855337969871575646252) (lf 12953526425) (lf 12953526425)) (node (lf 15369789605) (lf 12013256774) (lf 15369789605) (lf 15369789605))) (node (node (lf 94568470126724) (lf 3506485) (lf 8707709964190497603610) (lf 94568470126724)) (node (lf 89464347826477860678582308) (lf 8412679151501408124952) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 139100905971885) (lf 8855301948771138011194) (lf 139100905971885) (lf 139100905971885)) (node (lf 68727060930661) (lf 720650714552205320) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671546515) (lf 3244399) (lf 1044923081460154400) (lf 10671546515)) (node (lf 103915460059301) (lf 9298059818845317169180) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528713) (lf 8855473100950141190230) (lf 4899528713) (lf 4899528713)) (node (lf 2023635) (lf 666609715362562060) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682651) (lf 864785696119324716) (lf 846770193803214890) (lf 121506840682651)) (node (lf 132503030833297) (lf 9371756729744811786280) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810525) (lf 806229005626982420) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 1062926485121712140) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 1153002877057892372) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 8486258962213521129496) (lf 1044938475025793084) (lf 8338730055520019054755)) (node (lf 138001394393259) (lf 9371981911925203976236) (lf 138001394393259) (lf 138001394393259)) (node (lf 108203214782563847118569510) (lf 120958292443228) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 97316510998665) (lf 3440961) (lf 1062934181703303194) (lf 97316510998665)) (node (lf 8560118009301034123428) (lf 9372026936926361485336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8523341855) (lf 8855401031261475225664) (lf 8523341855) (lf 8523341855)) (node (lf 1648386740367253606) (lf 8560054936911655288840) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 88520954912905) (lf 3187075) (lf 765702101304426532) (lf 88520954912905)) (node (lf 6936768500368374268044) (lf 6641584558137745408030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 9150666049822886068324) (lf 5839151123) (lf 5839151123)) (node (lf 16712114389) (lf 6493974566855176880140) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 1080962876280012852) (lf 8560280135584721895466) (lf 121508719730829)) (node (lf 1532083) (lf 8486403086197690269736) (lf 1532083) (lf 1532083)) (node (lf 69825364418591) (lf 846775146571595802) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 76973196689420) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1122313) (lf 3326235) (lf 8117288053041151606810) (lf 1122313)) (node (lf 125906229436579) (lf 7822203197156533583896) (lf 1062977062656868422) (lf 125906229436579)) (node (lf 68723570860085) (lf 9298239972726016966702) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273269289) (lf 630578722004631560) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 29138736029715) (lf 3211609) (lf 6936741471616401489952) (lf 29138736029715)) (node (lf 102816082649251) (lf 6862963500321660567580) (lf 102816082649251) (lf 102816082649251)) (node (lf 96718788228421268288241696) (lf 9372081002112122585152) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70926084186217) (lf 8707709954294892953608) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 87421711769747) (lf 810731505474502680) (lf 8707709969688055742500) (lf 87421711769747)) (node (lf 11745452199) (lf 8855473070163815612446) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269653364884) (lf 98415418146824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 8560027917512914272268) (lf 2039929) (lf 2039929))) (node (node (lf 855771900802187414) (lf 1008922874427998292) (lf 1044931877553094704) (lf 855771900802187414)) (node (lf 9002857885867424759972) (lf 8855464068462118993960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321745) (lf 806237802793877540) (lf 6510321745) (lf 6510321745)) (node (lf 70927023808577) (lf 6493974571253223391252) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110511187435657) (lf 3195179) (lf 765696603746287642) (lf 110511187435657)) (node (lf 11342766243) (lf 7822284261949826400280) (lf 1153051255569743952) (lf 11342766243)) (node (lf 95509714830349899516968988) (lf 8412679166894570913844) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506789404841) (lf 6493947543058389352456) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516071190661) (lf 3309923) (lf 846764695573987360) (lf 99516071190661)) (node (lf 59926403964941) (lf 9297969746852769595420) (lf 59926403964941) (lf 59926403964941)) (node (lf 9445602263833815416992) (lf 8265105231896812109908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153054011597586608) (lf 8560280116893024223240) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 33537051025421) (lf 1035913685866692636) (lf 8560280132286187012132) (lf 33537051025421)) (node (lf 11216124826914795126824) (lf 7084333443002902364200) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839069209) (lf 98415686582284) (lf 5839069209) (lf 5839069209)) (node (lf 17114816699) (lf 8560081960708442816524) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910173) (lf 1117019161089736806) (lf 1062946276331208752) (lf 106113677910173)) (node (lf 1368215) (lf 7896017206044386557996) (lf 1368215) (lf 1368215)) (node (lf 6913040483) (lf 98418102501424) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 765693305211404308) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 9445579723841686962196) (lf 1335429)) (node (lf 8265006124671490523280) (lf 6198817661073102192664) (lf 103361475641404) (lf 8265006124671490523280)) (node (lf 16711622809) (lf 8855392013067104190508) (lf 16711622809) (lf 16711622809)) (node (lf 15638241445) (lf 135804450734160) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353873) (lf 3424567) (lf 84668704145434) (lf 11745353873)) (node (lf 128104447402121) (lf 9298122867041077215256) (lf 128104447402121) (lf 128104447402121)) (node (lf 9298023808194401697964) (lf 9298167921729048674362) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132507057823917) (lf 738665110377365512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3408241) (lf 990879885260718112) (lf 14429642887)) (node (lf 130304812884139) (lf 8486511165991677591580) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874249) (lf 9372026971011221946454) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056371) (lf 8559955859918876213260) (lf 2056371) (lf 2056371))) (node (node (lf 103914386186381) (lf 1008900884195442732) (lf 93463857643562) (lf 103914386186381)) (node (lf 7084346957107568115856) (lf 9297996775047603634216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139103322218709) (lf 806241100255068180) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224522429) (lf 76972122832908) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 990873289264693268) (lf 11074117765)) (node (lf 29140078370853) (lf 9371702677753190219800) (lf 6308888646) (lf 29140078370853)) (node (lf 7010609527555859234970) (lf 9298276000423524368428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 135255501365414) (lf 5460866824533992112136) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 1204243) (lf 3227975) (lf 9445795899922336022554) (lf 1204243)) (node (lf 8560118009301034107016) (lf 6641584557038233780252) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 17114341567) (lf 8412724209487914467392) (lf 17114341567) (lf 17114341567)) (node (lf 1648386740300070958) (lf 792708306576998408) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 720660063086346376) (lf 3416479) (lf 8707628904894762926116) (lf 720660063086346376)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117661972979858) (lf 9372081028500401651824) (lf 117661972979858) (lf 117661972979858)) (node (lf 16980549813) (lf 8117288045344570212364) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615939724) (lf 1080966174814896186) (lf 1044928579421143082) (lf 8117414157133615939724)) (node (lf 33538930286613) (lf 7896161319033439420456) (lf 33538930286613) (lf 33538930286613)) (node (lf 1576329145188270110) (lf 84670381948954) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 115457138711704186634616894) (lf 9445777877827245113356) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205152082650513412) (lf 3244321) (lf 720660610156855322) (lf 9740205152082650513412)) (node (lf 99517413499013) (lf 6862999526919656341528) (lf 1044956066809086032) (lf 99517413499013)) (node (lf 35738221977645) (lf 9297996781644673400884) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500738633) (lf 6051198663690790535176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801155093) (lf 3178845) (lf 8560054950105794822176) (lf 46732801155093)) (node (lf 102266125508770) (lf 8855211860285916020764) (lf 102266125508770) (lf 102266125508770)) (node (lf 106115557171361) (lf 8855401035659521736776) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084186161) (lf 990866690986786824) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86871888846994) (lf 954846693550620696) (lf 90166262284324) (lf 86871888846994)) (node (lf 26941189365801) (lf 6641602578033813061672) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839052823) (lf 98415418392584) (lf 5839052823) (lf 5839052823)) (node (lf 141303956185273) (lf 765688907164893196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528793629) (lf 1026938372449140822) (lf 990888681219424304) (lf 53328528793629)) (node (lf 93696104730989123072213014) (lf 9150620980841263448104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555735073) (lf 990890335318802468) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590897) (lf 8707583860102396117012) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 7379382255801213173892) (lf 3326251) (lf 765696606430642202) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 9298023787849274884120) (lf 120953661800540) (lf 15503515811)) (node (lf 103916399665325) (lf 8412724202890844700724) (lf 103916399665325) (lf 103916399665325)) (node (lf 132506789388457) (lf 8559982879317617229832) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822122132367603810436) (lf 3457381) (lf 8560136014899087638560) (lf 7822122132367603810436)) (node (lf 33538393350157) (lf 8855274910680699322396) (lf 33538393350157) (lf 33538393350157)) (node (lf 15302459524) (lf 9150593983432754987092) (lf 15302459524) (lf 15302459524)) (node (lf 1153054011597586608) (lf 1062924286098653192) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 51129505521685) (lf 1080950781652107294) (lf 1062939679261442084) (lf 51129505521685)) (node (lf 106114751783085) (lf 9150368779262130241576) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256153) (lf 990890333708189708) (lf 6510256153) (lf 6510256153)) (node (lf 70926889492541) (lf 846753700457709580) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677910161) (lf 1135043455203901560) (lf 1044931877956026416) (lf 106113677910161)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 1062947930162167856) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686305) (lf 8707628896098669903892) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 89070240841860) (lf 3547567) (lf 1044916484390305812) (lf 89070240841860)) (node (lf 6644080675) (lf 6420223625954293252120) (lf 8707854098070271393852) (lf 6644080675)) (node (lf 67624059232299) (lf 8855401020266358947884) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443547813) (lf 135805256138832) (lf 16443547813) (lf 16443547813))) (node (node (lf 95668115996806) (lf 3522875) (lf 84668704227354) (lf 95668115996806)) (node (lf 101716168319113) (lf 8855446045267516456984) (lf 101716168319113) (lf 101716168319113)) (node (lf 9298023808193998979228) (lf 9372026955618059157562) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131957302001836) (lf 8560027915313891016712) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 18143619768329) (lf 3424627) (lf 9445723845626832846880) (lf 18143619768329)) (node (lf 130304007577765) (lf 8855473069064303984668) (lf 130304007577765) (lf 130304007577765)) (node (lf 15570903176) (lf 9150621011627589025888) (lf 15570903176) (lf 15570903176)) (node (lf 9224480056518695862450) (lf 5903651734897633214476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914654638229) (lf 1144008873016803372) (lf 93465870909482) (lf 103914654638229)) (node (lf 8855301943827497287824) (lf 7896071247040891846696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 138553499295956) (lf 990890334245060628) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104127525053) (lf 1152998479011381260) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1351813) (lf 3227925) (lf 8707908119275567382548) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 7379472332187444281368) (lf 140746078945350) (lf 88253503491431971867082756)) (node (lf 9224227823600260169882) (lf 8855247898978539700270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755045) (lf 6493884492663606050824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 82814444134824463330082835) (lf 3490121) (lf 738678304516898848) (lf 82814444134824463330082835)) (node (lf 10994520702001000833058) (lf 7895963154052764991516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (node (lf 62129856946257) (lf 8707655911099364409352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 828750302635262088) (lf 3383707) (lf 8117360116132747804708) (lf 828750302635262088)) (node (lf 61026049810471) (lf 8855247890182446678046) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433429) (lf 806225706286743560) (lf 7852433429) (lf 7852433429)) (node (lf 991351) (lf 720652913575460876) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 1008911879311720512) (lf 846773492338098224) (lf 52229017165851)) (node (lf 93091568025198314593337380) (lf 8855401018067335692328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010329693) (lf 806241101060374560) (lf 70925010329693) (lf 70925010329693)) (node (lf 140754603131070) (lf 6493947549655459119124) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 92918464454791) (lf 3178789) (lf 738675005982015514) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 8264952076524132401176) (lf 127550328914000) (lf 8412490009117514285188)) (node (lf 68723839311917) (lf 8855301945472603127860) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 666607516339306504) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980840616371656237074) (lf 3293533) (lf 792721500045443104) (lf 83418980840616371656237074)) (node (lf 33538393350187) (lf 6862999529118679597084) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115288670369) (lf 8855473093253559795784) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454063665) (lf 1152996279988043784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 1116976280136253464) (lf 1153011673150832676) (lf 1286173)) (node (lf 62125695688745) (lf 7895981175048344272936) (lf 62125695688745) (lf 62125695688745)) (node (lf 16510541974) (lf 806234502648332300) (lf 16510541974) (lf 16510541974)) (node (lf 1121531563521933496) (lf 8560054939110678544396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342732825) (lf 1026943870007279712) (lf 96764405874736) (lf 35736342732825)) (node (lf 1515671) (lf 9298275998224501112872) (lf 1515671) (lf 1515671)) (node (lf 8657838113) (lf 806241101731463210) (lf 8657838113) (lf 8657838113)) (node (lf 70926621089889) (lf 738671707447132180) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 7379454317793767399556) (lf 3178801) (lf 8117360110635189665818) (lf 7379454317793767399556)) (node (lf 26940786663461) (lf 8486403077401597247512) (lf 1062970465721352284) (lf 26940786663461)) (node (lf 139100906021021) (lf 9298167918430513791028) (lf 139100906021021) (lf 139100906021021)) (node (lf 136905372803273) (lf 6272613635771236352008) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7822230220957885309060) (lf 3539303) (lf 87966299504672) (lf 7822230220957885309060)) (node (lf 59927477723173) (lf 8265006121918684200988) (lf 59927477723173) (lf 59927477723173)) (node (lf 1468229559387750471) (lf 9372026969911710318676) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 111830139851395718072385586) (lf 9445777875628221857800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537050976269) (lf 837761899331797032) (lf 1062939679395774500) (lf 33537050976269)) (node (lf 106114751783057) (lf 7084360464600666636328) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967241) (lf 1044933529236733964) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672658288700) (lf 8560136003903971360780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863938201) (lf 6198808653873847435288) (lf 1153018270220927024) (lf 123705863938201)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 59930430971941) (lf 135802303152188) (lf 59930430971941) (lf 59930430971941)) (node (lf 141303956250817) (lf 8117360107336654782484) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171569856) (lf 9445525680646158417940) (lf 286725)) (node (lf 123705863905425) (lf 7379400274593406222360) (lf 1062952873400778812) (lf 123705863905425)) (node (lf 12416622745) (lf 9298023798844391161900) (lf 12416622745) (lf 12416622745)) (node (lf 15638241507) (lf 12013142086) (lf 15638241507) (lf 15638241507))) (node (node (lf 85771571798148) (lf 3375413) (lf 9445525683944693301274) (lf 85771571798148)) (node (lf 31338833158153) (lf 8855392002071987912728) (lf 31338833158153) (lf 31338833158153)) (node (lf 139101174472877) (lf 9372026952319524274228) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150666052579048063144) (lf 8117288043145546956808) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671562903) (lf 3244397) (lf 1153009474127577120) (lf 10671562903)) (node (lf 103915728511147) (lf 8486403079600620503068) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874311) (lf 9371954913417183887446) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007219) (lf 6272559594774731063308) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397525) (lf 1116985076229275688) (lf 8560081977201117233194) (lf 88521223397525)) (node (lf 132503030833321) (lf 8855247895680004816936) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691792315561036808216) (lf 135799082172428) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224768221) (lf 990868890010042380) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 1044916484390387732) (lf 2483134469)) (node (lf 15235063971) (lf 7822176175558769311768) (lf 103361475756092) (lf 15235063971)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029808365639) (lf 140749501890640) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879456905) (lf 3309885) (lf 8560280126788628873242) (lf 11879456905)) (node (lf 128104984289417) (lf 8855473066865280729112) (lf 128104984289417) (lf 128104984289417)) (node (lf 8523341883) (lf 8855392024062220468288) (lf 8523341883) (lf 8523341883)) (node (lf 62129856897071) (lf 765686708812726280) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3825410057) (lf 3424633) (lf 9445777888822361391136) (lf 3825410057)) (node (lf 130304812884133) (lf 9298275991627431346204) (lf 130304812884133) (lf 130304812884133)) (node (lf 761869) (lf 9372063005305799114848) (lf 761869) (lf 761869)) (node (lf 8389566517) (lf 693631315811188748) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386137229) (lf 963869285968166964) (lf 93465870991402) (lf 103914386137229)) (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 69825498701911) (lf 806234503587856410) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 9445723834631716569100) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 6493974574551758274586) (lf 11208302727)) (node (lf 88255274414894044227608580) (lf 8855211858086892765208) (lf 1153042459476590662) (lf 88255274414894044227608580)) (node (lf 68723839311931) (lf 8486466139891008454702) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454243881) (lf 630578720930889736) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 3293521) (lf 8707601881097975398432) (lf 14161240211)) (node (lf 96218878664867) (lf 9297915703657241051164) (lf 96218878664867) (lf 96218878664867)) (node (lf 70922862567457) (lf 9372026958916594040896) (lf 70922862567457) (lf 70922862567457)) (node (lf 70926084202577) (lf 8117414143935113560072) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1270031589472165906) (lf 756688309945958424) (lf 846766895268331556) (lf 1270031589472165906)) (node (lf 11879702699) (lf 8265105202209998159902) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 806241099449761800) (lf 14832803989) (lf 14832803989)) (node (lf 2089207) (lf 738667310071709708) (lf 2089207) (lf 2089207))) (node (node (lf 12819112095) (lf 1008916277358231624) (lf 96762392526896) (lf 12819112095)) (node (lf 103915996881045) (lf 9298167911833444024360) (lf 103915996881045) (lf 103915996881045)) (node (lf 70925010329681) (lf 135800424103968) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 693635713857699860) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 110510650499205) (lf 3375401) (lf 738675008666370074) (lf 110510650499205)) (node (lf 3154452519) (lf 9297969744653746339864) (lf 127550731649104) (lf 3154452519)) (node (lf 68723570745373) (lf 8855337974269622157364) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608659657) (lf 666607519023661064) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117108525670547) (lf 3318163) (lf 8707655924293503942688) (lf 117108525670547)) (node (lf 59926403964965) (lf 8486313007608072929308) (lf 59926403964965) (lf 59926403964965)) (node (lf 9445602264933595545760) (lf 9298276015816687157320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419347121) (lf 74774173319176) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15944730714125) (lf 837755302262030364) (lf 90167336108068) (lf 15944730714125)) (node (lf 62126769446953) (lf 9297933724652820332584) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 98415686500364) (lf 8120967255) (lf 8120967255)) (node (lf 8523833403) (lf 792710505600253964) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516225564) (lf 1144037460319125600) (lf 990888682427482160) (lf 10625756967207516225564)) (node (lf 1564839) (lf 6862999537914772619308) (lf 1564839) (lf 1564839)) (node (lf 140752589652128) (lf 1062947929759514666) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304359002353) (lf 8707601874500905631764) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1161947396767268868) (lf 3162371) (lf 846758100114833428) (lf 1161947396767268868)) (node (lf 8264866511433774596240) (lf 8412417942723020161048) (lf 103360401899580) (lf 8264866511433774596240)) (node (lf 16711688377) (lf 9150485875051465343020) (lf 16711688377) (lf 16711688377)) (node (lf 15906709733) (lf 135805524607046) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497351) (lf 3522869) (lf 846761399723458586) (lf 10671497351)) (node (lf 92919941079177) (lf 8486466127796380549144) (lf 92919941079177) (lf 92919941079177)) (node (lf 139100905971869) (lf 9298023806540972556346) (lf 139100905971869) (lf 139100905971869)) (node (lf 68726792429613) (lf 9445453616455050592264) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3285391) (lf 1062937480238071840) (lf 14429642899)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 9150621006130030886998) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 666609716033650700) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 900814493138354220) (lf 8117414162626811232298) (lf 86322065875085)) (node (lf 106114751733905) (lf 7084387486198430908456) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725987057693) (lf 806232304161914900) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 76973196492812) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 990873288190951444) (lf 11074084997)) (node (lf 1351717) (lf 8855193843688383250456) (lf 9445777904215524180028) (lf 1351717)) (node (lf 138001394393243) (lf 9150666019036560490540) (lf 138001394393243) (lf 138001394393243)) (node (lf 135255501365474) (lf 12013387870) (lf 135255501365474) (lf 135255501365474))) (node (node (lf 97317584773261) (lf 3547567) (lf 8707908122574102265882) (lf 97317584773261)) (node (lf 8560081976655523119240) (lf 7084261378811794538524) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953575611) (lf 9150548936441364922432) (lf 12953575611) (lf 12953575611)) (node (lf 1648379043718676526) (lf 8707628889501600137224) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 101715094446217) (lf 3219847) (lf 765702101975515172) (lf 101715094446217)) (node (lf 8707709976289488486564) (lf 9150341752166807830558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 6936696424625011425292) (lf 16712114357) (lf 16712114357))) (node (node (lf 6936696433977169445004) (lf 1135006071808557108) (lf 8707854088174666743850) (lf 6936696433977169445004)) (node (lf 1466531) (lf 8855337967672552390696) (lf 1466531) (lf 1466531)) (node (lf 1576329145255452758) (lf 98416626024474) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023595583) (lf 1152998479011495948) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 22541666164743) (lf 3490077) (lf 720660609083113498) (lf 22541666164743)) (node (lf 99517413531813) (lf 7895990173451506008088) (lf 127550731649094) (lf 99517413531813)) (node (lf 33539064438813) (lf 7084387492795500675124) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642341) (lf 9445363544462503018504) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004465171) (lf 3227993) (lf 765699902281170976) (lf 29139004465171)) (node (lf 837765199746654370) (lf 7084324429206577840156) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691421857) (lf 8855392028460266979400) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129722695761) (lf 846751504118808584) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102815008792731) (lf 837753103238774808) (lf 9445579732637779984420) (lf 102815008792731)) (node (lf 12819226795) (lf 9150666011339979096094) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 135798813491208) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 8707601870102859120652) (lf 8121131113) (lf 8121131113))) (node (node (lf 1318945) (lf 1080980468466057300) (lf 1062946276331012144) (lf 1318945)) (node (lf 9002857885867424759956) (lf 9150611973642008690728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8657838173) (lf 806241101328810020) (lf 8657838173) (lf 8657838173)) (node (lf 70927023743073) (lf 720657309608706068) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 110512261177481) (lf 3244331) (lf 765696604417376282) (lf 110512261177481)) (node (lf 11745435815) (lf 7896071238244798824472) (lf 140746079191120) (lf 11745435815)) (node (lf 106115557187757) (lf 8486466143189543338036) (lf 106115557187757) (lf 106115557187757)) (node (lf 136904835915977) (lf 6936669400828223897608) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136316053) (lf 3375461) (lf 846764696245076000) (lf 117110136316053)) (node (lf 33538393350181) (lf 9371756723147742019612) (lf 33538393350181) (lf 33538393350181)) (node (lf 15369674953) (lf 8855401042256591503444) (lf 15369674953) (lf 15369674953)) (node (lf 132506990739632) (lf 8707854069482969071624) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 51131384569883) (lf 1080949682140479516) (lf 8707854084876131860516) (lf 51131384569883)) (node (lf 11216124835161333678124) (lf 8412499016312405999656) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120885273) (lf 76973800554508) (lf 8120885273) (lf 8120885273)) (node (lf 139654890217658) (lf 8707655913298387664908) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 123705863954589) (lf 1117024658647875696) (lf 96764405989424) (lf 123705863954589)) (node (lf 2023591) (lf 8264952087519248678956) (lf 2023591) (lf 2023591)) (node (lf 1594330349893869602) (lf 135801497845808) (lf 1594330349893869602) (lf 1594330349893869602)) (node (lf 141304224751857) (lf 765693305882492948) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 81369229738004) (lf 1204359)) (node (lf 1335331) (lf 7895918115857467949080) (lf 1153024867290447932) (lf 1335331)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 12013256784) (lf 16443613413) (lf 16443613413))) (node (node (lf 1302673) (lf 3473719) (lf 1044919782925189146) (lf 1302673)) (node (lf 101716705222821) (lf 9371909843336049639448) (lf 101716705222821) (lf 101716705222821)) (node (lf 9298023808194401697948) (lf 9371954898024021098554) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104396091565) (lf 738665111048454152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 8560280130087163756576) (lf 7895918115861830975622)) (node (lf 130303739125901) (lf 8855446047466539712540) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028745) (lf 8855464099248444571744) (lf 7047028745) (lf 7047028745)) (node (lf 1859795) (lf 8707529812508821061644) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 1035922481959714860) (lf 990885382684459050) (lf 121506572230797)) (node (lf 8855301943827497320616) (lf 9371783751342576058408) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123709890928797) (lf 846775146168942612) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 1044912086343876620) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155205) (lf 3391763) (lf 1044916484390502420) (lf 1155205)) (node (lf 55528357437477) (lf 6420241640352802766872) (lf 127550328799302) (lf 55528357437477)) (node (lf 9224227824150620029098) (lf 9372062976718496792620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135255434215590) (lf 5903588682303826657288) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1543675923) (lf 3260743) (lf 6272631663363885400096) (lf 1543675923)) (node (lf 1400875) (lf 6862945485923151052828) (lf 1400875) (lf 1400875)) (node (lf 12819325103) (lf 8486511185782886891584) (lf 12819325103) (lf 12819325103)) (node (lf 1974385) (lf 8117360100739585015816) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635278484) (lf 3441021) (lf 6936768495413189017636) (lf 828750302635278484)) (node (lf 8707709976289488437388) (lf 9371720695450234617886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 720652912501719052) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414155484147122316) (lf 1135009370343440442) (lf 1062942977930657834) (lf 8117414155484147122316)) (node (lf 31339638464533) (lf 9150539916047970631720) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843297) (lf 1062947928685772826) (lf 1843297) (lf 1843297)) (node (lf 141304358985919) (lf 1062926485256241164) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 79791760605869319544422404) (lf 3277089) (lf 6272631660065350516762) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 1062970465587003472) (lf 125906229502117)) (node (lf 35738221977629) (lf 7822284277342989189172) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500738601) (lf 6272559592575707807752) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 3195229) (lf 8707628902695739670560) (lf 46732801187861)) (node (lf 102266259726498) (lf 9297933718055750565916) (lf 102266259726498) (lf 102266259726498)) (node (lf 106115557105825) (lf 9150548940839411433544) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129722499121) (lf 1044909887320539144) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102265185861787) (lf 963853892805378072) (lf 1044925280483328036) (lf 102265185861787)) (node (lf 35737416622125) (lf 6862963506918730334248) (lf 35737416622125) (lf 35737416622125)) (node (lf 16510542034) (lf 806225706555179020) (lf 16510542034) (lf 16510542034)) (node (lf 1153058410315284712) (lf 765688907835981836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342749209) (lf 1035945571703898198) (lf 96763332132912) (lf 35736342749209)) (node (lf 1515699) (lf 9298194933431208296488) (lf 1515699) (lf 1515699)) (node (lf 70925010313249) (lf 1044933530847346724) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 720657311621971988) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7379454313395251101828) (lf 3522861) (lf 6936768489915630878746) (lf 7379454313395251101828)) (node (lf 15503581351) (lf 9371810764144247308312) (lf 1153042459476607068) (lf 15503581351)) (node (lf 139100906021045) (lf 8486511179185817124916) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835899593) (lf 8707556831907562078216) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957885309074) (lf 3539301) (lf 8707709967489032486944) (lf 7822230220957885309074)) (node (lf 59927477755949) (lf 7379562406379015110684) (lf 59927477755949) (lf 59927477755949)) (node (lf 125358554284164) (lf 9371954912317672259668) (lf 125358554284164) (lf 125358554284164)) (node (lf 1007733) (lf 74774173433864) (lf 1007733) (lf 1007733))) (node (node (lf 33537319477261) (lf 774711504548495400) (lf 90167336222756) (lf 33537319477261)) (node (lf 132503030849709) (lf 9297942731852075089960) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868937) (lf 990868891822161932) (lf 8120868937) (lf 8120868937)) (node (lf 70926889361469) (lf 846753701128798220) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863954577) (lf 1144050654458658936) (lf 9445777897618454413360) (lf 123705863954577)) (node (lf 3825639449) (lf 7084387488397454164012) (lf 3825639449) (lf 3825639449)) (node (lf 126459139874978) (lf 1153019922709741616) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304224686273) (lf 6936768486617095995412) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 1062930883168223252) (lf 872488965)) (node (lf 2886000675) (lf 6641584554839210524696) (lf 990895279497248828) (lf 2886000675)) (node (lf 34638576050203) (lf 9150548925446248644652) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074085041039229092) (lf 129754385449040) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9731940489) (lf 3178813) (lf 1044919782925271066) (lf 9731940489)) (node (lf 128105521160357) (lf 9150593950447406153752) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 138554573168812) (lf 8707601867903835865096) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 18143619751945) (lf 3473779) (lf 1062937480238186528) (lf 18143619751945)) (node (lf 103915728511117) (lf 9150620974244193681436) (lf 103915728511117) (lf 103915728511117)) (node (lf 761937) (lf 9150666047623862812768) (lf 761937) (lf 761937)) (node (lf 8389599349) (lf 693631313126834188) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682645) (lf 1080959577745129518) (lf 990885382684540970) (lf 121506840682645)) (node (lf 8855301943827363070096) (lf 8265006128515753967656) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123160135106716) (lf 1062947928283119636) (lf 123160135106716) (lf 123160135106716)) (node (lf 9445872513900345131196) (lf 990868890144440332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1044916484793237524) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 7822194189957278826520) (lf 120952588042310) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 57731273498697) (lf 6936606350433440595976) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 3178833) (lf 738678305187987488) (lf 10134659219)) (node (lf 1342097980676988962) (lf 8264898035527627112476) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 62129856946225) (lf 792708308590264328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 3277185) (lf 792723700679311396) (lf 1269787)) (node (lf 61027123585067) (lf 8265006123018195828766) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832804051) (lf 806229004821676040) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 9445453618654073847820) (lf 1040503) (lf 1040503))) (node (node (lf 52231030448159) (lf 1080969473349779520) (lf 8117414165925346115632) (lf 52231030448159)) (node (lf 93091568025198314593337364) (lf 9150548923247225389096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690051105) (lf 846775146974248992) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204511772862) (lf 693635711844433940) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 110510650499207) (lf 3195173) (lf 738675006653104154) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 8412526029114077249560) (lf 129749620605008) (lf 8412526037914533249156)) (node (lf 68723839311901) (lf 9298023803242437673012) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129453998121) (lf 666607517010395144) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840614172431630340) (lf 3162463) (lf 792721500716531744) (lf 83418980840614172431630340)) (node (lf 26941055131661) (lf 7084360458003596869660) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197695649) (lf 9150620998433449492552) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926083956785) (lf 990866690986868744) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 18143888236565) (lf 1134990678645768216) (lf 990882084149657636) (lf 18143888236565)) (node (lf 62126769446959) (lf 8264916056523206393896) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272597) (lf 806237801183264780) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315186360) (lf 765688909849247756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53330676293657) (lf 1035951069262037088) (lf 1153018270220681264) (lf 53330676293657)) (node (lf 2023609) (lf 9372062974519473537064) (lf 2023609) (lf 2023609)) (node (lf 70925010214945) (lf 846775147645337642) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926621089857) (lf 738671708118220820) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1155085) (lf 3211569) (lf 792718203121172506) (lf 1155085)) (node (lf 22542605918217) (lf 8855337958876459368472) (lf 1062977062656868446) (lf 22542605918217)) (node (lf 106115557138605) (lf 9371954894725486215220) (lf 106115557138605) (lf 106115557138605)) (node (lf 136905372803241) (lf 6493974564656153624584) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 3211625) (lf 990879885126320160) (lf 1237015)) (node (lf 59926403915789) (lf 8486367050803601473564) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468220762355195910) (lf 8486511197877514797142) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2023669) (lf 1062924286232985608) (lf 2023669) (lf 2023669))) (node (node (lf 51129237020685) (lf 864783497096069160) (lf 792726997603581994) (lf 51129237020685)) (node (lf 132504104607919) (lf 7379508369780556333096) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510157849) (lf 1112516660705427468) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672121417788) (lf 8707709956493916209164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 106113677893777) (lf 6346382606463792283672) (lf 103359462293564) (lf 106113677893777)) (node (lf 8120639529) (lf 7822284272944942678060) (lf 8120639529) (lf 8120639529)) (node (lf 64328745918501) (lf 990895284127760444) (lf 64328745918501) (lf 64328745918501)) (node (lf 141303956119745) (lf 792714904586289172) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155655) (lf 9482770506746634698944) (lf 846758098504220692) (lf 155655)) (node (lf 123708011454617) (lf 7822122132363240767512) (lf 103361475559484) (lf 123708011454617)) (node (lf 16711622837) (lf 9371810775139363586092) (lf 16711622837) (lf 16711622837)) (node (lf 15906676963) (lf 16576544838) (lf 15906676963) (lf 15906676963))) (node (node (lf 94567664820356) (lf 3391797) (lf 846761397710192666) (lf 94567664820356)) (node (lf 57727112224777) (lf 9150539907251877609496) (lf 57727112224777) (lf 57727112224777)) (node (lf 139101174472861) (lf 7896071256936496496698) (lf 139101174472861) (lf 139101174472861)) (node (lf 9150666052578913616040) (lf 8560009900915381501960) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268893319) (lf 3309933) (lf 990879885126402080) (lf 10268893319)) (node (lf 97318390292621) (lf 8855337961075482624028) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 8486529212276024311894) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 6493920523659648335884) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397517) (lf 1134999474738790440) (lf 8707655929791062081578) (lf 88521223397517)) (node (lf 106114751766673) (lf 9150395800859894513704) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449786056728) (lf 1153019920293822476) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 139105067180253) (lf 76972122750988) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 1062930883168305172) (lf 2483200005)) (node (lf 11476983971) (lf 7895963151853741735960) (lf 1153024867290562620) (lf 11476983971)) (node (lf 138001528627387) (lf 9371954890327439704108) (lf 138001528627387) (lf 138001528627387)) (node (lf 61029808136231) (lf 140754065293392) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 3326269) (lf 8707854079378573721626) (lf 11879587985)) (node (lf 128105521160329) (lf 9150666008041444212760) (lf 128105521160329) (lf 128105521160329)) (node (lf 4228243487) (lf 8265105220901695832128) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574767) (lf 8117333079141820743688) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84122774184073) (lf 3449251) (lf 1062937480372518944) (lf 84122774184073)) (node (lf 130303739076749) (lf 9372062967922403770396) (lf 130303739076749) (lf 130303739076749)) (node (lf 892941) (lf 9372081019704308629600) (lf 892941) (lf 892941)) (node (lf 16980582645) (lf 6051252709085342334988) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572181645) (lf 1008905282241953844) (lf 1153014971685797930) (lf 121506572181645)) (node (lf 417811) (lf 9371810772940340330536) (lf 417811) (lf 417811)) (node (lf 53332690001951) (lf 806237802122788890) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 1044912086343991308) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3277083) (lf 720660607472500762) (lf 1237127)) (node (lf 99517413499043) (lf 9150359763266782461976) (lf 127550328913990) (lf 99517413499043)) (node (lf 33539064504365) (lf 9371954891426951331886) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500755017) (lf 8559919828922833928200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 738678307201253408) (lf 7748434236364146507923)) (node (lf 102816082665643) (lf 9371702679952213475356) (lf 102816082665643) (lf 102816082665643)) (node (lf 35737953509409) (lf 9298276011418640646208) (lf 35737953509409) (lf 35737953509409)) (node (lf 70926084202545) (lf 846751503045066760) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1270046982769180699) (lf 774702708455473176) (lf 8117414159328276348964) (lf 1270046982769180699)) (node (lf 11879702695) (lf 9150548917749667250206) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206549) (lf 846775145363636232) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023655) (lf 8117306059743079727116) (lf 2023655) (lf 2023655))) (node (node (lf 10671579287) (lf 1080973871396290632) (lf 990888681219342384) (lf 10671579287)) (node (lf 134702859460773) (lf 9371954888128416448552) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332689952801) (lf 990890335050367008) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808625) (lf 6051252713483388846100) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 110511187370117) (lf 3408169) (lf 6494019610548032061466) (lf 110511187370117)) (node (lf 6912548903) (lf 7084387477402337886232) (lf 1153049056546455632) (lf 6912548903)) (node (lf 95507501207548606221221916) (lf 8855392017465150701620) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608659625) (lf 5903651732698609958920) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516339658901) (lf 3342687) (lf 792721502729797664) (lf 99516339658901)) (node (lf 33538124898317) (lf 8855247889082935050268) (lf 33538124898317) (lf 33538124898317)) (node (lf 9445602264933595480224) (lf 9372062992111659581512) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419314353) (lf 1152996279988125704) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 33537051025429) (lf 864776900026302492) (lf 1153011673150914596) (lf 33537051025429)) (node (lf 11215908654132681343016) (lf 9371720700947792756776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272537) (lf 135799081844748) (lf 6510272537) (lf 6510272537)) (node (lf 17114833147) (lf 8117360102938608271372) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516209176) (lf 1080989264559079524) (lf 9445723854422925869104) (lf 10625756967207516209176)) (node (lf 1564823) (lf 7084360466799689891884) (lf 1564823) (lf 1564823)) (node (lf 17181712544) (lf 846775148047990832) (lf 17181712544) (lf 17181712544)) (node (lf 141304358969569) (lf 738671710131486740) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 8707709960891962720276) (lf 1106053)) (node (lf 8265006124671624773776) (lf 8486204919017992585240) (lf 1044938474622943292) (lf 8265006124671624773776)) (node (lf 12416524441) (lf 7896161321232462676012) (lf 12416524441) (lf 12416524441)) (node (lf 130307766132901) (lf 120952453726259) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11745239175) (lf 3359031) (lf 9445579727140221845530) (lf 11745239175)) (node (lf 97318121824393) (lf 8855401009271242670104) (lf 97318121824393) (lf 97318121824393)) (node (lf 139100905906333) (lf 8486466146488078221370) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314358828) (lf 6493992579054663139336) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671546503) (lf 3309935) (lf 87968312852512) (lf 10671546503)) (node (lf 130303739125925) (lf 8486466129995403804700) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047094345) (lf 9150666042126304673878) (lf 7047094345) (lf 7047094345)) (node (lf 2056419) (lf 8117234002149041668108) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186389) (lf 954857688666898476) (lf 846770194742738986) (lf 103914386186389)) (node (lf 132503030800529) (lf 8264979106917989695528) (lf 132503030800529) (lf 132503030800529)) (node (lf 68725718556701) (lf 806234503185203220) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 1152998479011299340) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122437) (lf 3244301) (lf 8560280123490093989908) (lf 1122437)) (node (lf 55528088969251) (lf 9150341748868272947224) (lf 9445795918614033694780) (lf 55528088969251)) (node (lf 105015911211163) (lf 9298239971626505338924) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108013067185963174) (lf 1062977067421630568) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 97317584773257) (lf 3162439) (lf 1044919783328120858) (lf 97317584773257)) (node (lf 8560118005452542083208) (lf 8264852999531353325596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953575599) (lf 9298122889031309770816) (lf 12953575599) (lf 12953575599)) (node (lf 1648386740367253550) (lf 6936768480020026228744) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 101715631349897) (lf 3375485) (lf 8117333094534983532580) (lf 101715631349897)) (node (lf 8707655931444491223180) (lf 9297915704756752678942) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 9298276037806919712880) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 720652910891106316) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117288054694580748428) (lf 864793392700719162) (lf 990885383892598826) (lf 8117288054694580748428)) (node (lf 1466515) (lf 9150485872852442087464) (lf 1466515) (lf 1466515)) (node (lf 1576312652513853470) (lf 84667764465690) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 69827243663455) (lf 8707908114877520871436) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 9740061028098481635332) (lf 3178785) (lf 8560009910810986151962) (lf 9740061028098481635332)) (node (lf 125905692598437) (lf 8264925054926368129048) (lf 129749754937414) (lf 125905692598437)) (node (lf 68723570860077) (lf 8264979113515059462196) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227529) (lf 5682263782215928414216) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 29139004497941) (lf 3277145) (lf 765699902952259616) (lf 29139004497941)) (node (lf 95669055742114) (lf 7379472334386467536924) (lf 95669055742114) (lf 95669055742114)) (node (lf 141300197744829) (lf 8265105225299742343240) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129722695729) (lf 9445579717244617195528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 102815008776339) (lf 864774701003046936) (lf 90165322760228) (lf 102815008776339)) (node (lf 855780697969082534) (lf 9298239963929923944478) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5839151175) (lf 990890333439754248) (lf 5839151175) (lf 5839151175)) (node (lf 8658034793) (lf 738667312084975628) (lf 8658034793) (lf 8658034793))) (node (node (lf 18144022470681) (lf 1117009265485086804) (lf 96764405792816) (lf 18144022470681)) (node (lf 9002839869819446395028) (lf 9298185926231953539112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321697) (lf 846775147242684452) (lf 6510321697) (lf 6510321697)) (node (lf 70927023743041) (lf 8117288049742616723476) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 110512261243017) (lf 3260715) (lf 8117333089037425393690) (lf 110512261243017)) (node (lf 11342766215) (lf 8265006119719660945432) (lf 1044956066809102428) (lf 11342766215)) (node (lf 106115557187741) (lf 8855401024664405458996) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108608430249) (lf 693629114774667272) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136348821) (lf 3391845) (lf 8117414157129253093408) (lf 117110136348821)) (node (lf 26941055082509) (lf 7084387479601361141788) (lf 26941055082509) (lf 26941055082509)) (node (lf 15302557896) (lf 9150548947436481200212) (lf 15302557896) (lf 15302557896)) (node (lf 140753663525040) (lf 990866692194926600) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 18143888187405) (lf 1144000076923781148) (lf 990882085357715492) (lf 18143888187405)) (node (lf 11216124835161333661736) (lf 8486285992607378423848) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510256201) (lf 135799081926668) (lf 6510256201) (lf 6510256201)) (node (lf 2072701) (lf 792710507613519884) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910169) (lf 1135039057157390448) (lf 1153018270220795952) (lf 106113677910169)) (node (lf 2023575) (lf 8486313016404165951532) (lf 2023575) (lf 2023575)) (node (lf 15504023779) (lf 990890336124108848) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 8117333085738890510356) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 990873288056553492) (lf 1335431)) (node (lf 2617548835) (lf 8264852997332330070040) (lf 990895278423507004) (lf 2617548835)) (node (lf 34638710399019) (lf 8265105209906579554348) (lf 34638710399019) (lf 34638710399019)) (node (lf 134706081079461) (lf 16576659536) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1433745) (lf 3359035) (lf 1062934181703106586) (lf 1433745)) (node (lf 97318121808009) (lf 8412724187497681911832) (lf 97318121808009) (lf 97318121808009)) (node (lf 9298023808194401632412) (lf 9150666026733141884986) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104127590573) (lf 8117306057544056471560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3482023) (lf 8707854082677108604960) (lf 1253401)) (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101532530700077023240) (lf 9371972933313251541088) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1859763) (lf 666609718046916620) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730843) (lf 1080958478233501740) (lf 93464797167658) (lf 121508719730843)) (node (lf 8855234388183685070992) (lf 7379562412976084877352) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139103322218653) (lf 98416223371284) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 1062926485121794060) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 1062930883168419860) (lf 11074183301)) (node (lf 55528894308389) (lf 6641602569237720039448) (lf 129749620490310) (lf 55528894308389)) (node (lf 9224227824150620029082) (lf 9372080991117006307372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 6051162634893771505672) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3293511) (lf 6493992592248802672672) (lf 1812111379)) (node (lf 32438613270563) (lf 7084306414808068325404) (lf 32438613270563) (lf 32438613270563)) (node (lf 12819325087) (lf 8855446067257749012544) (lf 12819325087) (lf 12819325087)) (node (lf 62129856946281) (lf 792708307516522504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 3539325) (lf 792723699068698660) (lf 828746454143238280)) (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 98415686901772) (lf 5704933397) (lf 5704933397)) (node (lf 16443547829) (lf 8560009903114404757516) (lf 16443547829) (lf 16443547829))) (node (node (lf 8117414157133615890572) (lf 954868683783176256) (lf 1153014971686043690) (lf 8117414157133615890572)) (node (lf 33538661720085) (lf 8412679160297501147176) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338141) (lf 98416626352154) (lf 6510338141) (lf 6510338141)) (node (lf 140754603163894) (lf 9445795892225754628108) (lf 140754603163894) (lf 140754603163894)))) (node (node (node (lf 9740205152083657170950) (lf 3293473) (lf 6493992588950267789338) (lf 9740205152083657170950)) (node (lf 6641602578041397330052) (lf 7379508360984463310872) (lf 120953661784144) (lf 6641602578041397330052)) (node (lf 68723839311925) (lf 7896071253637961613364) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731139051561) (lf 6493920521460625080328) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 765699904965525536) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 141300197728433) (lf 8855446071655795523656) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084153425) (lf 1062924286098456584) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 102265051635858) (lf 1008889889079164952) (lf 1062939679261245476) (lf 102265051635858)) (node (lf 62125695688749) (lf 7084324435803647606824) (lf 62125695688749) (lf 62125695688749)) (node (lf 135254360342678) (lf 806229005090111500) (lf 135254360342678) (lf 135254360342678)) (node (lf 9445854497302812360888) (lf 8117333081340843999244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528793625) (lf 1080981567977685078) (lf 1044931877553176624) (lf 53328528793625)) (node (lf 1564857) (lf 9150666016837537234984) (lf 1564857) (lf 1564857)) (node (lf 8657838161) (lf 1062947929356861476) (lf 8657838161) (lf 8657838161)) (node (lf 70926889525345) (lf 6272631656766815633428) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7379454317793297612932) (lf 3440943) (lf 792718201510559770) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 7896107267041817853976) (lf 8707908158857985982556) (lf 8486285992611741450374)) (node (lf 103916399599773) (lf 8855446060660679245876) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835899561) (lf 693629116787933192) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 846764698258341920) (lf 7822230218758660702340)) (node (lf 59926672416781) (lf 7822284264148849655836) (lf 59926672416781) (lf 59926672416781)) (node (lf 15302557828) (lf 8855473099850629562452) (lf 15302557828) (lf 15302557828)) (node (lf 958563) (lf 8707908112678497615880) (lf 958563) (lf 958563))) (node (node (lf 51129505521677) (lf 783718703803252776) (lf 1153011673151029284) (lf 51129505521677)) (node (lf 106114751783081) (lf 9371729708147047514152) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704851481) (lf 98415686696972) (lf 5704851481) (lf 5704851481)) (node (lf 68726792364093) (lf 8117414146134136815628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454623) (lf 1144052853481914492) (lf 1062946276465541168) (lf 123708011454623)) (node (lf 8120639541) (lf 8264979109117012951084) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 103366106071100) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 792714902975676436) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1409359877) (lf 3178761) (lf 81371243003924) (lf 1409359877)) (node (lf 6644129827) (lf 6862945483724127797272) (lf 9445723861019995635772) (lf 6644129827)) (node (lf 67623924883483) (lf 9371909854331165917228) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892455) (lf 135805524607056) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3195197) (lf 1062934181703188506) (lf 10805715085)) (node (lf 128104447385737) (lf 9298167903037351002136) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592303) (lf 7896161332227578953792) (lf 4362592303) (lf 4362592303)) (node (lf 138554371768492) (lf 9445471630853560107016) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 2214797333) (lf 3252619) (lf 1153009474127773728) (lf 2214797333)) (node (lf 130304812916909) (lf 9150666010240467468316) (lf 130304812916909) (lf 130304812916909)) (node (lf 893009) (lf 9298240000213807661152) (lf 893009) (lf 893009)) (node (lf 8121131109) (lf 693631313797922828) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638221) (lf 837768496401563700) (lf 93464797249578) (lf 103914654638221)) (node (lf 1466419) (lf 8486367057400671240232) (lf 1466419) (lf 1466419)) (node (lf 138553499295900) (lf 1112518860265586708) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513900345000124) (lf 8560280119092047478796) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 1062930883302752276) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 7895981166252251250712) (lf 1044956066809086022) (lf 88255274378863047984037892)) (node (lf 35738222026805) (lf 7822284274044454305838) (lf 35738222026805) (lf 35738222026805)) (node (lf 57731273498665) (lf 630578719320277000) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3211601) (lf 8117306070738196004896) (lf 10403094675)) (node (lf 1342104577880981547) (lf 8486258964412544385052) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1581121) (lf 8855473088855513284672) (lf 1581121) (lf 1581121)) (node (lf 70926084202601) (lf 9445525674049088651272) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 32437673631771) (lf 3342721) (lf 8707655926492527198244) (lf 32437673631771)) (node (lf 11142328850567662002214) (lf 7896107270340352737310) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785941) (lf 806232303356608520) (lf 121510330785941) (lf 121510330785941)) (node (lf 974951) (lf 6272631652368769122316) (lf 974951) (lf 974951))) (node (node (lf 88521357615255) (lf 1116998270368809024) (lf 846773493277622320) (lf 88521357615255)) (node (lf 103916265447589) (lf 8486511172588747358248) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338129) (lf 87966299349024) (lf 6510338129) (lf 6510338129)) (node (lf 2105473) (lf 8117261028144852451348) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261111943) (lf 3227941) (lf 8117306067439661121562) (lf 110512261111943)) (node (lf 8412526040113556504708) (lf 8486313005409049673752) (lf 7382745168) (lf 8412526040113556504708)) (node (lf 33538661785629) (lf 9371810779537410097204) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500509225) (lf 8117233999950018412552) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840616371454885892) (lf 3211615) (lf 8117360113933724549152) (lf 83418980840616371454885892)) (node (lf 59926672416811) (lf 7379508363183486566428) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197630113) (lf 9150666034429723279432) (lf 141300197630113) (lf 141300197630113)) (node (lf 111225898279994892218925104) (lf 74773099577352) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 18143888236557) (lf 1143997877900525592) (lf 90166262366244) (lf 18143888236557)) (node (lf 35737416605737) (lf 8486276985408123666472) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885333) (lf 1112482575844458508) (lf 8120885333) (lf 8120885333)) (node (lf 2056315) (lf 9445498654650347634700) (lf 2056315) (lf 2056315))) (node (node (lf 10625612834976808796184) (lf 1080987065535823968) (lf 990888681353740336) (lf 10625612834976808796184)) (node (lf 1564851) (lf 9372080988917983051816) (lf 1564851) (lf 1564851)) (node (lf 141302345474209) (lf 98417699848234) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 8117306064141126238228) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1206988891270258692) (lf 3244337) (lf 8560081968405024210970) (lf 1206988891270258692)) (node (lf 57727649128487) (lf 9150485864056349065240) (lf 127550731649118) (lf 57727649128487)) (node (lf 106115557138589) (lf 8855473082258443518004) (lf 106115557138589) (lf 106115557138589)) (node (lf 132506789159081) (lf 6936696422425988169736) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080579607) (lf 3228009) (lf 1044923081460072480) (lf 2080579607)) (node (lf 59927477723149) (lf 8855301932278463594524) (lf 59927477723149) (lf 59927477723149)) (node (lf 1468229558448218118) (lf 8855446079352376918102) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2056437) (lf 1152996279988371464) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569877) (lf 954855489643642920) (lf 792726998274670634) (lf 51131384569877)) (node (lf 132503030849681) (lf 7896017203845363302440) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120967193) (lf 1062947927746248716) (lf 8120967193) (lf 8120967193)) (node (lf 114852565098911132447113276) (lf 846753703142064140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123705863938193) (lf 6420169582758764707864) (lf 990895278289109052) (lf 123705863938193)) (node (lf 8120639513) (lf 8265006130714777223212) (lf 8120639513) (lf 8120639513)) (node (lf 13134604257418583777378) (lf 1062952873400696883) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141303419248833) (lf 8560081965106489327636) (lf 141303419248833) (lf 141303419248833)))))))
set_option maxRecDepth 524288 in
private def p39938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bea9fac29904b54fce01d85430c3613da9f8c7ab1a614fbe3a789eca7c7029c09593b305420a3c99d93e304154fa618193e8907b0d1c41e44d1814e07040a9820f002a030c26884db01360d1c1f8490f91ca243a9f6c6050c221c6a9f5c51b09e54fa61a292faa7cf1eac35753e58aa248329f1d33b014e13441bb83f1008e026a9f0c3370d594a76095929ca7af010c9eb53df8a4e48429eac0a927a94f5e02283f0a53b4f5c07943fba6a601441fd929ca7bb149c7ba53db815a4b7a9ecc01f024201429ebc01500e14f560d088298052021203dc05100f322a4414400f80f2003c03d53d3807e4d4a9dec1230b9e079a48cc03f277909861e986fb1232224212cc261002609629e8c1c707e14f3e00293cd8012013a9e5c2a707e14e5e9e58175272d4f2e798816b20914f264388848a78f10644d84843925a210a9e2c40909c14f0e1448056a7832084416c92d10594efe12782aca77b048c2858050a77700ec279528d87564a329dcc1c126b94ede1a683f0a76b102c9c38138a76701040158070a763047452293af88164e1c0984437875612dc21b53ad824601429d5c87d06dd4bc63a492f0a7530eac21b53a78baa32ea2acc7490ab14e961d880f69083210406c892b106d4e8e309920ea743184c27b47538ea60fc29cfc28925714e76508808114894e6e018818d017e03e29ccc56d15f14e5e0b08f1ea72b146499f539382c205c47de5391820a4cf29c7c12300ad4e362e1812303c14e2e06c883990420166496883880af01640008056a713045c108538787ce13829c2c36f1047208c48f887e9077247c41d538394aa112c5335381844609729bfc1df26fb2104495884ea6f70104014809d00e94de64638859915221629bbc77524814dd626081e4a6e702dc06b537184520b529b7c033061a022a9b6c76908694dae18692faa6d30474027489f925a227a995cb93087e2e22434c055265621a29b3c40b09c14d960958072a5a70c3496953638066088c1868256914724344514855921a21529b0c869125621ea46ac92d11a94d7e01a861309e54d7605f8152a6b7027c0d08084a6b3220c462535787c21c5c3175355876209729a9c01d00a5211e4868846a6a300bc03b534f86164d36111825aa6970c5c1c95349875e0eb400d534785122eb29a2c5cb0bb2444a441c8e511054d0e9a193450b7e172c93a5345a68649642db9260a68717042eb85cd24a14d06008808aa67f00e42a284f0a67b01d4039840f02694cee0e181c507e14ce601784f2920f23944834557821a155a447c7450972223a3dcc7450f714cde23c87690f394cd605f801aa6671d8439e87c30d4e1ec2998c3a901ce10141e64433875610ca997c1a30336152a996c5410e354cae495881e886712dc21947598e861d62994c0f10a954c9e417932580a64c8e48f88228ebb1d0c3ae4903925a240a956c74325594c8620992aca63f03a409a531d87b213a2211c3a3027e108a49dc3a3084524e649d8938a6370f9c27453198402139a98bc52123b922264938888912f24ec44b52878cd64a1a443c88707794c0e3a1841126054c563a186770ead4c4e1719162a6231b7436986c724d14c3e3a19302a61b1c443cf529d85160f4c94e8864911b1a4c199481b903622321dec3a107794c2e3a287670f6d2496493892487a30ea41e846f38ce21bca983c3ab260d4c261d484010799221e4438922a60f12b421948f9922e23e2982c7430e5a101c3ab46318bde18c2443c933110d223e3b587b8903b207444783d291ef24ec47b427584ea18ca981c7270ead4c0638983f0a5ff1cdc1e743cb87520f2a1e7c3a9079d10861d18420a5fb08d414552fb84460b3a97cc103026d20f611082768f4b243441e43c987520f223d0c7a50dfe1e8297bcab716f611245c652f587561da421c52f38e920424978c52d0aad4bbe3a18729150d1cbe39787a325db1c3c30e52eb875610ca973c74325cd4ba639887a2a57f2e8c5cc8571173917ce3a192be84e71d1c13985f30c5d13ae5d18b9b0abe2e6209dc6ff0e22152a099c13b07b604ca273c4eb07ae139a973c4110e561d6a972ccbd1a421f7469252e3998234bc3e28d30a5c306742a2859ca5bf068496ec03501094b6e0cc92d6a5b303a496bc031010924063308817902e240296ac32725a700cc04352d188120ac4967c3e509c54b3601881a701094b2e206875c90ef00d4279433f867e0f4c43b892711254b1e3a192c6a59300d404352c788221d72961d2c307ce1eea962c10902714b0e3a285570e221eda159c2710c650ab615683d905652a1e208875a95072a0c5438a910aba2a72960c4130eb94afe209875a95072a04544855f15052a062b2857115014af63948754a57720b4496887ca573143495852b7925621a295ac319010d236648688d8a5670084143805290e3205c438486391ca218a435c92d10d54ac601f8052a55f0ce415e52ad8e4e1d62955c01325530c5404342a5854a01d2953c07500e64a9620782aaa547102c274491992662462950c85b115f24ac457529f90ba24b4410529d9276223a94dc29700e94a6608e81e0a52f21a4495882aa52b04a41f85293903e4a464958840a51f20bc42fc91f10bd4a3625c876b086d4a2e20581f902694a2613a8634a50f09c431743838706020419a52858212155a2f5c5eb0c51) (ReplayFast.packedGroup 6 0x2a4043832123760c548c58901289b5134909544991be16ba998d4052662505c065802f1eea37e46fd94492376514ca289212a8a7028c020802f267201cc03a860d03d204bc04d834b055551468fe80cb0a02146490786c30c42032c051804102b61494905819d03164f94804908709f602dc45888b71086243c0a286ad150306e45405449814601041a294470135505e1879416a663032c8c580a31eea5014a289331289200948a25451a426032c017940523fa462c0518041120246eca26933900ea183430c82b3241e0caca27c6210a123022a26c3390a02146490786c30c421ab4484890b10d62254957944b801213faa24c0cb005e50140518041120237e46fd9331228a0864a23809b066e0d1c1a482bd252a21b4038885f04f20dc41bc9429047d511e051804103d207140e1944591e601c2a17c78f0d314a5e012821900fe4a5c9575331805e0c6c30c8297266213da065d4050196027ca17918b062a4b22a17d1fd0196501404f92d5228a086476181992012007c0c39087016e240401f880d103e216ca02809f25aa451410c801f287650bc8dd887705021404a21c12100a9510620183cca87f100c39c83cca87702b4486c3212591032e76194051eea032c4868309061e46ec8a2943b23f950f625f8210a87724040ad801d00fe20bc99182812873142c9e9490d921a484aa1bc03b0c3213da486d18b23fa032c7618f75003a24040ad9405121a46ec19583390076186403f84f309ee20cc41785010a6a21c4991883b27a60af413c800b042a09741d880ef01be4022486cf750196501418d80a7228a08644808ec323fa00fc00e8525121a482c19b819d03160af4804908710da02dc408490d9d8647f401f801d02b61494905819d0316402484380b7101e00344588847028a06e4486809aa86b202c40494338ece1ef2a18c4b90ed61ef247cc6b528510f4e47c83d2a8030cdc1b540cba80a50048c59417228a3b0c7ba801d1202056c8fe803f019646ec140807f105e4c8c285805281975014a0b914501960854a11c345059d032ea029413241e47f40658ec2a8033dd4a00914504323b0c00e890102b6508c8dd807f106621c49579212a85f17dc306823f050e483aa11d1fd2802451410c94051d86504c90780cba85e1434143803f003a2404a11823b2426188427f88b11172203c03c80cb00a9508e42d880d016e508c843542fa0120674a0f54018076501430c84f30a0213dc761801d1202056c8fe803f00fe20bc99193d300a209e412c80ef2801240648082d7285b027c964542b815a4b22a14c5f70d35509e04f92d4a81f0d1497d49019eea0b5c0ad94051bf237eca07914505c60bbc8c591bb014e0d14a0982d1059e483c20a8017044e026c0dc81eb03824cec21b83990726421c3b4921323fa1ad413c82a10d3e188476181470bee14344808848a81f5014a078f74a82f00ec30c84f704461cc412f825b0806505a94ac12f25295096371860f0d35508e0c5941ea843088c169540fa83e0b5ca07541f8a4a482aa0ec4b527514cc612d8259002e1ce49988070a83716bca0cc8e311691cc630a869f0e6213daa0bc0ef07994d4e9a984ff282b22bc40f54138dc65046306869aa81f00ec30c940d8d3e166427b540b806203e2a04c52f018d501e05b8169028950169ef8f75013e4b749ef8f7524220684961410f8216043c00d5403816e0512a00c12120114ffe10c82bca6e34ea49b853fd8042203440f885b00a608fc28085f709e54fee013824501be17dc9fcc53509ed4ee610a841505a54db616782d1042a1054408884502914d5e40f88af09f94b0e291920a95030cdc04d493d813e4b7a499d3d700e1186e01c84f68c17182c30d871a926304a4479492d816e0522495c62109fd249e27f891f8d5a247648788b6923700b414b8070922f00e42a284f6921b00f48fe93e50a1613f247fc0bf01e523ce14782a107e10fee00e83fa91e31d1496147518afe2a022f5c73f0bd518ae39f862a8c531cfc314473b8e761d423d9c73d0f651ec639e87b087770e841dd48e9830a4ee2456c3ab26d9226e456889a90f322b443c4875915a21d237dc9270df520d649388349153249c478481991522062453c8a9114d21ce4548872909722a4425480f925a203a42ec92d10b922ee47488ba909b23a442648ef922e23ca05dc933017523ae499893091cb24cc47745ed91ca17b2452c8e511492376486893c919f24344674811923e2042466c91f11fd22ce48f88cc912b247c459480d92562032449c92b11b91bee48d86fa9123247437d45ed91d617b21e9c89507a520d644983d2902722441e940bb906a02ea006c8130019203e407800c903320640064815902a0032408c81100192036406800ca667061c04253218e864c82943c4a92665155e3a392868a6314c42ab531588224c5213ac74704e918c63a38630a5831d0c96052bd8e864af2965c74325952a1e3a18a8685671d1c15947b78e8a1eda21dc3ab087510e61d584388f7b1d143de4435875610d23adc7430eb51d5e3a187568eab1d0c3aa47bb8e8a1eea063c3af018d0f361d483cca5131d1c94446358e8e18d2316c7470c5918be3a3862e8c671d1c319422b875a08aa942c749250915563a485548ab71d242ad470d8e1a4d5a97dc30f25f54bbe33b92ee91c7243447153f78606)) (q (ReplayFast.packedGroup 6 0x16f401f811d003e531c8a28281009e2084413882500b22174487885501b2079c0058523047e48441aa83630c1a1ab4310920ea98b3dd4050808706425312a64d20d0a02007c03d935721d9531e07d94c58a464842a61c1952893027496e53dd8b8615444219448a7234e44039429d9eea4f74843819525ba027414e54bd8bee1dbc347429da97a46ec7ba93dd210e065496e803523fa402403d90ed1d86007c08e803f012a025c9068153003202cc061829d228a0a04027882100b2036429a84f113ff14049ab429da42601ec87690091d8604748dd8f75006a51349b7921123161af419c89ff15b204c420286ed053a5306309825ca97b3dd49ee9087296706549efc0a125b94f768fe8f75006a402403d90ed016e4f7c761811f297a52cc278853527ba20dc06c94c1004e4512a60cf75006a13c429e8877237647f407d86132422483c3678509241a155437694bf8aa2334a9eec07b21da4a449ee54bda0124f7c76180b71eea00d403d90ed0156021402094b3241a13c4039933d0b8615440dd859525e604145a254bb912a2112a51c84700194f7e03d90ed003e246405b807b21da208442193dda92e48327bad4a31eea01ec87693dd02de40240af9087017e05dc905815b27be08b4a5cc02b0a8a245c07980f90e6e04b41e554b78136071c0e488f3296b0fc409693b2a83f04442ad53dd9eea4f74a0f53cb85264f2a9eed213241a47f47ba93df004a528c03d90ed0b8615449ee9211296a52c445888b5105a238c2d687ab242a1e3c03f93df1eea0b5c177869d0dca46eaa5ad1fd241a15440179213267213c49f286070a7a483c31685551853142461454b380f643b49069213292e211444a94b18a0214646fc920ea95f02fc00d822107e207241a4809aa95b057c0dd85af11be23844218895028a001c27e54ab880a0f32a54c215255d4f7e9ef9144a94b20ac457883310e224ac00492aea93f088c187825aa8fb0104052891aa76f0d2c9db53df9eea4f7ca0f529b805a0104052929aa7bf528c01680411eea01ec87693df02b6057c0b79087201202fc2a289170497006c12580f8a7bf3dd4a4f91fd2946146490785011eea01ec876920d2426170c2a8946d116222d441688e3294a51f49ef54a7832202fc0ab54a580fe149c16b85ad24221eac30c92150f1e1a7aa51d1fd1eea01ec8768ec3003a142ca50d20d26af246401f855126ad527e07d93dea93b096433f869aa93702cc00580f90762090aa4cc86b0581525e0dd8144a7a307249e85495817e4d742d08157039222b2a49c31b04b152469be81e0a91f02cc06c548d802e0972a45d3c11231521e29c948691ff064447f5489816e0362a43c11f01b1521605981588a8f1e542a385a0a90708a42fa5481823a2502a3fd45b0e3551f6011802520124514a3dc619122d51e614392b8a8ef047402854758bee13da065c26d069d01ee065946f00f551ce3068876a8e300d4045546f813e4b72a35c0290152021240ac871102951a620e841f04c151361938033011550160568321011137ee3d2883089a31cb4203875880f7501403d84d11bf64f9630693389bf7134428c807a9bf31544a364c298c4233425dbc40905550d0e1a182ce8d231da421b44d19eea507ca0284d100f64ce430a8607005e13c490780cb1bf237ec29e871b0f0e167c2ef9215257a1d3c90691fd0aaa15442848cd489a33dd4a0f940509a246ec907807b1eea032c01791fd27ca30a4095806f025e04a4a26914505de0a0c34884ed0a864bc42f98b5b176e2ef4326874f1776485434a94558bbe167aa26d1fd005e18649f983cd04b24e0416b944d231530a603d802f09a2028c02080cb280a37e46fd807128d230a448b85450c2a03d420183ca985337ec6fc80cb00f6134401780a3008201c4a34914504f247f49f29405237614049078f750d2214d4276853d24264d4c361862128da0cac45b88b5102e233c33194550e9e08341099215038a070c0e084dd07e2031c113801a8d230bbc8fe9405241e032c27b86070c5a168490986910d2e1b0c3108c28a8d3028c020828d05364cec04d820b041a12bc2ef84e289a33dd4a0f920f00f6484c0658df91bf64f8c80480a30a023dd4017946923fa045c03793e528d651b429a84ed09a151b631084fa89a3008c0658df91bf622c445a8059119e134484380b702ca0362a35d405019613dc2ce85a1040e1a4434b839ca8d3028c020807105420a3c99d809b06ee082aa33c73707a1519637294638f1e1a72a30c0af005e186418d829709ee096412d8739002e01c4095812f0799517e441836aa8bb154427e54558b6a177c2c1874f242901ee7ba8ec300f647f42859454a6a71a6c34f878f0de101ee7ba807b23fa3b0c9078515280a03ec8a2828726a6484aa2dc0c10a65516600c825a81f718649dd40f581f6004407a545786120b3a03dcf751d8647f4280940500f6146aa2ad40500f7183403d941e89a313440e081530b6a00449fcd3f90b094d4e01f862126a5500e0b29402a8a31b843cf407b807e007448b93e5201213f4090807b11714cc630c803b27d524061849412819747f49989405019602a496a91450052021c18a918b04320c848dd81992012009c0c39087016e0684905890102b60104a288073022e14e490980d9255e514e438883ea8a34cc4a0280cb0052) (q (ReplayFast.packedGroup 6 0x3e2a05c3a9075e502aa95c51f1aa154a60d195278f26168aa92c1a309b21e4c24a4bcb85062f2aa91c51f1ed9548642388c2aa3f0a0c1db8244aa3b20b403f551580465452086c10d0035546e111802d04b9546612e87010799545e01f93d8aa2b500c0b28847106201fa89ac739079d336617f82fd2269333e66791c105f244fa667c2f305de452a548c2ed1e9929e65488ccf19b229e42b28a7e99b315b42b38cd8999f2a446678a770afe3352548d5152a2e2a242bd8a90aa2f16042be8d00aa2b158c2b4856b1539544e2908f62aa23147c92d550f85120a0c74e54c58e425312a86c72508c60ef43c08cf3903624da66ec65b0c8a3372321c6430cb219745e94cef8a4e359a675c51f1b392a0e284850f0a2a3b423a8ca830ea233ac2b3856119e533ae67785731a011d462bc87510ada33aaa85c5511ed15426039807504da4a92a83c5510b09534e01494d291cb055c4728152aa0b06ac18e8088aa07103c15755018316054aa7fc03509e153f609683c1878203c2a22c0af288953ee0ab94f980320b4aa7bc03f09f953d60398075020a23ca3d8c42902ad1a063408a86895312a43d854f386720afaa78d2ef25ce13d2403c809100e1c9c54354ef8e2a0fac31a54ed8eca24eaa75c7330ed24ea497a83d7096a4bec1e544cb8942132aa74c7670f714fd601d82230c264fd2a73c30725914fe69fc807aa8ef1884a34c66127bf205c45b53578ed20b4a95ac7ab1a41484e01992b491cb12dc456486791ca219a10ec07b0a36087475785211c7a147428f8ec50a9e3b2a784c031034e022a2a9c01f28ed08769098f090a36140403d851d0a3e08748dc91ff0a9e481210ec21d29d6154c90d91918642504a6ffc5492659154e05092cc843b01ec10e8ff5003e4d5c8df421d807e176410e852911824c8c9ec900b201e153e37194e6843b1ad410e801f2016539c807421d8d6a00fc48c8821103e2094457885509fa1d042a9854f043a486c409c3210a770284964421d8246539c8c893df1bfe403c421805902b6065440981e701b2035c845880f0a760fcc0a4821f043a51a2a73c03506421834a7354e5831a4d72909c07b1e12146c280852129ca3dcc90993571ef147f699189189e133c2428d807b0a3a147c8fe94e8a9d746f4a4991c0a9d300d486c90ef21ea0c8430686e329cf022c27b85990d4147f601a91fd26b646f28fed3db23f93c2603d851b1e12539628e85210a3e3ddca498f7ca9c71d0c34254a18dc61a6aa49c60d122d3c267848c491c793c2603d8f0927fb14847b953f98a423d82784c5011e114e8629a935580764e82784c03f242601ec2908f090242014440f88af09fa15447bc40dda6aa03729d2c5430a7a1c6a961c219101d484e00e801f1e11483e09080d8a41b137c1ce520b815a4b6a409d00f243602dc40951fda876486a8ddc079118d204e0ca908a817702ec409424190ba203c12080b3274945163c7859aa1db1864a4946398c8a18e411f4f75843208fa761c89511813126290807a8283147c03dcf7500f63b0c014814102b60274042429d84aa03d203dc07b1eea00d487691fd007e048c285829d2416173c624920d26ae154401084fd228a22d430988cf27f1402604a935c989301ec87691fd0a16048c01f8f75006a483c624921300ad0a7614e900923fa142c03d804b21da4cfc48b851b0c264b0a14ed1fd0a1601ec876801f294105067ba829d028246ec761809d25ad4e8e0048052a4234f240a451bb9eea050403d90ed23fa142c8dd9211289a4b0e8a28021294146ee8dd8f7502824dbc8a2802123fa01eca5090eca3771a248fe8f7502824b74050829d0062022c19691bb0a0214349d18876a3773dd40a092dd01420a74018808b0d120cb48dd8613122e4b0a8ddcf7502824b74050829d0062022c344832d2376012c907828925b2093c28d8ab8a5b3146c43b50878ed24ea20a0d20d23fa3dd414e818d210e01ec87681bb034e482c2de80310282010404e85510b5e237c4708843112a051400384fd0a0213c496c8072828347f476193fd0281537e94f823ea7fb3dd4040920d00f643b49fe921125aa45148c5c02113ff142c9ab4141a3fa3b0c01f920d27fa48440a0918b282e451401089ff241e1434a3c9213903e22bc495921293ff3dd403d90ed0c1a27fc43b4141a7fa050490853fd9eea537c14e41419d8647f401f8f75053a069c905807b21da173c091818d210e00c496494e3014245148dd802104320b64140891927fa2084412886b10aa0b040a081e0a9c703ec30c851b09ee5276077949ca9c30a0450c4b9f8c422e7aa6fc1a72585537628c93e4a9b70f5c9d454d985be0af2a6bc00b057953560ca8084a98b0fdc39d54b181b2001c0284c499eea0a1c14491452376028495a4355816e525a14ed00900f643b414e920b06aa14e490685bd23fa52c47ba809d006a010403a8073081e21dc043824f23fa484c33394c52376148c90893e50d260c5490782ab23161884361826d06723122a58d4b12425199e33382b2a96301ec8768501296222d408f8551119e1612a69c0ab29a30c8404354cf88621db2a66c8cf1169532e29a876f0b21532630386150e35531e01f801f0a1a24aca0a947686ab47f4761829d24163dd401a9009241a484ca6494c523763dd401a84f10a6a21dc2fb807b21da) (ReplayFast.packedGroup 6 0x4ecab06c105026924c60578930ab1f028cac7551f804e547aae7d30b2c25337616d95ce97eb33745fa529785ba4a5aab6c7d32c19336600e956c97cb0bdc66c46438c862f92a7ec02b29f9509618d9424a11f0c3c847522f862648baac5c4b12c3556060159580a667027c9995529815a562a9fac5df2a510c0e18193f4a9d711d4a7554ed894a53b2b2ec1691259582e240960a8fdf1fbc9905135880a44d2298c7490a614c56394931493ef27d44e187d513ed596e05784d507390e96406881f00a50e8e1d183a505ce0b02b2cc78f0b3d595e0c5859eacab13241b656538f364a72a7cc42929f20542b28c6a70b6100363d2800cac9f02ac909564d823a035ab20c51127b158b60c8935cac53205416053e590b64adc16043a7874e0e9440653658a0e559a94ec1970b4124c694e8073126201d294ec04500864a54479800ea45f109416852278652021a90fc1a51051485602c80d8a29b170c2a885aea1f300ac9b2491b8256246a847c02d053e088c307825a938b271490a501388261d62152c02f0a320a927c0c02b25393b3e31089e8938b3e0490a90f92c5a423c8a68ecf0052271445f88430a3a20a490f81a72c82404cb229226a45b17648e1c11f03c127164e28501229a3b3c014851d0a3e487c91785192c82534c91691c30bb255f24e2c9c521f3453404e8ece938b453476789c527aa58cc90f49c5a7ca4534767802921f201ec2ec89c50bd220a42ca84f0a7cb01ec8a68ecf0a1e48b49f29628ac970c54045562da29a3b3c014809d010a01ec0ca962cac93217c4365647a782015a071c0e30035539678481a7006202fca72939b02ae03cc2d08733096e22b4202830d079559160ae8354ac870c9c34f548982ba5222b20d35b21f145368a68141245d58fe3958754ac7b013cb1dc009047d58e642f887eac6f184c9dd563580724faa8a6c07b229a58b2904c0ef04b14536b1c9635241200fcb1b96392412151448b94370c1a4534a3c922cac734824b1a803f103e22bca2e9226ac6f4f6480956358a164822b19c51d00f53e062908f80ac63015cb17d29f047558b628e921eac5702b496e56298a3e48bab13c031011558962968554ac47141449556218a1a24aab0fc2ef00fd587603a86732ad5586e0f784e4ac3311e41639617896a22b2b0ac0bf02a1584e3dd888f0966125a97ec65125f958463b1877aac1f1ce407694aa8e3f1c7c32a873b87fa1ceaaf5c4a52bd5221644b88848d031cac340560d8e3a196c39d560b8802582639983caac0f1fc420692ac9277225c49d560585fa0bac89656038e4e1d52b00c7250ef557fe25d87baabfb1d843d955fb896a10eaafcc79b063e126aafbc61904bd57d639485f2abe74adc15f55f18f26167aaf7c4030e6e09441e755ed8c321a6aaf5c7650b521ecaaf4c01d2a39579e39684070eb55796203872d0795578e30c83250d3d578624585a0abbf228c41855dd8dca576e3c8869cabb337ec03f55d78f361a72aeac11325e1574e2ec95d18d9214a295dc36d257601faae7c4192b124f24a7955cd8906139aae5d35906d95726014809d010d571e0d595b4ab8b065404555c384324aba3ccc7990e3557060cb95c0ab730484adc55c188520552adfc219058156f60c692d6ab770bb4ab955b98a2a015aadac0332b6956de0198323010d56d6191808aa53305cc94c4469898611a2ad9c6210672247aad8c0b710860522ad7c7850e3556b61f582a8ab571fd410955a9880a0f22ad3c1a5011556960088156ab47106416041e9808220a40f4809aab4302dc02c8843113e035c0a1c14303aa119aacfc55113a156763108baaaaef0c1cabb559b916e243c3555479804251e248fc91f2acd56663d58d24ab2f1ab4488c873122117be2f7862cab2b015441c80d6ab27505402a5591859a00640ab52b9807e143495c94151255563e02082a1051e4cec04d44698eea11a2ac6c84910e20b02ac5c19f063a020aac4c41902da0522ac3c195105106fe06181bf02a5561620183c8ab07067c0415581817a049c07b5569864a55a230bc6170c121c6aabfc02f09e955f636d8528aaf710a41685579861e5082abbc0a1068a021c00982ce878f096c12c8225078e1c6aabac329011155ce260836eaae3142c01f8551283613f2ab7c163028955b60ba807eaad7146499c5569844610a41695567807e13faab2c4c90bb6079aab1c60f0d4155860628532aabf176428881232a9e14a2aaec7910d41556e0ca859caab301a4207813088371eac355426188360982aa0c5d70a51315601a84f681ab550406a80d118a9555e9ec91bba37614a262ac0cf18a9555636e852881ab03545015553823a55461db8a0094d7148479c40d594aa0354535554fa376015a272c40b09c9553601f945caa97004427b5549870e139aaa3c01904b95236a468070aa8b19fc1565543805e13daaa0ca0315ba034c57b553f82f654f617c807eaa7706a407a5539897a1eeaa9bc1ab011554d601d84f699bb116422f844d18992b2e5658bf5159210fc5664bf59596110c2248be697cb33745d7864117552b2e5658be508aa2fd2a99cd93076e3732a92c3ab07525492a98cccf1ed9542ea858f62aa5f068c24b4bfbaa5e30145f9843f17f554bea978bf508962f9aa97c44508ae2f9289ac0ed2269041e0838103003554b60ce85450072)))) (q (q (ReplayFast.packedGroup 6 0x591479b400fab52003abccc041014a0d2404d84b107355e4e1a2830507255d3e0e0974eae7f5e4c34d530d8e064c32033c0672e7d5e5e02080a5013607bc1cd579589be177c10957938d320dcc10582110b2e06d2a5ad61329695d4e97f849289af0c7c26b558b81320562272c4e500e14fde8cf82e322bd380e18f86e52ea5376616b82d1096e5d2c9fb8397072601c4205810503960fc4abd958b0dca376417c8e02af230104052809b03de0e4abc7d501038208442f0978f02b21bfc3b49431150e200abc7c15902a6062421a44d78dca135a2f6c79b0bd953d602080a501360c24b3882cf096e53d2bc6c31f059e48bca7ac01329e95e2e29392628f331e2c3cc5313ac0a4c4c8d152758ba649d22eac5d524a15e260b7978782ee4082980c70726015e169758aca95ab115c56a578380820294bc15693ad2601eabc1c09b07365e06082977f881604d2bbec53f018203ca4b7c64319be336c3248bac92db25b44b387cf12dd03de24480f6aef35de48b1577b912a21b2bbcc2f900f55dde91586c51389596e0d184d5063e1e6c24d96852bde596abbac3eb07b204d2ac8d0bd05c6433aa3fc00728b9013611d8007009a035aa0ec4292b214d5e9ab941c95bf115c56f45478a8e16843c3947eaee7052400582c0aee3217411d576f8432568abb6c31f0d3517462e89685115a1a62bb5c7ab1a09557618f955caed3089c16a447588ea03e2bb3d15d05c64672bb2cbc1178e1f3c5ce56838dc65a0abb1c7ab0b595d863cd869eaebf104c09a5699ad3201eab93c3af2e4d5cce0d49732aebb063c9ae44d789ae0e72badc3a9075a095abacc27907391ec60cb87b0ae4b0a1c7ba54e3a9c65c92babd2ad0eb21cac2d0511f8aa2447ab92c25d07525c92baac19702a55d4e26b8398aea31dcc262846aac9359247ba574f8312082aba6c8af29ed5d2e1d583ad05a950d60c0816b2131201ea1a8807150e1bfc3de57498f7e5d243659264877f0c5c1df534b89aa4d2aba4c6b70d72499aba3c7372955246e057891aae8b223c24a574387520eac248573b89aa5ceaba0c7430e8a2022b9fd34925295cf639585f2ae770c5c1ce45ed832e167a10fc21f0bd952560c89494ae6f06442d056db84465cdab67d6cf0a5b1554381852d2db656040cd83caae73170cb6a57338b3a5ccc2d05737a76e5b3206ec00b042a0372b9ac4192be55cce3c985e6aa4f06a4a93573183160552b97c19d0b455cb60c5968aae570a2495c57298d7a1b3c9325727875203dab92c40107e15c86858862121594cceb909332ae4704840b480d8adc71064a7948a5816e059c1db8145114a211408b96e2ae4300440e0818702a55c7e8f091c70c424792ac1c3232b055c7612680f4914b059c05b820d042606e425f814510922114452883b08d6037c3b785350b454f2e9e59295001d5c6e3108660aa030704a805719805a04bcb33571782c204749b9c3b726e55c5633f934cae27130c8885711834a56d2b87c52322b95c3635e96ecae17210ca4b5709a55e4d84b76537f83764dfcb22570782e20362b82c2d923455ac608f96b0ae072154440570189661eeab7fc51d21bd520ea41871aadfb05840a3c419028d5bee0d3859cab4f00c418895a6a58b14c407c80f3080a4b129d1d3a304755be636a82f52ae55bde11285f4adeb1304b7656f386725aa2b78c16103cd4d36019830d26995bbe0d385a0addb0ce416d836c95472a8c695856d1a115bae1f383eb069d5ba61ec834eadcf064c19656e58186006ab71c83b01ad5b860d5832cadbf1884b5156dd8d823b3a041c1a501055b6e0158127017a03cab2ac6dd2ca95b6616d9572851b0a6c14683f0adaf063c0ab56d58aa25ab2b69c00928b95b4600d80bd276d5b3e09380bd02295b3600d82d50136053e085814ea6eb06ec9ba56cb85ca4ffab64c6cd0d7647cab63c6c90db64a0a9a2c5c726895b1629a8582ad530b6cb5456c38bb214a2b60c9d700d62a3ab5fc3c52a754dd60b09374ac7b14c400d55e186721abaa72d3232c794e6e9cd818d1e125784a7256abad561a3ab5ec00b01bd5aee00a819502a6023404256b987620382b5bc51d1da55ad60618158ad6706542d056b182e2079a420c11d2c8a057405b8840ad5f0b6c0b0841929e64f240a356ad837616bab55d6ab06dd569618884290326569404556ab920621f2b54c4c108320db4af9887aad4f1eac66256a5832e0552b51c3390d59053e25b814f03955a86264836ead3f498cb4ec52324a55a6e0ba81e4ad3305d40bd8fccad2f01040169348a8b30044a2c569582ea0604883569385ce0be48965691a2ce0b8c8d3568fa2ba4ffc8ce568d89aa126ab45c1c102a95a260538349038a026a26dc4db05460e72b43c12b27655a1618f96838f361a822e8c3090d3516e62dc85d1223d5a0618f95d6acff397473796451dbd59f68369645233d59ee8b082e3234159e67ee82e31fd959de13c8056aceb04742a9800701ad59ce3719562877f0a541df41478376051ab38c34505a159be1a2957aacdb0ea41d58498acd70ebc1d58156a4eb171c2ee9274acd30d640f25667853601c287cc041014643e2a0ec2d3283a0b3aa75c25f29d61a7ab32c8bf0a51598e43988c6923f188448f56618f36125a1dfc3bf04b1597e39b83caac371d2408883f0a9c71d1ca715613824e) (q (ReplayFast.packedGroup 6 0x1ab20f1cc09022200bc68397c919b651fc0f18f8b1e5e3e1cbc1c5c72f055e7628e8f84af0702940208f871e5e3c2c04d81b9023e5e0c150828f27a23c7405b9645108a210c41d88df2f9e5e747018f72af073c2c0528041013601c4bf0960d2f061014209831f0dca3dcc2f38f8f076e1d3c63c41e382225f246838c0928fe01040528cdb013606e40f197819e6a506e6fc85510b7e506a0f1d7c91a0e02940888c0919b651fc0208505013606e40f197d91e21078e08897c91a0e00bc0528c0919b651fc02086c10a0a18840f1851d01365f9431085050082029404d81b90bb2047cbec8fa91f3a193c18f8f79076e5e04150806f0792297abc0c0a50082026c038960d2f06101437285e718e9078e03a82b303c551fe02080a519b6026c0dc802f1f5e3c4c79b8f891f4e171c28e8f9f2722140408f914d0c9e237c470831f00b222547bd947f2f9d336e19b8345068e18cc66d86c12f023e2c7858f530a3a3e147c393ff10d62424436885f0432009c9f38f8f0dca1e3cb4086992f7e3dcabc0c6c12fb5336e1a283371f5e3c4c79b8f891eb64ffc2ec850310da21bc41d889511c614747cf8fa7023e1544a2e85ad000e1eacbe78fb31ef60c7ca324c098a4204420f1ccdb070a3022088c111014a01047a297c91f2a3cc40f18f93013606e47c1863f8a125f620f1cf83066e0d147aa93ff10da22546fc8f928223029401797c9008204448b090bd229e078c04d81b92722457c31cc5012fb1078ebe4811122c2453c85e8fdd1a0e458c1a38633023e14948ae915f0c42029427286b50d7e5f8c8b341119a0e5f240f18639022218fc91b56518a4a48c231fc0a5008248cc80a90fb013606e4012802f2f925f9408f85c30a4a48c4327831f061201ec8c983b7043216c431f86e50f1e5f9cbe0885b256e224cb2882bc8c7f48cc87d85c3202a047c91d85e7098a2a64bc08cb48b6308642d8885b047618fc12145b1a56e224c15e86a90b61193e9c897e128ca01bc2f38a4082235f2468381e30c72193c088910cafd314948834111814a01048848fcd0c42026c0dc802f2f925f942a88df9116222d443588e30a4a441c08890cf27fe16cc35387ab2fce4442088c041014a026c18496712fc2306425b81108c9f341c0f18041014a5f2431c809b037200bc9c885010a4a193cbf297e92fb2408abf4c219005e0104052809b27221404310802502de5fb492e811f2fde1efc3728e032fd201ec42d8861076e22bc3d280d7000e24aabf7d2610bce1d3c2ed8a991a36104cb0657ed8a025fae0dc97d8afcf1b94701878f00f61a641db861507a231fabf2c2b30c6601c41ec960c8c9f0104052809b2722140431081b92fb2193c8114111822223ca327c041014a026c9c8919f24ba0c246af811f2fc209cc0378a428c73009419b8345068e18cc292864f246e40548c9923104324ffc436886b10be2424bf286af0c721acabf2d2330f5648ec37297e68c9f0d1419b864f219e4ffc43688951bf24422327c621066e0094bf2821927fe21b4435885f112a242435686b50d7e193ca36855120460094bf4d25d24a24984bf3c78f2f815f961a291a31fda467408f97db0d6a1afc8d3919f2fc71e3c2848621066e170c2a88df9116e22d448788cf0d66161ca3287a70e960dcc4014df98a1237e2bedc621014a13964f483751329078e052802f2f9201048859235204a498c0b784e5013606e492d9391023e45342e185510a02238447394ad1166216484e858503c607240e38535097e23ccaa183930d260e6a272d10b204a05bc0128337068a46849ff8871106601fa1cbc041014a026c0e483091abe55ec1cb839300261b942725597ab2e4ffabecc551229a5064a36464f8c9e19747ba4d079a0e5f6416b82fd05ca0bec28f97daafc301c4bc08392afbf00bc9c857db814a01047988f0d1f063d5403d8345013655ec7c981b92fb63c7a683cd072fb3147cbec57dd9212242c4358895057a002449557d98a4e3d12683c51f1a0d5c6e282971a9a0f5f54be48d0705420a3c02080a52fb2026c0dc93d10a4e3c7c7988f0d1f063e4cbedd3dd2c895f6619b83452fb15f5628f97c92fad341e01786890082029403880752faa5f6c04d9783020a5834374810907b20f5c20286330396147c2fd85271e623c347c18f930b8618842a88cfd1a0e31b42f187f309da0edc94e807aafb70cdc1a2851f2fb31adc2938f551f064ffc3109596afaf149c7ca57d58d12147cbc58f94afa71c443ce5785835a5e12be8d295068e07a2be7c02702e25f32610cbed16ba08dc61057cd876e035abe5c55119fd0426084855aaf93029402082a4af8f059cbe2c4192f870864170958d12595e5e0209689252a0d1cbcb57c1ad021a6403d97bf8bee5ef61db8242af7708641db82e10486216c95b88af11260af4bdcc4fb0d5216b2bdbc5c30289020e18e8082af6b0b947ba41458aa206ecb56816111be2384421889528fe0512a2bc029014a0f8c1f7958f06e2021a6cfcd9f1b3a0fc26afc34528ad35766af8d5d07e15ece5dc8d0b0cb63432bd8c02d2eb55ebe7a982e11ee55eb67ab82e11eed5eae7aa82e100f55ea67ae82e11efd5e9e42188df0b615e966ae82e11ac55e8e7ac82e11ef15e8612180e12f3f1e94430579d8b621eac79e914d1f1d4ad63dd8fb30d8a4ad2bcdcfa71e26) (ReplayFast.packedGroup 6 0x3e44af8833298135f2408281110c420104b4480a50a4e14842928cdb288a01c40e182b32b1e0dc41bb83791811336e02096891262029403792952f2e0d1c04d97910372511c0f882d72a2a427c3579098981308444ca96932626596c66d869c914b16fc2a88df9116e22d448788e30d5a194654085ae870b5f241c28f892f9230221c2d7c9070a5f5402081052d125f24052802f0ca2229404d8347252a01c41b8837706f2082c10885210a3a3ebc7cf8d078b2e1a7266dc7910bc122960209689014a070ca2388f3288a4a54bcb81ef03e20d1c1c985210a3a3ebc7cf86af8d2a167a328d7c9020a09dc01781112faa0104b4480a51f2a498c8d0902524b64274b3d8025043215440b2852524a616c404d8337068e4ffc94a886d00e2217c13c8379047e596c2fb973e8b630104b4480a50372070ca0f9447288a2b440f8831f114a01ea1c2cf4b0a42458213bc0a5005e0104b4483450136563c0e181c100e24a54113801b04ee031c38a862c82230104b4480a50382026c1a39295288a01c4061837706f25e3a082c1050222534cbe483850b62458c360922f22ad16c608285b10a3e453a2d8c111070a5f2495a4385820a0444a6997c922c2147c8bc41058ca20444a698385014a4074964831d240a0edc0139577233248dc88085d92f92336c36082d7008249246838105013606e42d84105a5920c7416b8029066e0dc41ba93ff00e221ac08295a90212242459d8c6f0b561aba1c2c0a52f9204443288cdb0d6e55dc020906b013606e4082947f014a4b2418e8029008201c415083c9070a0b5c35b95771a0e380c28f901500f648cc01383b70b8616c2701cfeb1c064622835c0a525920c74014957700820cdc1b8837500e20414ad4906b28ff147c87d506ba846561c83596cb10de211c28f901521225914919506ba32e41ac7f5918903760edc59d54238a46147c9184cdba9a6492c28f92348ca30444be48cdb256a188405292c9063a0b5cabb94d31a0e1b04813925d00f6468c0138df9076e0864458885d0476194412152b58d6e48be3108d07814a4b2401495770082341c04d97e5020a01c41c289e89a0f029496484e585ae0d1c31984e499b7044405292c9063a534cbe48cdb24c64484914927d0a0617640a290ad2b0e147493b4cdbaf92336c28f910a99b7044405292c9063a00a4abb97c90082341c04d93910a02041403882a1051e0e141e493d1283e336c35d925b1e7f01ecbdb909c99b7336c81a92211c07047c1db8a60820b4b74014960d020a0f641eb81cb2b0e052c00d822b0e2a1c042f8854b09ed341e18e8029008202941b8837500e20424ad48d070d76496c03d90251bb30edc2a889a49a0f544466dc51f204a01ec2a883b718dd087e31989e883c75dec6fc4111af92010405281e302223d147938f4b1e86087c04d81b9153a3d2210fcf430c421b0419b86ad121622546fc8f488223078c68397c9043e3e247c18f2f02223e2c7c3802f2f0504460f1821f1e5e0d241a280a52f92078c10f8f891f061b0408882d71a0e01047c597af0bb200bc29b83790d361a74b4092ef0f22178c7c787af8e9e347229bcf8709ae01c47c785e725821eec3a79598843f078c0888d072f921ebc02080a5013606e429b821f2f020104052809b0372087c29b82d7150e0104052809b03721b0431085d9153a3c4401797df023e5f84bf2806f154a2a6437285e6953b1414bec4a878a0a5f647d447afaf92341c08881e3066e087c29b86c10c421ebc356890b112a239e6fc8f348f5f0cdc10f85370e9b141436086210d5a243c46296c28a6f087c16b8faf1e6e14dc7d385c70d651bee28e8f9e8d6702940208fa7013600bc79b97e10aa20a8414793d11e465e6c326d6ad0c7f212c473453785ae0d147ad82e11ef60b0e79b80a500820d242ec802f1f4e154416183791f4e3cdc2ec869d2d021e442f192b485873e9c26b80711f661eec2f381092ed5087e7ca8f311e1a087c05280411f26026c0dc863f1e61087e7ca8d6d1ad20cdc1a297ab1eaa10f410c8f93023e142431085c31bf2154445888b7116a210c435890f119e591416186ad0d66161c2c294ed0c9a1ebc3a685371132087c37d41e383c62a1c290914e950f14840f1811105ae341cbe48041014a458c8b090bd1fba00bc543809b27225f84917915f0a020a84147807b0b864f440a2905c950f42f48b08337068a4fdc08f85092d2618842e18df90aa222dc45a94ad121e233c82e86b30b0a1eac29a85392d22336c8ae41e38222341cbe482f905c6078c79f852105ae0104052807b23260d14a11809b21f648dc80a8013044e48ccbc68e030e62376491d85e7150e01bc3a785c9023e2a7279fc52103c6044417c8d0700f63cfc017922f814a010404d862105ae5f24bf097e527220a84147850128fe4434ac891091c0648bc2a89111258e586c3a78d0ca8ff1884bf5902324ba047c70197ee9e7f0be403d82e3068a5644b3c93f7023e14249898df90b86154445a94ad119e41b42c385850e9e14d429c96912ece336e3c7929c83c75f240f18c098a4248d20f1c11105c60be416b8d072f921484052807b2342442c931834529ea55ec7018501213a496c93385510b9252b2088d7c9008202940888c0903c63d0c7938f4b0a0a1b0466d809b03725f647a44cdb8c420cdc1a28f3f2fba))) (q (ReplayFast.packedGroup 6 0x7040ac4105814a041421b92cd29a60dc442d8c458a3e1474920485ba462148c91b4371820a10dca6980a5259a198402092dd054a4b2490f818d06e2026c0dc85b30a02216c622851f0a3a49c2622c0a5008216cc28092dd031a487ca6992cd0a3e147488b90a72f6e486a42dc85b18234974291925090b7216c88688f38a46441a42dd7d91e7d16ce96e802b00e603a4a7f4371814a0d1c1a48371296910de08286610b6610dc7c38521246510de08286610b66216c7c184372f3922361849670886f23cc05281050cc216cc42d8f830082151428f8f8b18220d141849407013659c4a32888d086d3046082885b0cc216cc4798f1d1e863cbc7a98219280e5ebc7b98161083256340a348f3820a19842d9885b1f06010401580bf00364c4c7f5979c90b7148408286610b6623cc42d9651008202941a2809b283e00acb6680190a8a245c2998527246e0c24a648c4505a1216e08286610b66453c012909123260b8c42d965091e70414330802b008202fc00d93131fd6229629096508cc300ac02080a52d125a1c9f188f30542511cb6745b38b6630447c994450b6604146088f931c06029402082a5114a1414310802b0a8a245c33083452d9a026c00c941f0a66147c7d483092ce25324622d465111b1da42f3859a8cc3041448b85f71f261b047908f49111a3d6413c82190cc2501c47e97a31ef221acad14c118b66506c2908105014a010415285b3114a1884015915f188a0d14b6682731822178c92885cf13b9304602080a5068a026ca0f82a500565b3413986210a8a245ca03807b05f2149c92e83090c2a519460c8c110eaa179c2ae855f184931162d9915f004a380c84d93f7233e4f8442dc219020a245c44685f704f23dd4a03885b00f64adcad148a5a6ba3e9a2d9ce03020a010405285b30c72188462286c111492a760dc8a9c988b3c7c798850903765f6231cc0a500820a9479b8f951e46171c281855103760514b568f7b11be2384421889528ba001cab794071f3d16ce70180a500820a94082802b191e0d14b66809b04e606e4a0f863928ae14843108df90aa222d462288e30b661a9c3d58d0b2222149c372910c8c73010405283450136507c0dc82a500565b34139922f0c4218e4a5bc5e3070918e631c933ea45f41ac99f94070a02148479f4c8fa45e323c95ac5212fd1323e9178e03256a18840528041054a04142a28917111a17bc15094072cbe5604479855b0692026c25b8521219e412403d85510832323a917ce03256a029402082a5020a14249178545122e223415094072cbe560447983492fd6026a917c105005601042f194b7051e0acca7a80bd003608ac38a8555245d53d6a5b8041014a23cc2ad834929ea026aa5bc105008202949d99613021252dca7ac5e3039648bc1f28632911b245c02080a52c26501c44694b7813651fe1a383492969223605281cb09620264bcc888d07254ad60528041054a4ad4a2bc52122154ad60528041054a041429092b4a80f1514b9952b5a13a170c2a894ad0a024cfc8354e03814a01041528105005602fc00d82732626380c9d981091fd64ad42f194071f26511628e8f9ca80f501c9178f312853147479954078df63e5295ac041014a041401580bf00364c4c1528273256a3fac9ae8621280e506e2909108a80f178c9f0934513b94f862929250a6bb148492d5313808202941a28227296d4ad60528041054a041401580bf003609cc70193b302123fac2f1906b0c4248bc29091070aa216dc67e522f8c420e162e18384a0d7148429292529fd71514b9994949c070a3c150802b0082029405f93d10136562c1a4801b26ba08ac0c7870f08690e162a88cfc820b010405281052d120e140148d079a0e5f440384d0780825a24a2b88f299b715444ea441ba79224b21c2c1052f9209dc1c2841b202a14847854c0990d64ffa20dc3850836453c498c5211e850dde1bb809a88370e140828041014a106c28f85210a3a00bc7c58f850d5f0ddc04d958f288e1abc038437780825a240528347252a511403881c306e20ddc1bc820b1a0e084220dc0412d1202947c191930a4e149420d809b2b1e48dc91881c3005e5114a2386afaf2e5e440f886ae88370294020802705c6149cb448337068e4ffc94a886d10be00bc038827906e20de47ba9429246d0e1608297c904ee106c1c28f030a423f721c2c41b070a188402080a512621b0429088a51e9124c620d838500820414b4497c9014a44b48af8f45005e37e408888b120ba210c0b29403125a06e420c8525013601ec8ae834709aa068c94a820a88370e14310810500820294017841b18121b0428f85210a3a3c444988df900e222dcac7890f27c1302620d97c9020a00bc0888385008202947868fed2cf2408c7de85270a4a08646fc9027204222c443593ff05820cdc20a8419013601eca2384d5063e598220dc02f070a188402081052f920294604841b0d82147c28e893100e20accac7837913d124c602096891262029403792952f2e0d1c04d97910372511c0f8941b1f521abc7ce441b870a00bc60497c9020a04443108041014a3d5478f8f931bf222c445b884310d6243c20d80710566563c1b88379066e265435696cb2f561afc7cb95db1f35106e7c980412d1224c4052806f252a5e5c1a386b501365e4420d81b9288e07c47cd94070dca) (q (ReplayFast.packedGroup 6 0x3ee42f382c31f550e4e290838580ce0a840768105052e51f402080a5054a49948879269286e43b497995e72c1e135c93685e724be1724161c74f0aa23402150c51f01da041405292130223149c7cc40ed820a03b405283850586484c1508105052e04449f48041123603b438587070dfa0fa4a1b831b0c3251842a5945909aa1e6ca80843b2a5d0e1628f82c381da010405282a5072d044607683dd07de041414b947d014a484c09a88e1022233bc7064111820a51f414b80ed07ba0fbc09a88e1014a484c0888e1f054314846c0411181da0f741f7810528fa4a6c09a80a52426010415281110a02147c1f483ef0e8e1d246e28e1b1bc235bc31086b705d6088419b809b1c2e072c1c28feb0bc508863568909121621ac44a944b057903b60768067820a51f4020891b014a5c64b448297005a4a6c1528067107a0d1c11085ef0c5a4d2ca8c40ed820a0a5c016947d008202941df86af054a484c0768f371e5e18846478f39286e0c6c30c90ed04b6579cb07827309ae3cf42f38f350b8a1982076c0a5020a484c02082a50d5e0efc14b802d28fa323c1508f891f161764a1b90ed2c1e1014076813507ce14da150cc8f014a04149098041086e1abc1df829728fa0a8409386510e1218e404d81b903962a1c258831b07250a8664780a5020a484c02082a50d5e0efc14b802d0586139415082c30d5e0cdc3a644e5820a0104052831b09ca026c0dc8a8689cb1b0431084e48587323c05281052426010421b82a50d5e0efc14b947d1f5e1764a1b831b21da1acc161960e8c73010432880a5020a484c15286391f4d139605284e4991f147c357c3bf020a029435792131e611abe1df8105014a484c7c180a500820a941df810524263e5494d947d022e140414b8f9302121aba1dfc521077d19863a78d1a877f041414b947d008202941df82a5246a43ec2939237286e0c6c30c82592bce583c20280ed09ae04d491d85e724660f9c3d585c90e9e1eec69243bf8cc2149c2928c8f077e4422647c10524ba51ec92843bf8cc2149c6478621020a010405282a50a4a51f414b802d24ba494418d861927e60efca558258991f010405282a524b52386a1b831b0c3203b412c43bfa4ba186426b825b077e49842f3875d04e61d3c2ed8d1a8e13041414b80a528fd1986082947d022e4a6c28082970082029429382a50212198435792b5221a50dc18d861904b25d84b0746af9bf222d446788b7121e154431080410b865f642c28587037214d43a5809b2a860cdc2f786ad0d6a5eca330c1052536010405282a50a4e140414b947d221641ac93185510b8650dc18d8619295a096484e8a812c1d1946082947d025a049c0208437005a0294a5742a1afc2026a088c105005a0104052834504465b32082c10502220a84711864f8a423612088c1050e861d1c3a48041014a0a9415083970222359c6be8d790aa218843608d0d1a16147c3a78d810dca3622326c5650cc516c620a972c872f1d1c3a48e071c36385c3108cda854300bc0528041054a041438587090dfa0fb41f794d32aee4b7430e822b18aa006c072854b2b0e031a088c521020a385c0828e07014a01041528e1b0c421d1c3a48cda820b010421b810502220a8491c8f8d29a60dde28f924e854314840888105247104460828041014a0a9401781110cc20ddc1cb864f014a041402082a5005e04443308377072e147c28e85b10a0a0a8432686511e764b3488c46518376029402082a5005e0e5c2e38145229a237c4708843112a5174003949702b64b747d194071efd0a86052802f054256f415a8fa31f6a15145409494872f3e64932910f24be020c96e85090b8601ec0c6814521410dde05280410222198415281050a42149c2929265221e497c93492570a1215442e194ad214202fc5408191297104460178105008202940888377072e3e6428f851d1f6a1abc7d1439780825a2401780a51a0d0dde088810506ee3c5c81494d30a3e40fa1bbc111020a0e5c1bb925f0c9f147c7d594d325010e5e8b28f4f0a3e534c8bd4377814a010415283970ca2147c2d8864d06ee323ca6992c90c9e449a647cf3b10b759140dd93dc8ca3029402082a51f32499488790a1191e4b24327c2d70b86193a1cbc02f014a0a841cb851f0a3a1944a69958724f519460528041054a16c415a80271e763ed47d185c715025ea42a8885b10da238432893fe872f3e64a69958724d2148c92b42a1991e147c15094d32aee46d2150c041014a3d747da83452d9a0e5c04d822705424f42647cf992aee4692327c551004e216c47096ac8c9b3c94a6990b08b633ec4a69928286ef16fc2a883772aee3cec13b8f2486ef41cc86b82778c9a5912088c0a500820a94082864f04ee323c0828e030046029402082a5005e044408285210a4e149492f91a5214249a492b82e30aa205942d883768c9f04143278e038a424592327c1050c9e148492f464f820a193c647c5212051193e082864f0a42443a540c31f0bda51942f3464f804a00bc0528041054a1484293852524ca49a492b85c30a121544a5690a10c9e0b5c17182f9234a59bc03d464f8b86047c02080a50c9e469442d886d11c24ffc540914c90b7217c44a88b310b5193e02080a5068a0c24327809a90b7047c2e185090aa213ec2c386490c763dd2082c041020a10de017934886e3) (ReplayFast.packedGroup 6 0x35bc01d861309ee14f438f815b02e2057403d8f1f062e0f1c216945902ad1c7e01d84f70a7a019c0998e411e1a3cc408e8f930aaa170c2a88a090b2a2a22246c3930bfe3e4405a9425091917fe1c980b50e9a17fc0339331122517fe3a68393016a019c2ff891526621c7a48ad4c726625e2a2ffd3310bfd1d3605a839300ce1d34a1289138a4e3b8a3a6c50b0e9922a628080fa8e9b02d41c9874d284a1c7a3a6c74d003a00fc05a8299023a05bc2a98821105a016403f82d70c2654d412c88a18a6a5ae23a6c393016a50942ff4393816a019c29083930e9a228499886609143228428f93311e292286283803f298e154c99188c10a3a147c31c8f9f1f5e3ecc3c7831b0c321b94350474d8a4202d4033874d284a19823a6c3930a4202d4a12874d0a0e00fc2a9881f115e22823a6c51f1e290e4e29080b500ce0e4c99885ca872750942e540b580ce02d41c98fdd217a3a547a2801f02de531c8b089190a4e20842929163105a4574480807f0d6e5a4a328c52522b90e4e03383930a4238da1c9c5211e063c9c00f89ff1e9102d632883930169172e28f8f38872700840338133072622a42908f0102420a8479b851f1e721b8c30689011e520b8479686b72aba3ccc79e85e90b961d32454c067026600842908f0102420a8479b851f1e721b8c30688a9063e557452286c51e7922a60108f0102420a8479b8f390dc63cb445183b7115206dc799817f140122a6090802105423cdc79c86e3076e29843628f3d0d5f1834a17439380420e4c2908919103e4c8c45788c10a0e147c31c851d077e00fc45086af28ba3e9a357c6af0d6e1b8c306955d1f49228628f88a68d5f0b5c45486e30c1a240435086af0f1e5eb2357c9c505c23d7a1c9c3bf00ce04cc2838021007e148448c8821103e4c8c43588af11824d9428f86af023a0e4c4508faf0a360c7c51d48a18a3e18e428e88a11f4a3e84373860d2ab9228628f86b7114d1abe28f8f151e2624042ec8f05114214a21c9c5070a42147c1df8067026604741c98faf0a363dec1db86ae8727148401085071232208443593231182207c457851f115224042ec93650a0e14a435293ff072522a601f88a7a8ba3ea2450c6a527fd204601f96208bff149c88640b5816a3cc4bf480b50ca200847e681210542442c033813306a2228488686b70dc6183403d88a3076e297453085ff2222204488448a18a4e3cc2408c5510f5617042f38aa111e22a22391c55114ed12362918f96866706ecbd39644816b194401080670266048c15083330e463c347ca8f9102e6173c05a8749063e1b8c30686a12aba17a4505823994822a5c246823914b51d267cb866d8a463e4205acf0d1f2205cc01082a11f2a01ec0db80b5076e1b8c33647238042048c15097890df22464410852520d620b4480976700fd1c7e29390268df3149c36fc52524a919b64518a008667194401081230542019c0998351066619b47868f950c1a1b8c35b881100f60edc5308a5d0bfe3e6c2ed85e714b517fe344858b0f7e1e3c36f8a65122a244c39188a911d617fc37c87788cdb008433686b713fe496a336c02100f60be424fd48b19b10cce0108749045f27fc7c940b58a1600841508f951e1a35b46b48f9700f605c417d83b7016a1ad43738f9b2ea2176c2628773114e228445c893f107653dc3f1855f01c102d61db82fb004200fc4518a5714c228dc35c8333068a29243528a5f0cca559c337866d14ba22c445c8a1d14c608bc38f868b113e206413e8285124211ac05a849f1039228e1e8873710211d26010852713fe4972328c6510e92228a485c5211c69238628e8e849147019c290883d8a3a390a3a6c6c515351d26328874d00ce38cc71a87490266140c08f883d063e1e6c35b8e470a36188453d85ef0d3d20f60338e331c6a047c2ec850302661d2471e8171076e1abc28d860d0dc620445008a5b0b2e1a62408d5e507a20f2420186850e020f6431a474d8a4219423a4c0670e131484330c51f1c9119460338e410ca21984383c5251db9198603386611dc51ace0dd95148cc319840338e5d1d0604cc08f86b3063e1adc770851b0c4229ec2f797608d6f0c7c30696828d67019c72e811f00f60be41db86af0a3624047528edf023e170c2a881451cde1acc41b97cf000e13f445888b510d6238cadf914d082a06e4a4246b3a56e22bc44997b927fd1abe52b83d10c2a1ce4277466180ce3a0c72e816f0a023974741813315063b8408f860d0dc613bcb42854300f60f441db8a010b321a62328c0670c9f149c72046398bba1b1429445fd8aa255343d588b511c616b22fcc0b70832204443695be8a6f0b84bb7414382b654140ca807b1cde0b841db80b7083256fc436886f1076211c45181432f9d003600697ce89cb2624ad48946877f00841c24397817e5b5a1c9d54d1eb10e1614392b88587188435b850d050e17eca3495668543143401f82872b2624aa145c9fd2b522b22130c3b70432009c41f883710c621c4406824304765b2c16080b9016a17e42fe827d050a0cf4130410587fa0a2a076c1972839029639983d080cf019c07681051c460294909864e80cf03b408280a500ce0a8490982a58a423e32150c06701da48e2033c06701da041414b947d008202941508385054a484c1c98f3b1f623ed42ec943721da4bccaf3960f09ae))))) (q (q (q (ReplayFast.packedGroup 6 0x147c28e848d04c200843a64261908e123490d976f214d090e03d92c905ae56f4966826100420cec8d18243213d0cee01085232132090c8ce40bb8176148405d800d00ce0cec3f196350c32203439f83bf0df52036033833d0fc700e41a8860d0dc6240448b84f3284a1f8cbb6821c8fc71cfc3f1851d1ead1f8e010850704320b843f185d9123214a4410881f10d622bc15e86a526c91f8e8fe88c08e7f14747a3433b8176003419d83c7082d189e28f8fae867702ec19d84168bf3008448c452b8a3a3e8220bc51d0a3e3e8219dc0bb001a245c309833b13fe147c7d4433b8042147c7a643039232208440f9323045f21ac45788c127fe4d9435285288177003403380bb045e0c0cb1a861906760cf420b449f8c42204435f83fb8f56566a19dc067060658d430c8f951e8a008419d43038c1a240448b849f1ea908be11783fb0605127e292919c87f71be4a03800c860708bc00683030df20f1e033833d8a364cfa181c22f01760cf4181807b003a149cbbc849e867b149c8d1422f81763d549f48f45004208ba08dc51b09e102ee006806702360f1c05d833d07f6040420bc651077e41aa1fdc285067b007415a807b2d26127a05dc11b00ce00341e38f45004202ec1428f950677048c15042858c1a1b8cbb6410183521e6c2a285a08177019c006811b078e3d1410c80211ada35a401c82b5007e032403d97ab07f6245c279963509ee3e4428086e30a6a05e409185cf0d321dbc2c888db11a6235c43888af101a4c8c9ff95bf29ee015419d833d08320404295828501750fee01085f70c1a3e5440892a12e490f1e18d8619294258d208dc00d02360f1c29394070dbd0f1e006811b1f2e501c33643a3828619b208dc07b02360074173849e8237046c7cb8f4500f60ba43368021001a01ec15a8545292a3c7c121c4190e9a56fa08dc07b001a0d4411682430e92142c08d424380ce050e99f89170c26146a08dc03f003a0b9c66c8833105620bc43888af26460e8c408956700a21cfc313811b07f60cf420b82be816b1f8c46e88c2801b019c05a80a10286090c006890d1d1100361218143016a0284006890d1fa5003605a800d078e050c12185f901424b24010803f014255dc16b8321063a435487a814720a24b740ca871f8a3a445a2fcc0a1121a43120a1c3c7001a02d4050957700ce050c121871f1142246c050957700ce4b7401a92c902b60c8418e85f91cea5354451c51d1dd92286050806712251c7e45083bf0e3e243481d471f877e0084283803f0aa61c7c410881f2a0a0164457936525ba4b240ca83212e425c5c91448a19142531c486917882870f1c00680b5014255dc0a182431146245248dc90d1cc5245603380a10a3a24347764913921a3a72451c71f0a3a243481848a1921a3f9238fc507007e154c410881f264622bc46093650a3a1234423871f0d4a5b0a423c90d23591c7e4358219057a0b5c964448d921a45b2121c51f0019050e1e3800d016a0284abb80670286141c28f8242828702d41e3800d014255dc033851f0286090e96e82430a9e398a121c48d2a0a056c0ca82430a9e17e676597c51d59050e2fc8143006a53520a1c71f004254142a781430e9b47f4436471f8a9e3f922fcc03f0aa64c8c460863925ba00fc2a9882110860164a8281950bf2153c08e801f2a0a0d440998951043a0edcb8b894b21661b9c45145f9832a056c2a7913320c6452c20c892c891b153c74e42438a9e39d20a1d00f1f863f9429b8ff2801b02d40508067078e090c00681431cba40947ee82c3121a409a0a1c0b50142019c0a1848d0286090c00683c7016a028400f811d25920c8413082a12d3d0986b8791628287090c1e380b5014255dc0338143016a0284a82807b048600341e39577007e007c08e92dd2592065416b8261054246840a3909c84c305c4896916120ba204420c95b11161090e1e380b5014255dc0338fcd1d0642f4867803f003e00d496482d706420c74886807b028e4124a6a88f2828f08642fc400d816a00340a380a125920c8481385232041051e05a80a1001a0f1c7ee92c9063a01ec16b92dd02b655dc7f681951f7a1064adf886f108e051c811400d878e02d40508067001a0984121848d9dba4b24190848c848714041e380b5014255dc00f811d25ba4b24a7f887702b60b5c190831d0a6a17dc03d824322c6468c1db82192f41090eb8783b701c220fc43182430432148c8ce4261814255dc033850b02873a54752814325b900361e380b5014255dc033800d25ba4b240ad82d706420c7413085ff9dba12362918ee284c301ec00f811d04c2458c8d1925524ba0edc2de848d0bee1544bdd448d803e315429a80e12a9a22bc41b4261823a007c03d970f076e148c707919d24a20984070853529fe315433881330bc6228c2e18a5a84c300fc41b8261115e1cfcab3400d878e02d4050957700ce541496e92c90a9e0b5c0068e9502863a92006c19500f600fc00f811d091a047400f803f02e217fc38f80b72e2e003441b8219252259f238fc3b7003e00fc836909b1b6636bc10c826101c214d462a85f704864a84aa645ffa0ba457cb228845112a5532246d1632346427c10c80b700190f1e05a83938142484a05ac067072617fc7988e411e1a02d4a638f94862f50dc45090ec816b0e4c2ff80b5091a0a647868d6b1e62) (ReplayFast.packedGroup 6 0xf7c1ea84e107c60eac1d482311b9238a46a884c1114629dc6da8d9d0262058408e894f14aa299c5018081088e28e2118c1d70a3a07841a883e107aa0ea454382a912fa08c46e38d3f1b72228c53b82811b4636341db816715662d4c0408978846307840eb8a8712fa0f541f08351055214741ef84e1098208c457882811a9e0f541f183a914ee04c469d83b7023e29524bec2d705da0b6c59f8dca84630eac1d4897d16f6111c5c641d78a3a147c531803d03c20d441f083d507c60ea46de8e011bfa2a1c4518a771b9e36ac6ca802702ba02dc0208d47055204c452f8281143a27ec02789451042020440782311431073e5f481d7039e2bea5f4ca6f03a6280a4d7c3ab075226864d089af0896270259fca63075a0eac964808f05992bc60f084c1150e00d41a8870507c20f5438c83e307560ea41d782a91a8225f41448dd50c1a315409c85d902464e0c5378a39129e29cc2c98081265125f61d583a916ae4bdc040897c94f70eb41d58a7a95c7115c2228c50950f00d4193896494f70c541694a778a8a2372531c035269129861d583af02b1297e6a3811d1b29297610c8a49804e5ef24fec31d036126c601c85452e4d25c63c8849292cb0eb41d495f692c70edc1708be892a30eb41d5830905a520361d683a929810a5e14b97b083c320340f0893f014200d4a6889438a3e372249fc5211ab10c5e28e8d7283c320340f0831692570eac1d48d3d1a8635046a388d7876e10644cf43179c5a020c70541e1901a0f7c1f181e10396147449580a111ae4b3418b81bb1b6e020c6d648d79c56020c704431791ae019c1ea83e30262250c08e83169257019c495891b0376171c29095711ac924ae2908d569237148469c48d780ce354c0418d48862f36840418d9683c320340f0851d11ad078603383ab075e529cb35815902b606540cb81b903c2148403385111a7107862e389150a4234e46b1801f023a0784428885300b24c8cb3a8057076e09e428f8d5b062e35fa48ac5211aa9235e40680670a4235cc05088d72b7a366a46bcd4f0b8e0f541f180c9023a04c42f18956901b20343f18d44901b20346c98df11b76144446b811d003e0eb41d78035003600f402888211086591428e8da92d7637ba451c1952cd520366f485031bd220346a288a30e320f8c2ac8de91be236ec1ef83ab294e36a40e581bb0aa22cfc02e8970901b37c440685b51b760eac28e8def294e36a40dd957091bb069ca054065832e59aa02ec05d00ca4d22406c80d11ad211e3929610901b20346dd87130e0a0f7c1ea83ab11ba13846f38915259a00c46f785d3108e1e8c96b8087031a0c546d493c71bb5245646e8de707be0f54270880d1b760eac1d489151bde174c4d889a7087e26ea48ac80d07be0f5446e84e11bce36ec1d683e307560ea41d78915133e26c44d7953303ba00cc4a6801b008204c248ac80d07be0f5446e84e11bce36ec6c98171122a06546d483e3075210646ed891b134e26840ee894b0fc604c248dc4472a6610fc186898a922b0eac1d4896512c610fc4b348dd901a36ec1ea83e311ba06ac966966b1b2620a46d48d4502620574a4048dd901a2374489c1a525ad23766dd8def0ba62374450c3ad075e00d445048dd9b2620346dd83d507c63514098811d12ad03c61ea83e307520ebc0d28031027203c246dc3290115203640688a38a3a37ba406c8d7101a228c0d5879b065259b246bc5211ac120366dd85d91019234e0408a369147147c6f9480d9bce0f7c1ea84e107560ea440688d318b23224224844715f6228c5ff48d387560ea44698c4f08aa114c57888a317ed234e1d4843f088611045f68ae31147020419a96970161211e1d583a9108e228c649843f18f5228e1d583a9088a115c627484787560ea462c8c89089632ea406cde707be0f542708dbb0e261c141d583a9101a37d42628c5919121124223844b15f62ffc65d80810f3e166434b9543016120361d583a9108e31646448449088e112c57d8bff101a32ea423c3ad07560ea41d78847189e115422b845315e2324c5fb878f010206dc058802b1143010400d4847875210fc222844308822fb45718c7b101b02043c780b1036e010401593488fc7010421b471f81e6101407c466d8a3e19b2384c51127591c1e14380568cdb003424645ff8f2601ea246c5271f050f1e293866c8677535c06c4305a4b216f493040ed868a0c1407642438a3e3a22006c243001a00c405094d1259a020c19d871f22190cee12180a1001a4b3404182618a3e23ca121c0670106090c71a85211d05090e12182610a42020c006833b00f6149c88681012fd10cee041910b102222c442e801d001a019c293910d2c6a17dc30c90bd050e0be47ba823f219e08546af42618486020c00680670676098479c433b9e6e204445b88171e621b0499896351e4e17dc143971a84c3020c28f8f308487090c290808304860034293910d0c1a245cbf4424381063cc400685cb0c1a245ca144083801a019c041824301424b3401894d10bfe147c45142438106003412182610a42019c1e3883c84c3148413080671079098603389170c1a1c22121c083001a019c7208243078e1c1a121c0670106390438380670106003448b860d0c9e3b8a05dc2b30bde09cc12d40838176003401880a129a2020c966957724264b24ade82d70486)) (q (ReplayFast.packedGroup 6 0x24248dc2190832009c05b94a32cb90e7e18d82990c1e096218bc09f25b509ee0cf957482a30edc5c24119831659aa078c3ab07520c741cf409187c20f544b280f106360ac2031c28306d50176031811900ba1484048414985ae228413d40f1875a0ea430c825c81230eb41d7801b007a1f8c02d8091062e05449998a8701e229ec96e92db1b4a35046e5815b1b1e106405b8149108a2456991964082a30c5c04883ad075e006c3f183d507c634e46b28d5b286e57540a88d55026e04844aa85511aed0c5e1d683af003600f43f1805b013e34e448a8d6482a3016c1d483af062d02461d683af003602441ea87e307c208b415483ad075e006c01e805b075224ac69c8d651ac2141c010828100a625e4410891b07c20f7c1ea83e3076e358c0a888a31aae25dc6ae492b87aa0f8411682a900b60eac1d4933314f6489c96d898912560a044be897912f625c46fb497d8a0e25f2495c92b1a7526266f38ddb1b260ed46d4497d80420eac1d4897912f6014c41089711b2a37746d58977816e4b0a4b8c3b71b2210646c5405d8fc6016c1f083df07aa0f8c1d48d511be601746eb82a9050214846bf809f25ba25e496d819f1b3e0edc700405d9be604643f18d5100b60f841ea83ab00ba14846bf809f25be4cccac1830d1b6a380496d8de512e210641588e2f051225ea4b8c7050e32184c2a58c5480bb0f841ea83ad07520172031c11900b6029c4b889771bae484c0314977823225c402d80a707c20f7c1ea83e30a4235fca9493332aee38046da92db1bca0ed46cf497180b650ec1d683af003600f42908d6500ce34e448ac50700b60ea41d7891527b2246e6aa8317aa5a0c5a48ac81f115e51746bb439f89aa1242026c0090099078628992b2823300bc01a8119123505461d583af038206240a84119823200d401c8914823300ec017803500b60f841ea83ad07560ea40f085211ab604646af88a111460aa46b08d631b061b2414083b712f22e145bc8695171211142288b7b03fa2aca08cc0350a4200ec01781191b050dc61db8b528233356c1ef83d507c60f846ae8219073e016c08c8371014e3584364828112874abc19c841da6c20daa1b8c3df07aa0f8c1f08d5d1ab60dc46ab83b51ac60c7c154834f1ac20a0419c8976876b0eac1d488d686e30eac1d783708233356c1da80a702310ed61ef83d507c60f846ae8d5b05520d3c6b0828106722d4208cc71307be1ef46bb83ab075204644c4899b1ac20edc3d58d631b0e13544b8439f80b60f841ef83d507c60eac1d482d711423574bd282d91ac2135424881a3062d09ee13d8dcd05c6376a13dc2ef05ba372a0f0c03500c5075e01d825e82330d441f083d5045a0a04154897480bb097c12b86130561016e02e805b0a3e018e2908d7e80c31ef4400405d8a42016c0f089af00b60c5c0f0835100b60f7c1ea806109d2075c6c38a1307c6017445183e11aba25f44a183ab07521e6c24a81a91aaa299c26485dd2caa30e462088810b2a215461f80d303cd018650983df07aa0f8c02e88a300b60f846ae8d3712fa10f44a181d70d1207841a8839f07560ea43df879114be262c2c580651aae29dc56c8c3b133a30f46258be303521c94058841d0f020c946aa8041126a356c1da934900c601845b88a5104f6046441a4a7780b601741ef83d507c6228c1f08d5d03c2299e19c8d8294bf016c18b83df07aa0f8c02e88a300b60f846ae81e11b060ce44be81d700ca1b846bd870d1b06355c1ef83e31aee072c0dd8b390c423592509c3df07aa0f8c02e88a300b60f846ae897d03ae1a240f0835107560ea40ad898b0b161e6cb3584951aae13a40ae8d770396171c0dd8a1314be1ffc6c18339166d297e3df8b3b16922d3ca8687fd07ee2d32509c1e100b626be3648d829317016c18b497d87c2017445181e106a20f7c1a74437a6b214a2047c60d0d31017602d898b03c2075c26083ad12fa0eac16a835107be0f54270805b00ba26bc058808f086d01760f081d7098225f4450835107be0f5427086970d2a148402d81e106a2360c36489bd0162017499c497d83c2016c1a8897d06565a5c0f081d71426130402d835112fa0f7c1ea84e1016226bc34a89bd03c21b7402d85211b0e1e3c18b4a1380b6262a4bec05b12fa262e2908d6292fb078402d81d712860d441ef83d509c20eb41d483af0982262c0588041003600acbc2809514c1250e02d81e105ae22844a1897d05ba0bcc6ee497d87c20f7c1ea83e31aba0b6c6b1494385ae228402d81e107c20f7c1ea83e30a42357416c8d5b127f00ec192896491470c4c450c3ad07560b4a0ebc05b127d03c696a92271b9d023622a8b7880b707841a883e107aa0eb41d48a63006a075c04695b70646097c12b861300b60ac2046ca6300820232066c15d245902360eb88a10652250c0f0835103ae228419488a307aa0f84154952b03c20f8c1ea81d701e204c41948a5f14c60a046758021007a0eac1d483af023a251450f804f143a0204046882113f60544509813f019a4b0c6d348a38a3e375a450c97d03c20d440eb803507c20f54a3895371146069445082a90a3a0f8c1ea81311b8e366c6a7811d29c1297e1888b3e92fb075c01a81e105ae54dc45182f105b214747148a7b1bc5228e0eb80352a6e14746e942318a0e154a0ebc8a103ae147428f81e106a2) (q (ReplayFast.packedGroup 6 0x4e8a122c021009d08f61228005047935a66c3913b1ad23a5a6c3cd8723c20a047754d8785060a1c75a4be9adfa2124438976e91bf06ec28496d517d2237c003970a8a93152462a4d838dfe4bb26c0c5f1045535f60109724994732d4651855d195111760d2845c99e30f941eb82a897e70c44a384b038d8656ca4f3c0e91605032698b8f71019240148ee851f0a3a47e48f385d38a8a069c59b4465803a27fa064d1dd17e611948f380c9034251bc064c0c9262e3dc2064cd8121d203248ee8d7d23ea47ec37886c11b06479c2e985e9023e143c29c8a9b19ae33c4099806f258213b45e08d1d0caa279a6c1cd8125ba06ac4e2803529aa42148ee8d7d23ea43a42ec850f23de05148e84d7da3ba360c75f94dd1af936068ee8d811d7e360e8e88c3923dd360604e8bf29aff3b0c2944d7d8a3e47e25f9c5211ee11e0608f94888efb00640ac44658a3a477222ec3292c4d116622c845d08ca117c62e445d88b230142318be688b3116422e845517e519ae33582b28deb1df437a87809af70ea420183f09aef12eca194c618f9e349a626c461089e313260fc11d2e0d305e21882d4966b15446304b338fd61eea443c721110e5312598c7cb0f9e2f5a229c453182e2ccc2d58c2688a7114c59885a51669114e2d385a9183d1106220845b08a6314a620cc4b25c6310466243a5807e141c1d24d7380420a049584d6d850235a61448aca9a7306ec69c4c4b8f4e312a048c03b0121211e225884689970fe426541e9813a07a2041c1cd0105359e36897489acb1b54b944d638daa5b1a6aec6d52d91210600f88409ab307349a24d57862653e22dcc5d30b71355616c95c281e3067c078480d807620324b2c03b12c925ee252897a9aa71b94aae4d5181465a1a6a7c31b2ce50ff61fe956c9a93016c6e04d4780ba38726a2c1712b41350e00f95949a83007ca584d3f8006526a1fdc8110c420fea2c4c58900f534f6285954c854300841504c298aa230a227ac02f0c260a7c27a82592c1e4d422c4c5211efa00d428e921b0b124d6c87a4c09814253522c4c51d2436481428185d90b123b2c4868c092ae2403c0dc8d3c8b1314847be80351a7e13c428c92290bb24814281806723821624abe4d3f8a3a486c2908f7d0a8a403c48680cd2986422a2c4d2050a3a486c2ec88bd1126230499185211efa162429a8d410a423df401a84f109ee48142818ecb0a3600fc9d686131a7d16262c48d431d95162646088b3264622f445785d90a3a486c9028503007e048c9d6936527b2162402b8021201e19248a589170c2648a26a1c8bd1126176428e921b0a423df49028d41a986422cb6a890c9a7f00848a54d3d80f6141c01f962d211634f487a81bb17d134f603d8521127a3df269cd6450b8e057408e9490921b01ec4868d388537088c167802d008225dc30c94370e62006c14d93530a5e21342a5490da402243403391bf244a0504911809d0052021c18a918f06720b5c96a914900f61b24acb862129ba488269dc2190506250a69ac51926bd346e19692c8931700841408052921b01ec68d8d3b24423b1c900803f1a6a24346248f79014246fc04f90f10282488c03d860d122e40342ec96412646230429486b50dba262a69dc90d18923de405091bf013e43c4763807b1a6f0a2469b4d359d8e01ec283920092fb4abc0028918921b01ec69c897d237e243469a807a92fb01ec4be8d398a423de2699d3570d3d25f603d8ec712fa0a048a492d51a6925f669990f125ba056c964807b1d8e1764091851100ae209499188551182079c294835d0daa488c96a831512f934de36d85130246553cb61497da40245244be918e9a6b147c9114d3380f64b7c68dc51d242d343638a861c92871b0c4a14d0789922712677c7150e02152a675d2bd2c7e186a666cccd150a160467c430b8616508266dc56d14f9333e2a886cf19fd331e0cd8334981b1d3c6064be597ca333a649cc4125c6323e6208c8e9897324c9718c411895324e3e387cf0f86331a647c7d91a6931063ee87cb1881312e3e387c1198531063ea8d32987f0f8c38c8558987b170c8e14acb9596458261dc545273530e62858c09807e55345fad41527b12bc60c8859c95972b2c5784adb813a4b32565d17115b641845658fe3019a2fd2565cacb267e4b345fbc09d0a352fd6861893d15952fa6a2e9419229903360dd80cd26fa59125b8c6f12bad2cfe01780bf03221514a5c847588ea4a7256dcb3f15b52d3e0ca832128e12b6e74d851122e2455428d954d007e22e403c964115b52cfea618aca96771e3ca2a4b39830e51aa59bcc5528e21a5c2d04afb814e0032578c51d22d52bbe194953695b74cfc7f14acb8a423d2a53bc5e909ce26ea4c3cac50102261a533c01d00fd222e0c995b488eb06a405f8475294d213611196d08a5b14b42ad4183877a060c426888a899707542654a5f95962fd452f8adb08822b7252fc453088e2bba3f0ca5f0fc232e43e78d248fc31f343f08cc894bf1f743ed87c71979284e01b83c504bd26be3e089c093370fac1ec81368217042c0a580e52811262ea1789c49313271436b977692fb00fc01082d900a63024410497b8eca10824bbc6190076096a4b8c02d04b6100c14693d72dc906660cc946a8eb31cac3ac484b909621ccbb9492b80760a64406439f8a3e0172048c3a9073e) (ReplayFast.packedGroup 6 0xa1c08e8a2b146628bc35487cb14360df45104091811a00f416b83ad0756351c14b80911ba20b946ef82cd06fe4b22048c2d701210a5e01e808d1a8e147c6e882fd1ad50246a15805a811b02346a3851f1a8e00f416b83ad075600ecbad838f06f235ac16682eb1bbd023601e82d7052e024201ec38b011a00f402e80671a9612a435a8d470dc61b9470c8e2507f638521c5c03d00ba381201ec51f011a12a401e800d1c0900f6046838b1ba212a401e807b01e2197201ec58d0cba019c6a580212aee298c99992db1bbe00f46d881471b310e2e046892b011a15bc1c580670952147c6a58e191c0a0b0c6e88527242635aa2c6c0a1014e19b22b7c51f011a14ec32e44c792a236f2254c39f1c41129600e972a87ef0c44964408d811a0fdc1f083d50cfe0aacb4b82b087ef02341f083d50fc60ac41548673277502361cf81d3011a1f8c6a58289050238644068dd0811b02340e9c39f1bd502361cf8b6b0c7a351c0e984a5095202341fb807a811b0eac1d484c708860232263c3ab07522acc21f8ab48953351c3898705095201ec5b687a303421972254c19f0cb912960e98d49098201ec26384bf0c7a1bb431b8b6b0f7e0eac1d484a5092a1e4c3f987ed1c22173c5c08bc3157a05cc44344a59a8e12940d5865c894b26b46a343f7aa4a26b20e9c63d0dda18dc6a38b6b0e0a0f5438c83e307560ea450f807b0eca1dbc0e9867b0ff61fe45cb8495173a15bc2be8b99161228820e9c6370eca01ec3df83ab0752074c5bd8b8d1746531449188eb0a46211a0e9c7bf07560ea426c87e90ffe35241fb8b5316f22e045c38b8b09061d8c38e8ab30b1a074c3bd8b2b12f224bc04984a916d10fde1d5872507ee2d8c5c88bc317ba120c3b18ac30b1a074c3bd8b2d130a24bc04984a916e50fde39283f7298a221c4908923127223ac2528b55172a2e3c2418761156a16343bd44a5908e05cc2de848316ce12945ae45bd957a2b1c252c5bd094a57f23b2c07b0f7e0eac1d48b2f0fca13643f487f51a922f7c5c98b8916ca2f6c3b284a509060fdca628ac5110e24840ae893a8fcb2cbc03d87bf07560ea45ab8b7b171a2e945d18793091e1f941fb94c51c222adc5d38887124205a43b284a51275287e5b58a1f14f62cbe3fd87ed174929ee5b5863d0dda287c21e86370e261c141d583a914f64bdc5d287f30f46166495f4a7b887a1efc1ef83d507560ea43f487f50ffe13845ef8b9317122f6c5e28449298a2b1449081eb127257ac5974a1f887a0f7c1ea8a7b0ff61ffc27083ab0752287c5bc8b81170e1144559857f03f2287250fc44b08c62e3c5c88ab503f215fc50f4a7b87560ea45bd844b171918f67108b6b0d6a0eac370870d1c322d446ef8a7b11465d2c450957900f60cdc34a86931ba22db41b48b6f16ea18f43fd8b9f1c092dd63f1887d105a35ac0128d4b00fe118c6c34b6f974a2f3c5ea87fb0c762f6a5b6c3ab07524cac1d583a9088a115c5bc4b518dc21c3438283e107be0f5415a8339069e2d445b7869316da18ec3ad8b7296d71c4c1f083df07aa1ee4377868900ba38846f58e2516ee0d3c6ef833916ea2d446e8832509c62dac03d4b778d1201747128deb07be0f541d583a911462284271807b0d2a130c5bd8b8d08962e925bac6b507c20f7c15a83391aaa0d3c5a88b77256e1a5443d8b750f8a0da25b5c4c316d50e3e9098319071e5d6a6e0c39f1ad536f62938d469b7701746f54b09a65e4c7a4dac19f25b926b62918e108cbf26b421f89b48cbb149c6b546598cb22b0c584865d163d196632f8ab90cb22b0232fc65f0cb62c1a147c3e5051e13a26dcc3e5055536de378860f0ddd36d63e18b269b6712bc1bd84e89b5f1c2c2a54dada3b25c148b14dab896212bc55f4da98a3e478a6d3d7871f9936962e685b71f59108e25184229b2b01ac10180b0957f010404d473b8cb61cea32bcabf0cad34a617b82df1ea13126624858902f205b48284c498b12445c0b090a697a7089438d4bcd8a3e445a5e4c07b02fe05b47de4b298c8e1f4c3e08b22964b00347404b1d9e760034797496fa72e01ea325c7430e8a2002323cb21164a1f1c59446438c9625bc32186470cbe2f4255fcb1d0c8e197c55f4b1d95721924582464b92de190c696864b17ad195e5848ac30c962c7209cc2070271194e0ac81ac8c7b2f2431e86570ca62f4a5e4cbc90c8e192c5e64bc99792197c6944049844e0124b66497b80920d1c04d40eb8092026a071c0eb01c509be1378d9480d3103caac80692b5912a63b28897127225ec19c84a886ab007c29c9722828305041aa90d918923abc48693f925be4b7496d91bd02b6061c7fa9075003e02dc090853901b220dc4578d3d237131269fc835521b24f54624435586aa4fe231fd291109e30f21aac07b0bb258cc8de814125ba065483a92cd1b4a46e448683550c7e5b526d2c07b1fea3abc69c890c9b471afc3a78d309b4322cc2c2414182823126b1991bc8283368475791b9121a31247b081410b1230e47fa8f09267e0c5410e4da1989202747b04d9f8a3e16221aac029013a530c04292cd20ea056c1aa8ff49b3b1514b7d4d9b8b86237a6cbc755257a1c9c34c4d9584d6006a6c9c5f1003536460f3885111aa16426c7d41f0a6205626c6c15b2c95362e88f91049b131034bab4d87804221f443f885d2646)))) (q (q (ReplayFast.packedGroup 6 0x4d9a5aac4090702138223ec40108fa13825a8d3150d412cbe28f91ac965b167c09d4b2b881a1d620c1c0cf0e4a118c0c14b0984e6006a1e2c7b90789244e04e8912958f00fca2146f789860b6cb8446038dc21e0c34c46018c021bdc3014a2bac92355250fca2b143d2b161f582aa95870c9435049ad864a5d821e2c917078a182a2a0c7890f2e50dc30c854117a626b253dcd1d1a3e1f5465b417d94f605940be85211cdd298e2ef95f082fb14840b2817d02de12a40ad8ac321462cec5314ac38a420594561909d29ba298a561c6370f7e14840b28067005e2af43a790790db22b0c84d87bf21421bc4b8093f0958718dc3df852102ca056c0b784a900ce426c0178abd0e9e41e436c90910aa2028c562820b283e2b0a562c10915871bc46874427884e12523dec7bd10092af695e963f09ed2ad601785192ad613c4302853d0f32167a559c3132bad1d961878764950f2fd440846eb8f361e4c3754a7b8a42059484d8c392121298e293909e82fb14840b2817d2131298699195b894671e4437086a0945728ac60287c1180528ae3e587c51865287e61b8c070faa30d207bc0f701e511d601c854508e9284e18895368fcb0c3411187e5269927f63398074935b0c94509496d83560c440444965844e0d2c167495199e24f121c7c3150d3e00cca2692fb2af2088c9a6834d08f60e3c12f818d08061ccc1e6470d85b21c3249dc09f04f51c1e28987069257064c18e947084cb147cb4e410584ca0d6c08245eb84d21aa42f540e781ce56a2490c0a72a02070400a809a914306246ab488788ee1a7a426c62115950d5605b8354908f0c24a32480d85e205023f4d3570d3914fe17b853f0a4244323dcc42b061514fe17787b90c32148485e43c5818200dc0d483c50a7e03e23dcc2f305ba0bbc16b87b90fd2149486847e985ae0bbc16e82f30f721fa429290be872f10a41cb47e985ae0bbc17982dd0f721fa43f6d5690ec91fa629290ee8f731ee434f97610f2a42e401d8917044625dc3f2d44104bd1ee6bb090ca8f471a6c34f87910de11d96abc82230c3200eca75472d8a1252fa254c4a9209118f660593bf175912a6254904f0a1e18f482284a9209e1cb4abe88bd115e411c8298df920991cb62df904c8e331884386c3392b2d163619b8315059d131e310822186720882254c58d208641242548f1b0a3e131a2fec911255d16362fe90510c7a411438682810b191c5e3709462883b10746aa470d8bfa4144386858c8e270c54ae4470d804241248238507007e014c40f88af28ba4132055c0ab0b791c1608381348cbb1464b1b44c7a0a20bf4263463d89523c6c2fe881320a117f628f90488b7b4b244fe92dc8b1b5374733456f921e4f9a263c51d209512a62909048880f00e4398860d09e613dc34d869f0a8219a43c4948287f700dc42643e3897653a20f7c1ef2c190f7e2068756876b1c9422b83ba875b1cac80943ab8b2a17921cfc081036d044e3968407079d0436089810c871f11ec843437fa6161a72199c2db29e50bf6a268619286e1664b2141d783561e6c2cf41198062592a022c119008a010c9e5411980e601d4149929481e31704078406583a6019c03240f18a1617f2032c1d303ae0e7c0788e19098e24ac6e880f11a9600746ef82e300ca01fc293852502b6351c708860d2cd6245c1bf8db080cb24ac6e88ddf043203c41718d4b106620c4438885500ca04646d883331c220b0420c807b0d6e36f208cc0a71a923854530966b0372056c9c640659256374407882fd1b62046403242fd9a960bf46a4882f264603c400e89191c090bf64958dd101e200f438983df07520ebc2928e112a5a36640b283b500f61354a9281a31c4a1ee44b6411982320bf21c5c5f704790dfe6cc892b1ba2352c1ea83e307560ea448086b71bbe01ec09b83b708320484529406585fa016c6a58d4907aa0f8c1d583a9294e01940988d9900f604741db894a8667149407842fd8a4a3842166c5511a1d075e0e980f103ae029c02d8d491c2a352c2328e0483af075c14bc39f1a95075e28a81d70c6e00f4702851b00ba1b344e341d7987e03c40eb85211c29075e38b863707c218bc28a870507aa1d6c01e85510a363344669864119a903c61cf80f11ad505263d5833281e300d4389870507560ea40a480ad287603c49ed80912416539c0428d4700f638443d18dd11b32377c0c38777076e36c420c8c52829338140068e20812302b4909408d9896324c665403d811a052401e80911b9900f60a4808d1bd6016c0eb8df3007a0b5c17e82fb1ac205040cf974309b21bba0ebc08d02921a246dd4149807a0b5c0a48689114201741bf81490d1201740488dd082930524048803d05ae351c17882f51ab6373c6e8805b033e51c20a4c091011a052401e4091852e024401e82d7075a0ea4166867303ad0b3614b880d0123023401e82d707c20f541588090852f00f416b802d2eb60a7c14b82cd0d12017470c42cd807a0b5c166808d071625940a4438b8c6e0a5c1c5868900ba35ac5438dd08717023401e82d7059a1a24450805d1bd60dfe16c8dde859b18dc14bc08d0dd902461d683a90076095a046c03d0e261c141f083df07aa0f8c04680910d121b8c372895100ba1c3471087b90eae38946ef8e191ba20b8c1708d6b00f6534c078845d1a960abc6a48d990262) (q (ReplayFast.packedGroup 6 0x537496a90ff1a7642ea48ac8e1048635746dc96ff06721b2448a92d51a6a44843768621133a09d44f44915922a1b2496482d729ba35cc38c89869b73147488c48e1860e23826aec51d21a1227e6aa8a632171119e20c8219117e22f442e889f2be608ec1ac846684870c1c04e8243060e027473e8e8b0d923a046ae8e791b7239ec16c8d550e3221c474388c5006a183427985010a5214742eb8e851b7a3a326dcc307013a39f47458e811aba39e418a803528e21cc428e8e851e122bbc72883d11cfe0edc176940d0c1a17bc7438d8b8c422fba6b0c7910d3d357604e82fd11c12f3604b92fa963b431c96a912694d7439496a90b6860f147c183438f863a54da183c38f163a29ac1c78d5d0096362c6b092d90bee36e48909479104221745e682d7060e35f486a4bcd807e2f326dcc813071d35866c5838f0a9e35825e6cf091b7220e45e64db9806a0084a388f092a6e57140ad8fd30b1212a405b81212f9935861c78d61224d362e1c78813122929761708a5c94d7147c6dd8db91b16012c9988a6a9b770e3c1c98db99b7600d41c780a129a236e26c5cd8b163a0e3a6ddc5211e4d362e1c78d8b072636e26c5d191071d261e28e9114871f261c1c7851f21c9172e29e9560871f261c6ae838f0a3e371c649438f8a42261c2e58d5d071e261c01f804b1b1636e428f8dbb0c6e588c14492d9116e17dc40b8ba49b7700fc6dd8dc7903e22bc69e911c9b7744843098917179936e628f90c49b17261c28f91269b0f007c4969293273d0a767848545034e0a7448b4bcdac823f4a4c3c38f1aba2f344c38d8721c60efc8734d87a9263f2c61c90e0930f2f341c78d5d0a42261c79d83bf1e6e524c6dd4987871e012c4c386c90dba1b6c6dc860d1b0d2d9628d863c930f2f346ae8c93264623042838529071e00d4577881f115e53dc4138883104221ac42e8281045a012c4c383bf1aaa175c6c585f70c1a0ab4879912521a60bb43c7831506de08f422b8b649b1721dc28d8d8b1b7b1b84a174987806a2bbc11690f705da0dbc26191290f1e36e42fb860d047a0ab422b8455130e2d926dcd12910ee36e4370851a979b0e3c6ae8bcd0a423c9c30c89171b773c0461c8f349b7350bc8944bcd871e357417e90c118722f326d8c92d2792298a6ccc6190d412f3617e85d31f8d0e3e1c789158a3a2f3236ac6d50d92449a1c7c38f0a3a1484799438f9aba0e3c48a851d22320efc88a49158c1a1474283911921be324c364841d2646434446083150a521a6c2eb86e122350e3e6ae851d007e141c85f911921be0c9ca268619286e03ec1c790d116064454af686e10cfe446c12c85d72aaa03bc46089151f9d361e89186c921c535ce28e90be9abb35746ca88130a2236546ae8d732176436c140804b22061b2420e90cd062a00d46c3860d055a146c28e8b5921fa0bb457790ea9b0f51c462a869f0b32361a1b8c3d105da0dc26cac5211e5d0896112825e9ae735cc6c3c51d21f935ce2908f2f05fa35726b0c00d163a14ec1908d5d8a3e440258ec52116392c960338b251d15107619c828105b210726adc25b04b2089439c871a9aaf02fc01c801a830b0614b0a477d8a1616dc2a8853902421df26a5c0a3157d0f3e39c8403079d076639c9308839f073c0ec81d503a2282a694c09f136933ce1db96bd149133c63e287cb13e533562ca85930935038696e96e12591036e070800301b53346a4a879b2e6d094620182512cbd332e1c689509927141c6b94c8f8a4e14848ec447385aa11cc1674c5388e6583a626c4d91015203600e932714cd0bee17d880c987f49dc920862124f522161ed9386884714748b743bd877a22142114c37890a5522089d5e50336044a61ac60f0c0530ce0c988da984f147c8e64c2588122d541278db8983f41e420c917e980b0f741f484e087131fd41c44bf597ca475c6b2926297cb358c6ae91f097bf475c8e2862123b52f7686f91c720f65edc8ef4bdb840e4a8a5eac4ad08692a462c48be5152254c23a2c7430e8a200a24ed5b7036110863b1849d088a10821d5c01f183d07ee0fd83aa94c70b6cb71465b8346298a082c65b02092f4e18f95dc851f0f641474bcf85ea34a21c8c3911b2901261a58048960714345814139881604e25e2c45b18992f0e3e78bc28fdb0c943f641ef881607ba599c4b316651fc639387f092e30ea44b8404d800201320a3c2e1028d13d628c84f497871ad46474ba782e6521a5d2c6c12e352e8e00f964c8cdb07343364b9f80425c5a5ccc15d26fd2e5e1b092fc8ed70bb4a8f44b9858e4baa21dc4b90ed64a34188843a87130e242734b95895e0d3a5c9c3d9259d0ed61f983b497230c4c34f4b8f99b24f049e94b8d8e720f425c5c00b04752e2613c811700e12bae10c825385020e92123c24704a6006a56ac3db2635287ea66858488b32ba457387d315d50a2e50f89c508b22b3456a828a8a5f14bc2a548c98e065f4a3bec5852e9a2322169c77d05a52e1e214831329f52dee42a96b08c2f0ebc062861696f31b5c0644b758e8e1d0c32147f18fe20f7a5b9cb7316ea309c3e38c2496ef271417980c896eb1f343ed8c3496e730b461887c918452dbe0ab801905a92db61a2892096d7010cb724b698cca17ba5b3c47f26112d8e3fe901296bb1bd467983ba8e571cac39484ee849b0934ac24b5783f2) (ReplayFast.packedGroup 6 0x146a6e9d0112072530cbdb8fc49a0f57243c78d070dca1a72683c0631a0e140c01a8aef2b8a1c5c7788ec92f6e39ca683c0631bd21e3c01085070bb224644ff88272646243444188c10a521ad43508c9d138a18348f44c9d8c1a49fa4e2c6c9050256ea4b1c06312c60c8419484e7138a02742f38b9d0bb226ea5cecd07019213140a049c5938a258c190832909ce018c2ec85030bce37bc5ce80c91d7205046e98eb6973b0ca419086c91a0e327465b851b0d265514535949319662e741e8823718b137be77f8ef91dea3b346e9c4c50c1a15446fa8c5492c737a44e28f092b92140c6f7860d0c2a146c7558e611d920f444b149c580c6012c2838dd30642271428d8035267e2af40998deb103e22bca7b854d0bce29e24e2c3210652139c010803f0a0e012c2f394930266176409189ff138a29bc48684c50191374e031804b1e1204cc2f38df10a3614ec78485071bd6207c45794f70a9a00d455e8a788c732b2c31c86af8dc21aba31ccacb00c618e46f883210652139c6e985e729ba3a7c7478e990c1a315426485511beb58946534df38f8a27c231ccacb00c6141c01f860d0a9e524c6f782d71be618e48bb8c391fd118e631c88c51182220c99185531fb23f5c19c96549be73f9c61c91749bdf00d46f74df1806a18346f7d40d28e137ae01f85071926154c7ff4de9806a2bba5aacdab16a9379e01381469bcb0ce46aa891127cd378e4c586c9237527164c59323118214a4aaa802101922714364828113160bb48db9041104208641db97709bc3419482a96ed20b1374e2ee85c722ed08e628f82391ba614aa6efc4010791374e28e8dd29bbb019ca2496e72b912e2626095bb1712079a27ccacb0a3255ac03394ff227e13e4364917a99e7009c1768cf29bb7140cb614dd39ba6376c6ee806289f300a404e804109f1377628f8ddc89f34dec03986670ce64bcc4f489c709f2275a6eec09d00ce478c28c956b26f649ec33985e30d9249c42e389de9bb7147c93b4dd38a3a374a6ead39d12b133ce0b88cf29ba7374c6ea851f1b1937560318dd50a3e3bb22a4cc550a924cb26eac51f23c6141c64993231182574c93d4dd38a3e45b26e6c4c12de1372e19c94d89b93003477e4d8d801a49ea11cc51d04711e06a6e8f9e847308e4409800d1f4508e6031851d047117e6370808e880f0c4c2034303876e14e41814307876e036a181c11f01b508e611c8f9f1e8e3d9c6ca94dd1c860a04aaf42398472140ca6e8acb24f247846e595d28473373401a860d18aa13cc29a85010bb20c0c22e832911b628cc0c981330bd20c1c2fc85290d6a37243508123047117e645f88c100b24c8c2fc8e5f1ce2009c3c043079d2e0c1c7ef803f2aad0c0e2ec85011b1a37546eb8dd32302479475a814105c200841814dd38bb2374cb618dc90d9200841408c93024648748d78821104a1304176821910ba21ac42a81e7047611241604dd3917e2314460886b11064c8c6e98c9309823bbc6e496ed1d4d375e18a869a9bab176428086b50dc217a429484e7117e230443593231baa17e475a4dd599263bbc7628d5509820bb4753831517fd36362ec916f1d2e44ec183914702465b0c26088c5118e220c42c96ed03ce36348974dd3a43a35548c64d078982341a6e5c8bf10d635546e54dd19cc22b2c76483d109820bb41db8bf117ce2fb46e7c7ff0de137365658eeb24f2478428386c919264c8c46085290b8e49ba6e5c7132355372677786c91d6936567b386c91f450c1e8b786c92275018e03183071b29371e276942e9ab710b43b648e7863650dc30c853d0d3e1e1c6ad4307860e019c473490b82ce12a2183c30700c6242a473c52111cd150619285410d3d239e28f88e6884b10941a682d091cf018c4738f38931b13cc4c68693138d36eea6e829b861e0a6a473c063060e38d4a6e8f371e763cac28288e72afa16fc79a48e7917a22bc4734d738b72446a6aec3252ac5088616d8220801f56140074bd18ebe10d24d1c3d113452c9618e8b1d835651c2535c5430c22315248ac5030b7e35fca2e47b9930e22fa2c1c63b0b05182e3dc860a91c30ce400294d8913f302c0408b0680c70c1c592851f00c51b560208073267a4e4408382c5157d090e310828317a1018e121830700c600d496492a900920c441868e892202439436a9127218a010444f91210dda18cc767489f8b1200d428c956b00e601d42d986732e8e3f4c326c3b71355018e121803525924b7416b815b11c24b34a6a81ab09522454020864d21b6440c88090cd21d60ce436494dd25aa1064af990ff217621ec031464da5ba056c96482d70c9a227c87390e514d63f2c0a094dd004e0edc05b84190a06438cadf86c110da21c441d8895118a035ca3685670a51227e32692c9163a1b2444f832d0b1234d4531912110d6188448496a2913f0ce496e815b25920b5c01a94dd25aa227c43692b710d620ec43d890906d65a8c13c862100e22b2c8798fd1022e009c9b94b1da5920b5c8938b1d1faa43dca6e8219004e0edc20c912311fb0a0c9f2823a8c9b4b740ad92c905ae00d486490d521ae3f2486586c929ba4b5405b850321a642d41418621076e261c45888bf11fa51b43268528930f016442e93fa922b0c1c73e8e8b1cf6394473f841b94c6106420d48e184864b2416b8d5d11c2245486d91032202))) (q (ReplayFast.packedGroup 6 0x263427f97110c4a2f7404e95c92b7a0c346d48d9f00c6147c8d690a72d520ce493d4bdd8a3a0e9c4c684ff1b520e9c28e81c9131a13fc18b80630a3e34dc776498d862e14740e483a70062263404e95c912262f74312832d009218cc37689e90a3e30fa6acc8832ae52f764c6809d2b7a244c18b80630a3a07243898d5917ba05026acd5c905ae1b6c5069147225e417cb54833922dd283636d8283141a55cc1b5918d06724872506c883118a3564abe498d862e018c28e81c9074e35a450686251b5237f46fb898d2b4e367a4c6cdfd074e58d42fb898d034a51c4477c2d7165e078628f916d1dda00fc47781e09bfb21fc991851f22da51e47764df7ab765be48b64a0d874e58d428e8d69062e018c0e4845d141a44ec75a83bf23c928362fb86db141a37dcadd8ec5077e48726fbce9722de2f4640893df174926364c691471d8a463410c803f03c2008416c94de931b1b6cb6c898c941b17dc43f9323119a2e94777803f03c245ba4c6c6db225e3a9cadd803f10460782477c82110ba35f20e4c07d0391224604b936a8e830bc417685888c4b1b3436d91e289ff513496a83270c3203eca1b963500da482227ac2832b750ee6095971d1f010eae0c6944c874f01f431b81c9862e03a205cc3930c26245c09993f32b8e00cc3f295350a6a58dc280822d00c60bf448b851f0b12276c6fb8195131a02e40b88ff320021b24b7a93591bb502e62c489db131a37dc01f84f5003e04741188a0d1042207c3008059115e0e9c47783ab01b613f427f80b301720ee43a0862502a6055c44881c917a113d62c484f52001263601f903f23ee08c426085d9131937de2c48df702e205847e149db93b63bf26fbc5891bee37f46f790010d9238026f7c03f1bdd38067f996f3200137f62c4908109eb130436484f51bb537de01f903f216237be00f811d1bee08c227ac8c710b2231444185d903ce048c08f8e651cae395472c86c92dd90a7e0168613053e1464abf93511bde537419884f49bef20e4a4440e98a3a03a26d0cfa71f52537472247179f6a1c5c72540e9847203a47d18f9d001a365428f8f9f1f425374721803f122903a628e851f00c603a40068da124ee49bc8f092d50b8e1b2404e8eeb0a0e00fc29488c10c3258d49918231205d368607480631b4234d430995351ab2178c7768ee92c4a15446fa8e5f0266047c5444da1801a184c6d08df51bee1b247fd8c3923bd37de6ac803f0a0e14a44609323046224548164df5a89a0c9c3099535293a4d7a074c06324f649cc96a944d0b8e027477794370bc65894091855118722a2407490329bdf4d3cb07938081bb001406e4deb82f213049de4bf7a5aa2fdc07d4da1807e140c2ec927b23c61b24aaf852904f222fc460934d10d64c8c8d6823112320ce48188005057a5c4416d8588993b1dbcb2146398bce255a11cc51f09f208e403186390bb2140c64e8fb51f5e3ea4006855123163db472486c9005e14649ca96c309e23c5446085351a0f047c6d04c9d993a341c0068f691ed6462ca6e8e3a9a0f140c2ec86c92d8622fc45e88c1118e21ac449932310b235546498d0729ba3e9c7ad97391e462cfc58e8f131ba3310c7bd4d079c8e38e4a49860d1c662dec6218e3c993b1c5c7d5918b1c952e1e37085e696f70c4cbb04b1d832e2e1a4c6cb7b10491c5ea6e8fb08c733d345658f4f001a3d043648f49122a00fca6e8e368bf30864172962889f3147c117c23900c617e427c822f0c72019c6e446398c721c5c4c683110b1200d44e2850313b60274a6186d50a3240ec85680cd24f9276e2ec8ebb1cc61b24260852926f25ac24e2c58918762b6c99f8e750a025edc779498d865a06aca248ebb1d5a176428186c91aaa598c29447179dfa4a0c014809d15b61464384c6d501c118e678495c90a76398c0998ef71d76047c53580352a6e16241e883b705da28da117c021007e141c031871705ae2634006822f0622162431c89ff23d508be010803f0a0e17643848de31042207c991822f230d263601089ff25011c5e01f850700c614ec38b898d163a16224c6cf090c72400401a85532b8a2084840896380b22e7a38bcf09004240fc3848035104254dcae280590b122e7c85844f98bf2018c8bd800d0bb2140c89f86c90a5213e445e8e9d115e34f48b946399316208c4e245f980c617e418a8f090c72258c3c787170d3a1ad437285d9131a57244ed4c4389825ac24edcf091d7200d43988aef1ba1263628391bb1bd5258e18a8f0900c6258c2ec80350e6237c457795c91df63be429d86c51ba23ae24b1c31500c6012c28380210bb2246499188c10a521ad434e803528e237c42cc811a8c7337c456545f980c618e44b1878f1a0e0c841948c9d0a0617e456d94c3013a20a44c694dd13b61a6430a83d1188615446f786c902825edc83f4def93ae507c2ad96eb157d310e48691e9206a1b2432649db8a061764194832105ae1ad4349852918aa23142a196250b2a220c1e889a713a2276c11b8551121a55cc8f4498da9ba49fc85797b7245517e619082d70bf21abc28d8eab1d724b6419c80350d921a4c6218097131917e63c785f91df132764b18d0706420b5c3c780630a0e00fc01085d9123227fc410881f264621ac45788c126ca14a435a8c9d1bc61a949ff808f2309327635a878f193a1a626f4d33f2926) (q (ReplayFast.packedGroup 6 0x1b6cabe88c5118e220c42c84c1171237820f1c1b100c602ac0f195c705fa16240b083710db612740e485d911be40da1b8d5c70b120d440e48371074a34d408f85d91b9a21544618d632d850e96ae389db0b110dc681d8d351cc5078e01a81b100c60d44055807d09f218dc0f18371056e3bcc04e80e100921bb431996dd25010dc603e84f90c6e00d40e48e63013a0384024903f0dda18ccb6e41e3836201f427c8637006a018c05581c915de0dc415b81e30e260c544b292d90e623a6477a890d0c620f4423341e380c601f427c82b702ba02dc01a8aef0db60e94ae482d7121a152cb54833903c645d22a5c6db2262376c14183b70f710e9601a8aef0db6152c7508e91074a3b322a5c6db1d523a6477a82db0e31127608f85d91bb64de46e6446785da0edc6c543a58c421c321b8c03515de18dc1a883710e260c544b293531ca60ab47328e590c620a0c31082ed16bd0dc6031803515de1b6c1b895c928920b5c0ad83a50bb2237c6e987191fc10e967f885d911bd0dc636d8e531caa0b6438c8e64856f171c477964484a7188411041e385060ada0d8c93d0157072428e81e304a602ac0d88da90392367a0d8c51f03c6094c0e4849d04a6078c0e483712892572418881b086e301f40f180e90db6094c28e81c92b92367c16b916d235a1c6493d42b785b2009cab983b70832351443e425384a6078c28e81c9056e16f483d42b784a6078c031851d03920adc2de8eb51a72477a15bc5bd1ff5094e28f807d03c603a4031851d0392094c7df8e71298e42a2129c07d03c603a4031851d0392094c15b876505733bb481894c724f50ade03e80e90db618dc03181c906e256d40ad854b016e119c5fb8eed007e007c1448d87074a08c415b82b911fb517c413454b8c6e2fdc818437180fa03a40e481b1289a3bb48188589235a312420c8d8684a7078c031851d0392094c74b8fdf1a7245a2129c07d03c603a431b83510a3a35a41568063006a0dc42a5831128e2056c47e82530c422594319851b1755094e05b80271dde361c9dc825291fb072469b8e5e8a9701f4074863706a235a436d8063039206c4b2585891bfa37da1b8c07d03c603a428e86db00c60dc401380b708ce0b6438c8aeb1ddd119e7538d3923510dc60e48e5f1fde2c0c81941e38a3e0dc4054851d0a96078c47e870b08ce429c96a905e91fb534c909916c8e17478c96a913a88cf02a4964870b08ce51ac0cf815b11fa4b5469a858924ee1b6c93d8c3f044123f68b6914729ba106456591690b7e24b4477d5212af91c2e18a830d22d9119e89792d52359078e1b880a925920b5c01a851d03c6429ca6994dd255241ec852906f0db61c6485441e386e2019c1b8946b033e02a401a851d08ce478c0a094dd255247848c091df23ca078c29b44678a9602dc116837101524b2416b946b033e1474477832d0e16537423392190db61c6490e446784320dc4a6e802701524b2416b946b02b614741db841908ce23f493792790b7e5742477c0b7045a02a496482d728d6067c0ad803503920c542c483b7134649dc1418987117e55f42df92708e1702a496482d728d6067c0ad8035235a4634a6e83b723560a0c4c388bf2afa16fc8d4454b86e202a496482d7009600d428e81c91a6640c44c68fdf29ba4aa47fd902f1fde1b6c38c903286e3147c01a851d03920dc4056952929a2484ca738589214e3bb481891ad22da00fc4774371806a14740e48bf31f7e41ec8538e710e1642241b8906f0a96509c82f454b85b6007c10c854a86e3422483d8fbf006a1d9418a8e2d20be1cc41568d6906e138261e88b5297e714745f98e291c1202dc7158eed23c600fc00f8aeb22da38942c481670832361c93b86132a6a59040908535271538ae01a851d0e1638bc01a870b1c56509c8a38167083238d4ad888209c6b00fcb204e2b803e00fc05b8aeb1c5538be05b8eb51d8a059c20c809f25aa3a5c77792111aa938ae0a381409c1300d40e48ffb1cbe40c4385900b08320b6c04f92d51fbe0864649949910412fce01a851d1c5602dc7178eed23c62fcc2c481671c1245b404f92d29c5f00d44434e2d806a0c54398860d09ee375c34f813b28a138ae01a851d0392221c8184e29806a07247f791811d4e46b405b870b231a059c7049427225d38261408c9305da38222dec0a10b791276a24809d093938960cf95b48d9b1b3436091f69a3726d468d4bf3833e2fca70ec5f725b13866013817f05da0edc707cb8b1c1b0bb41db93fa934755ac28c89a28e17067c46d454b8502324c1db962e83d301043f180a9006a55ac28c861129fe4dec039854b054e04a40f4870b276d382e39b8c549c130edc702c98710410aee10c8027016e1064ac483b71092218c438823b06b60aea4d1c6111345380e1eb83c89c03009c9614887813e4aa223dc47b110d367e014809d244e06c40424d33a062397c4e2c0a925a9263681894d31cbd07264c6804b0392050c69980310391263628f898c853b0a74966498d839226340188d332e22018c4e281c89a67072403e8239267e2b6c5eec6370a3500c6018935a853b4cfc035829c931b174c0e448ef803e051a3f4c315255634ca1d3c31525561fa20e4c5030392019c1d381c9131a147401896350bee0e4c05095770a765344477498d839201f490580e883930e9c28e81c9062e) (ReplayFast.packedGroup 6 0x29c7248e470dc620f40558e4b1c8a15442df86af1c9a1eac36286cc8d2300444724399814e22346af8345002e0e6404d84d50d3a07043484783876e05ec06d43a58c1a1b8ca17422f815608bc2908f6b074a02e2312d41500a50e960558f6f0c4a38ec01f851f1eda0e9448a8f688c4b02aca6e9522874b183435a86c5285e0322117c521045d0e163c1880285730704450422f874a0e1411c80ab045e1b2428f82b91f5e189472380a31f4e1c5e2a885bf0d5e3ecc37887ab0d9b275c47889f08d5f177c3c789d12c4a166a312c6c9015600fc48a8fa685731b2428182390156189415c8da101561b2428185510b7e14a445e88932ec639243578e4c8c4b1b2428180ab007e378c64989150bae207c45788a70d5e3eb227cc55113ad08be28180ab0a3e1c5c11785511f550e96055851d1b2a3e7c28f8fa129ba390c01f89151f390d361a681c51a950e1611c80ab1e9e2b2c3648503057238dc01f89151e910ae601780410a32028c99c89fd138d078e28f81e2845f324c10fd41529ed078e055852a83c30cd44cb41c999b6337a066c0ab107902e628e8f66815702e4055803503920c64ae285030199072605580b9006a4f6c03e82390a0a302406640b98a0602ac06694c303c202ac0668195039201f401a893d00c602e4344944d166e2bbc1178543028218dc099851b07a24b640f1817111de047450241e3a006395c1df8fd8817302ac49e8063019a06540f081e3043e571c0a08171017218dc36686ed0a362c1a05cc1e1015602e428f91f0843f02ac49e81e303c201f411c851f1d7647dc89f801f0709078e0f081c90a3e40020f0c0ab019a06540e49471298624f403181e12b8e51340f186370db64b64376824f0a3e162428d934713b5078e05580cd032a07849b7944d2b8e24f403194c3039202e45f2851f0b124a0c77b91b120765bd401f88230aa50786055893d019a530c0ca947125ba00d40e4807d047218dc36d92d903c62bbc30a83d103c1078e03e80ab127a08e431b80cd29864b6436d819528e20b5c376851f2a1e2d920f0c2d7006a2bbc31b92d90a361a4c34b863d113e319467082890506118c74840ab83c2087cb27821f0a06147c055851d03c201f459c8d3500c603a40f183272b91078e59c8625013a49c42e386ed03c5087e0f08393043e18dc281851f015614740f081c911164ccc03182b9266240c477691e30c4a16248d6803f0aa60a2416d8d59104d0ae69b794170571087e28184f883c3140c10f8067043e13e428e80a12aee18dc01a853b29a20b5c5978e1d03c1087e066851d074a13e499980630c6e237c04e95c905ae147c10f871312c64794b8f91df23021b04acb8337153a2afa4b1c7132b920b5c066944903264ccc03184f9074a1474506421f813a00d499986370c4a37740248c3f0dda087a46fc035019a14741d284f92666018c31b81c91ad2147c4b18eb51cbe3bb436d80271866237c7624963819a14741d284f92666018c1df8d3723c9237e17683b72b7605c443e885d1716261a27cc0cd00fa4ccc07443a58a3a033499983a5001a45ba1d2c51d227601f4066851d266603a403181c91fbe0e9474b944922d2064c2e39147093a55f21d2d4c722dd08c60c3962a83c7178c4ef41b18a3a49e2066c51f03620e4c0d88231019a02ac0e481e31026418c7e18027050e51e4abb80a1104241c4a82885d043216241db82e10475078e0d880ab00fa4f6c11c41b1819a078c055908105fa06c403180cd03c607247dd823100fa13e4a639082846303340f180ab04620e94033800d1ced0e9605581e3019a08c48408e6b05fa078c066806300fa415c27c809d2b92010438982d720ce420c36086212b2e0cdc04d8a9d20f908c69ea81a11cd6501473a40cd8a3e03320a2c337157d033606680670462051406683a511be07346e48d39298e4a02118c145019a237c0e681c9001a40fa0a2c813019b237c0f181c9028a400406691ea828b00d41d288df03c602ac17e8aef0282051411895c90e260b5c4b186c1131a44f48c18027076e10642ec8d452cc926362e396452a4214a24b1c0cd23d908c60a281e3006a02ac577814111be0bf41d2863703924b6430a83d111de00fc11894c71042258c8a048ef8c6e17bc7478ebd076e188428d8c62828b078c01a80ab15de050446f81c90bb205147fe43a591be073403e82390726237c0e6807d047200cc0f180ab03920bf480091f11a6a184c1d284f70a6a37ba46fc0ab118724f403141e38a3e078a2aecb671801078e0d88063015607240f1804b007e230cae382fd0b12130446f863705124b642fb8bd111de04741188171104a21540f385c70aba42aa477c2fd207d237e05595c70b1200fc025806311be04741188171104a21542ec81e691bf02ac0e480b92075230e0f181b100fa0dc427c455d807e08c499188c12afa207c45794f70aba37ba1b8cd3700c5078e0d88063015607240f183712b8e0bf42c48e751f8634d485686db0a950dc60f181b100c602ac03e84f90db60dc473a90630506376c3dcc8c5110656ec2c48467835651221b8c1b100fa13e436d803500c602ac0e48aef08ce0274ae4804128921c4c16b815b0f72171c1b8905920d21c6484647b99f8224342a5c5d91bb612769bc8c4288cf1b6c31b92d91c9e39a473685f705061dacb1c95ba86e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc45f427d805e04ac0ce977d0a8a245c2aa827c917f575c03d446b876e01fcaef846a917b04342ad48a7833e01ea450c2ef05ba44b244fc06d17ad10be02c885d1c31078e01786190eca0c3c1119579085e078a3c0c89f00f5152e2a587811dc1227e5ce971321b921962e7812314dd20f62a88ca6904701b412c47818a963acc1418e948c730b6c176912c8a9735b48eb8287227115068ce82db23a514aea12933081d3186440e40cd85fe0bdc0a040ab8c1e2dea02fc0fb04460c3c3b2897700be355a028c52100a1016e30c854080a3147c028803b01d203340e6805b015614ac00680671b0a3ed4998829911cd14ae0748051015614ac37d854b0d921b147b68f6b019218646de454b8df63ed47b78fb10c321b746de8fb88a5703a406680510156152c2958ddb117a230445793230c7219740a18e491e2a007c48c46399f5e37e47d4452b8a9603a406681cd00a202ac07d8619286e51ec28085350a5602c428d81330c72171c3c085291c6623042a88d068c7318dc0e68da11046048c2ec87bf0c7114ae05594dd107a3da42958f6a907b537402880fb0a0203a4a3d8619019a073402d80ab107a171c29488bd118e22bc42c8df91e2626b46e8483da9ba03ec28086191f4e35e431089ad1b7624341108f588a9703a402880cd01563ed47b7861928f626b478b854b1efd20763cd8ac28e1b1efc2f3466193da01ac55346278b2650da283d625286d14163cd95e284bb5894acf40e9819a073407480ab0a3a3e8c360852b1f3908be28d80b1138d078e4b8825e819b02ac066822f04ba03340f180512c6e184c28c89170a3e02ac7248f1518723ea20c4c189085a055212ec0cd00c60974055862700ce02ac360851f1c9200fc48a8fa884bb02ac31386ed03c60144282825d005a010405196dd04ea18b431982b31612352c38a83eb1aa2070406345058d82141405588110a3e22547b688c12e5614a400f85b525c23c5212ec0ab0cc1033605580cd0e1a09747d580ab0096014461c81431e2d0976386825d019a0144a1287810c1e141c0558917103a20f429486c90d8a36f4064483d8bae208e6de8fac903b00fc05588c126465904788478180a2183c01f80ab122e24543648c391e0d1c5e00895468e1b1c3405594448e1b014412e9425019a00fc055851d1b2a24522b7c0fb0076183c111830f04b619fcaf6425d819a012c38640cd80c609742b794dd0ade028c03380cd01563ec47b58fa70d921c5a2b7c0cd0156392c72280ab00a2391ca128e3b0f021b2445486190b7e14a46de88c50ade39323c0c33706724bec71c4547ac4a33fa066c0cd0a3a02ac3c044ab8dc2558a12ec06300a202ac31b8547095620740338041014609747d597192dba188437885df13ba4fcca1b875b2c4a27ac2b289d48957151c31b806300a202ac40e80670082028c12e86fb2e32208c31084ab0de23ee43ae93ee8957028c255482380c627a437885df0b7e277240ec6370e1b4cc402845478156511405580cd00ce1bec28e852b1f45097605180412e3200b42f780bb0c5a09cc15983250e0209746a883cc80a302ac29085471e9e014436080ab0a42151c2958f488d9b28b40368a7c8d5f1b5caa0454780a2151ca3c881f115e0efc29080ab1a7a3eaa2a3c51d0a8e014429080ab1c961b042958e448b5b33bc27b45478a8e019c290805101561bec357806300a21484055881d00a214142ec8529118a205c44188bf10d6148405582832b7616b43668fa31eee18846aa8ba50cc63d5c2fb874f062635847d246cd9f560a0c6aa8ba50bee24345bd8f588b5b014428285d90a52231444182832b7622f44498521015614acb9c8fa31efe3c942d68b1d05b23d72357c8230a42014431b80ab014600bc3578fab1f3a18843868f590d9a24340d1831316762dc2366c051015614847d58621050618dc17686cd0bde5b7434989948d9b10f4aa189170a861b3478846af8a42014431b80ab0b7e154429586ae9047148402880ab103b3dbc2958f688d5f3e8c3578fb90de21cfe55e93ee8df71b0436d8f6e8d9b0edc1e889a9056625e22a3c5210156151c28f80671c91151e29080ab0a8e548a2d6c5050b7e24542a885290012000445f88bd1182217445788b3047e13ec2fb863b2d8a550a2a3c0510db61484055851f1f6a3ea4295c5050b7e35fc6fc44ab8b7e1544357427d8c0e151a028c521015601447d380510a4202ac37d85210d9a014402580ab0a3630e499f8f1284730d14184936c80a302ac02885211e921cfc05580510a421b3428f8c391e9a524c781422f8a3e3ed2079c8e50b26552a028c6cd0a4208e411780ab01e614aca2280ab00a2049628e8fa280a3029c010803f0a0e02ac480860d187234f448a85510a3a16fc45888b5117235c46ba8f571e1e21ac47180792ae2186c2d6805100a603fcb1286a70956049413e881d13a64ffc4328b968a5703cc3668521015614ac7d58c3929263c5a295c521047208bc05386e30d9a02ac1d2852b1f5a524c35b86c51e2224341db8121135656a44ac452b81560e9401f9493187224543628f1881e71484055851f0a5614840558fb51f521b3401f80f31f6e1b1448a40f3845e148411c86cd01563ea405385df187215442df8f1513a200e42a2819d0a620424079439986120e62366c22f0a4208e4055851f00ce) (ReplayFast.packedGroup 6 0x30dc4f043958b8a1efc1ca970118910e562e287bf04f608741ca8d270fa634921cac7c30f8e348a10ec3df0c2a1a62079c37f06a217143df8c410f561b141ca890129ba18345958d21011e2fc4a4987950b2e164c59180f3286e13bc97a83d1043a326c2248c84872b31043d585c50729318630c965e98bb1efc6cb47d18f7e3484b80930b18910e5636287bf072a1f4498589f1040a2aac5f88c518f2a164c3aa8cfb0af234c23e8c6c5072a1efc6cb87d12e02029c3ee47d193e2082404643958f7e0e543e88c4e809b00840264c4b8f7e312a3e2c9df070e1f12627c7bf13be0e1c625c7c518931d5c3eb4c41a8762d7602882a496574c2c0474b0d84f60e1c4f287c313c509ee13d8c6119750dfe2e287bf063e2cac5ae837f0f56179c1ca437f96ba2cac3df831f06fe171462085e716192fe61ef930f0c2a1a825e1c5c50f7e1f145e18b2926064c145e0842398ee08cc2114b5d96561efc18f85c52d022d743d585e107292d76a1d9681024b14840924b2b8f7e1b1436b8b2b18921adc5ae8bf898931b14620c051187f14749214c25a24642bc77c8d3920792c5e58b8f3a97f314847d84b2b8d8a0734b408b2a97e31efc2f04b2b9b721efc2e285e10f7e0c7c1bf84d5014e1f3a586c79b0f7e166c4e08b2b0f891f363df8b150f9a2c341d68a0a81130654044934116a302540a947e1a4ae1b1c8e943958f7e1f8469084bf261657fc3eb8b510729075e0eb8b3097b336cc25796e8974305c457f4ae395c643da5aec5e703ad2cc62738b9d196d2c5e292911895a75c645694af380a23ac20e2c0a30f7657fc0e28abe95cf14947cc4ad39b56138a0a3c5e113bd01361db82e1028e10640b3892d109201344224a0d84321bda3f0cd212e0232da3efd4312bfe0b423e8d30b1a41117e5d08b3117b111365068b5d162e475a223c44715a62fc42248bf8888f111c22f844d18a1111e579844715cd1f2e3e58c008f931f845e187c90fbe1f4469847c997861f8466287c919812c5e36392648fb70c6caf647cd962e1f6c3e68b268b77495c2dd925e874f2c7c1d38afe9367166c10085a0933f0c3c34e4451933e11424d5c9b313de112c4d54bf7863636625f4ccdf19c61f046704b5d8d7e1b648ed4a0d8dba283436291f293eb27d44f747578f761edc1eb86ff0ead2ca6b1f943693eb26f422b89aa93c327844fa89ed0f9227c24f0c9e513c21f1c4ef4adf8d865b7a14fcd35053d24fe1c08c24898f0b7c263471985b21c623ecd2bd17ed09ee3ec8ade830f09ec0c3405b927e016a451c50b1145105e2908416871312141c446098fda505a24dc6092ded0a2e24d828a958f1c945ae447b88f64ea2263c6bd098d1c6636187188fcb00cc3f246f78d8e1bda451c01f158d060e1fa8182880f228c2034af58e962ca256cc2e517d11c06380870f0f3d27ce2cb85e48bbb018c87d445199862bfc2288c8a8bab17540a08f7305ba46222eac5d505b60bcc7a945d59ec60b9c8be45b98a4223020fec1fd0412167a182c3050b7217742ea91089383347457a8d1e8fbb2b644e087d90fba27ca4e0c9bf0fa627025fbd305258e0962182cbf7060a44422eec5c90b76441a2dcc5dd0b7217148894c0d93da27c43e089ee8f8b348468f87c5196d1f3e4dd89df0f9e27924fac7db0f9a27d2604c02d09c24d9cb334a5f94be01ea222c9bd136611144f74b0b937a37cc4f74af58f8234824d0c9a115ea1f743e789f49603060403d4af593da1f2c4f84ad993de27b43ea89bc95af2214bbf4ab1803214ca53dca0327322c021adc35b15fe2b041ac8ad886b729ec1ae835b156d29ee558836515ad1f5e53d87d71a461f7465d47d78fb21f5c3e98cb895bf1f0c3eb8cbc93ef2c2c56f8af4935f27dc67889af137d2fee5228c2d0ada306a571c4c3196d270e4e18457089632224e1cc4f088a31624d0c9bd137e1f1c4e1499f95c6320c21f8c988cbf268432f844508ae267a5e2c223061e097a478c8f100f506060c08f9102fe3c320c0c18102f64082478d43511e23e425e1c7e125ca34743e58cb6962f2c5c3e38b18888311045fd8bc518ba111c646408d989602346208bc30fa63322220c4bf08822fea5fbd2751ae52fce7fc816720f12f963988e0897a313042e384369757491c84a8d3920352e9626186dd086d0136431883b00992e5e99f8f0c94c329844174b8b8a4238fa5c4c4c30b8a10de21b836e96f31d3c6cb85e11a392dc629291d28ca319447a24b67a9ba472a5b2c6db0a1e5b0a5afcf950e9e3e6a597c2e117d12bae92985251f292b86015933489af135c9778802958714847c44a9d805230ca516ca2d226e450c16d912a945b28b48c482d9028128b617082ed22f927f64fe8f4322860b9c89549fd93fa5eba357c50f0d5d283636d8b7893bb0be44ee49fd85c60be48c449ebaca23e0a4eec2ef0281227628e85211f0905b620c816c88d3366c83c416d85b605b423497351139276e1718c0c93a739042868f9491df156c47749a987a21ce430a95429347062c4738ae6932b009c1db876b2f3e037a4c6d6250b410e2e13c838a92f309bc1554971930e22c21d3c7cb1645061e18a83a7030e02224b1c54519a1245601280231fb923c60b68f1e91df154457048e787a21ce43ca85a091cb34f428588df917201e44c548c182fa05ac7de48bf85ae)) (q (ReplayFast.packedGroup 6 0x2cac08281b12926075c3d5808f0f3607642e08d2115421b1c75981211ff107663df93210f92102c27183e7026d075e05781b129261efc595860d29ba03cc77290290b820484047879b0f2a01ec34d81d7064e50dc7cc85350b3207620ebc07b07a208720d8c7bf268604143df80af1656537407981b10f5634843638eb301e247120d8c1b1020a1efc0578b2b29ba03cc8ed8ee52822075c03d930d0986155491c85511a0a33fc65387c72c0e34020ebc7bf064a12148b287c905024ab4208976483631efc9a180af0c1a1a8408287bf165603cc0d887ab1a42349c3f0827b0fa61dd4692807b081a120c3ac8b190b1e33d20d8c60d24ae2b9c1948c55247201ecb1285510eea340a082c5c1036203cc057808f0f2a1adc03d949312021efc595860d29ba18dc34481d706360f4410e87ab1a42345c63e82331a4a1f241c08373178e311c11b810510ce1802119d607255a32f41eb843f115a325210ec7bf1dca40a48b28121076e296c63e8c7726421f1c63c41d7a82202ba0d8c7bf268603cc05781b10f561efc595860d03ae345c10e831f06360c8403d82330702582c5e38c7d046e1942119c7bf0f9232f439395e50f3e31f43b4843f19290876a0980ae8363495c0d8853b15cd075e6a786a1063e01ec0d887ab1a42345c693827b0fa61dd41c08d2522ba2f1caf2823718f906c619081b0815f1efc057844d03ae080e3d5826683af075c05780f30b8249948ed87bf089a08743cd807b098632dc3f887ae83af1efc057844d03ae1eac14741d78f7e02bc22680f324ca16ec5bc40af902603cc10181d70f7e4c2c05787ab0b821e6c03d87bf261627943e886bf1f2a029c88584c5089232f41c395ed16e60be456540af9f3217043cd807b0ede02bc88784c502ea08cc16b831b0d2e459448b802508d640a2119c79b00f657b48b282f916e61fc45ff40af8f3601ec3ed80af22ca1fc417c89e1070e2dca0ebc7bf03ae1eac11986bf051d08ce0798aea815f49943df87c90f9e2ca498180af22ca5d941438ee48407080c190869c840708cc3d5820304cf17043e8420384ce1efc101426784661eac3df8267051f4d0c3e84267846603cc35f8aea846708cc2e0839484671efc0eb82038b3658fc34e85c10fae5c0458641d781e606c67cc81258a4a495a079c7bf07be03cc09285e7261606c402881d70f5627c40ff8209040a2c8c6628aab17e21e6ca4987950b2650dc67d83d101a2321422a900683af01443df83df01e6080c15240f383621efc1ef930b0b8a34843d5812529ba03cc02889df046602c403181d7187d08ce2e281b113be1efc1ef930b1a421eac04f8b5c83e7456490383b7203d04961ef87bf024a07cc101c2030d2e4b24a3881ff13e5080e01a84f70b2617820f9c1250f7e179c09287bf07be4c2c0d88b5d0f5627c41028aab18a21782092c7bf07be4c2c0d880f30b8a1f444ef87ab024a027c10180350b8a1e6c19488db1846121c5e141258b8a06c43e887ab13be1efc1ef930b01e6049405881f304072cc42738ae321cd07ce3df879b0f2e1d543e484870902121458a8c77184607cc10182331782102414782aa8407431c8b781771e9d07ce30c882301f504962e281b10fa21eac3d687a90e7a277c02887bf07be4c2c07983bd024a028c3df960303e634743e4860704064b4468a891715362f0432a8ef9024240f2092c5c503621f443d5812483e71efcb018d1d0f9207cc1018b9325a22d2454d862f178203fc1ff8d190c92099c3158e3107a50ef63df87970eaa10f468e87c9090e120423881f304062c5463b8c9116922a6c06783f50e420ef21efc08f0b8a06c421187ab0fa203cc02883df0f7e179c3df8bf11b2e0e343dd94312e020f941eb86990dae18c4630861903fe1684155845109da190c901470180a2544a211c1b10b8a1efc1bf84230bcd1b5e3df87dd0eae2c2a211c5c503620f7c1bf80510f7e31741c687bb28625c041eb86990fba31840ff8451240d0f7e0d885c50f7e0f7c21185e7043b1efc68f87d118961f0410e8d1c884703a40d885c50f7e0dfc0d18c5d071a1eeca18970107ae1a6424a810125fd0f7e0d885c50f7e17841bf438d811a0824606437f8f7e347c3e88c4b0f824b2c68e41b181e61b7436281b083b305ec3e641b180a2473a079c5c50f7e0dfc07981b10c1a2cac2f381d91a421eac1c687c50d4107663df80f30362179c595837f0b8a0764362838d871a153c5ae438d8c1a0e343e489e1070e1a6a1c6c7bf0c1a5374b0393210d360c842908b171efe3e8c72584c510c907663df8b2b0c1a1a842f38b0c836303cc2e287bf036207643d585e70fa107660d880f306fe1efc1ef930b0bce17144ef84230dae34743e48387071a308c5e081d92c1631dc119874f1595076630c943728f6076412c46d78f2a1efc3aa44238b8a277c344805d0f7e1b5c3e48387071a308caf68bc12c16108a36bc701261a1d0c98287270fe21c6c63b8cb70ed2324421f851d24390f7e07981b10b8a1efc2f383958f7e1f4462587a7138210346278bf8836303cc1bf85c50f7e1b1436b8989224613143868395261606c422487c907be2dcc5a78fb113c20be4173837b15964bec8d94b4fa9a62d3c7848c2488931efc594930526061fc4565976518b208dc1198cb30d2e2ffa0d8c6c50dae06c21efc7c90f7e) (q (ReplayFast.packedGroup 6 0x3aa1d1c4110aa23e0a117cf910a723c3207bc00f020a03dc117851b29fe14d4b12844507461b3c8858ee10b0248d21d1ccd3074611f499f813308a229f223ec5e30b86335a222ca831dc2142c91a422f801e3594117443b9b562d5a117c0f7006a003c08284912c4a027496e92c9045e275c2cc8595035653544ef807b0b4e16944b989f1087612f44d5847d0889138e2fd8bca819f033c632449d8ad22a9a248c03518aa027496e92c9139a0b5c11792cd035601ec24889bd098217742a883bd13ad124649f888525160f160208070845f178c4ef85c30b6e441a07bc00f01ee149c7ca8e411f061b3c286822e81ef003c08280f7078a58942a285271f2a3cc47c18f0d0d9e14242a8811f19a62a3c276973d00de3424687865517750ef62aa87030e2a0ef430e43c581ee003c08285271f2a1b3c7988d6f0fc600bc27884f7093a3c3424882f5051e0f4c1e2807a89233e0c2a88f311f2a010401784f109ee12449f98381077a306c4eb824900d6355cb5f8f1f12de366a248cf831f2a00bc27884f70bee124224ec5c31f0615447ca86cf023e09dc78f96c102121554a0f855b0a622a14381871502a6043430e819704462f3c1de44918a023d141418f99087f51dc6fc43bd8212156c1ed810d0eb60924616857914890e066098ced049258f207bc00f020a03dc2f19625070216dc1de8f95199e3e0a1ded6250a4a0e021d1c5510bb90e0692986cf070103de017800f020a03dc1d14247916237e207bc1050a4601042f192531f22441c36783bd05ee170c61181090ab614c407b9581048e0cd21d1c5230bc6494c88390210d9e0ef42e1811f02122a6a088c49114bd003e1d1800f020a127421f893d087e148c18b8110887f184ca9a853526be140427185bb2b8e10fc03d45c5909622e221fc143087e048c2c090150b8605c4621885110a601649918d408b0334f42a888b5119e16022ddc4e30b6654d429a8d3d0aa222d446788f30b03048c2e1858489c754d4b128ed11d06154423595c7028601ec0998e5d02e25edc08f8e6f032a282224ec3a3001e041424e84e3127a5c3c2c085b38a4648c22c0c03f11c9138e291893d1db912761d1800f020a12742718581229e0a9c85e8d3d1872170c45a8fdd11c630ecb56905c8b03138c535849d006a160448b933f0a8a069c3028501258a16cc01f85168b67237491d8e072dde516cad74581850200d421f81230b02140402b8821104a21ac42a918b0b864054621807b1426464c6aa92388b1f05c4aa84581887e048c099803529fe14d48c59015108242440ca92390d7a1074508919302e2284c03d44e389c65c3a28bc8df1a79138e24e85232462462c883449d9dce3b44741846b093a4cfc2a28c3b0a0239bcbdb85ff2ddd12765358e830b863b442a881331cba047c13b8e6f093a138cb1284ed15162a3c544868b0b262a4a271c1952ab616843c987f700f60f4426080d4893b53fcb128ee50d7a2a3a243c2d705ea229ca38446b8a463b721d1c46b001e041432785271f0630e41d18f0c8903150cb1283d117d511ae00781050c9e123401f852711ca3d12228c123023e3972224d18b08ca3d1221fce830bba30e47e64111a4623b7461c9020801f146408894ff1a6a041421f946b033202a49ea819f001e01ecb128523204245746ec9230887f0a4c08842a78aa2453a149c51910ee34d4017809d008257249bd85b300e61b5414982a71b021c121c0c5e3077904461c086bd0221108e02080a300e51046017839507ff589427843f58bbe33fa1efc551072b334c54785811a1d0e061c0802f0a32028c020807300ea042499c8677072a275a1c0c65d07010f4e17b82df1ea90ef688392310b865f2a1cac9c70ad227b21c0c519005e0f1c27881052c4a1464017939509e20104196828f0fc614f499c86110c0a162c0258637077a0e541e98381124623ac1ef8335087a149c7c18f9b1ade15443c9871b18de34443af960087bf302c2b48c1a87030e04a62856918c90f4e66f8d0f0aa2145a1dec519005e4e542788041065a0a3c3f1853d26721844302874325de1c6c03b8413075a04d4382878507d608ac2938f311f06170c2a88cff183616545b18335059212521cac8bb12520e042a8848c8703343ca628c6e865b44d41e78076851f0bc417b8f4484f714d46a0426780de2a942b0856d19ee4b9c69642378c7a21da0f4c49d16c9075e04f92c9062e34a469a81e90659041608280510a3e4922082c1d724ba3044082803526b6497408291d52212497c35e82331dbe048c11b915f2b8e050c486902302660bd40b88dd4846f1af401a82f100420a0420e919f14262434260836f10fe4c8c48c9232846734d428c9395006a572404e870883b304744ac41d79822475492e925b0d9e497c082803503ae243417a935b22120764260915f05064eac92d85fb23aa0a0c17a86cf12062174347876b047a408c2318f09034e245c56d93bf158107668ea890d05ea1b3c8ea890d221213040ec830d2b923c246008edf2762408a0ecd1d5121a44240ec919e843b36ac60441d986725bd4b54887d10fe426c43593231876530c95790231dbe0014004828926d1075e01a91d524ba284c0d595c72a6e467c8af82d7050617ec694944922123b7c0918d7d0a2a218c0d8c82700ad04162938f92815f03cc3df80af29ba) (ReplayFast.packedGroup 6 0x62c0e09501041a083c26e92f889f3149c7b244b3a5c23fe21e3c51f078d12460c581c12d1606fc6a593b72c2e595a246c5c31885078654881e08893170c9ba43818d9e0dba10ec3b11745068640584b31001003e082800f043a0684224848127aa01442df81e922ae0a74119924a853b4f5403186db05061ee45b241e980a24f540318d352b8e0a74925858903d240720d0c21d020a003c224848100a23b5c0d08237a2ae0a0449e80632abe1b2492741a189020144ae393f30b12068430981430fca40742df9199127a018c9278c430d925c0cb7a41a187021b6c24080511dae144c1448371034251c416b823689030144235c5211f151126132800e87030144925426580a23112124c57b1845087628f800e83af1bf46d740f798aa52f42d140d39f1e177c7c240698a06143c7c440439f72177c7d1400f820a003c021806901ee075c10e8233246e498c0698551013a13e210ec2930bc648dc2a8910d0b86498c069849119fd075e0078105008601a407b9163221a3b8c8c5923681ef443407b8d3524c648dc28481d72b8e01ecbdb94c3213d075e91b910d0aa2170c01a85e3013a0104ae495b7049201ec260821d194d03de8868ee3246e170c69e8c39116222d4813805910aa050c92a80f7204e5c446f5807a81ef048c00f85392912310c84f888b0b1101a6021800f020a01a4a35819916724f540ad819f204e427c92a807b016e48dc07b916304ca075c9314265806a0a0c21788b1119615442db85390a1213ec2c1899481ef06648138b39213e02dca35819f00f64f5492a80a9259234d4186926323460994a5d958880d3010c00781051dc601a48b18281246e34f445c8079114603da034c105001e010c771923700d2050c2354069a46e3b8ca16925500d2184c9af8c550a0214d42a885b71a7a22d44678585024203de18b902680d348dc18691a31dc6498c58192688087003c0828f9701ee458c17780250086443491b8449005e01a428c848d272a4ce427890270bee14d42e1855102de047c13b807f213e20cc417883110c620ec42a8cf301b230f42c480b303725d52034d2371f2e44348b182ef24c60a0c29292550702170c2a88509295a427c59f902702de047c2c08197157625a40348a08889348dc88684491dc5010e0078f9701ee458c177926b020a010c92a92370ace3b8c01785510a5a4e5428c902709e2196c03d8335076e1202296c3810a59084e2ef81a309b211cc9fa973d0425160603d8335076e2d6cac28bea8a5b48dc93185510a59159e007810501ee48dc7cb9163050234f4a0a94388a5b028c27cc49113ad049e156897481ef003c7cb810501ee4434246923708ca3b8c32e92630b86154428494ad213e049c248c6c324d104b662180232a3a2142093d2370cba498c284910d024e1514b12902719a6047cb6041278082443401d8d471c3e13c4248902711fe11d4093806b025a5b6ca4a449182de047cb608109117a15542ad8d8f1422088c38883e7032e10d2246c00f090f1b7c7cb446b9872409a07bc00f1f2e49ac08280f724aa177c9709027246e11ac32e8c391dc511ae91b85df25c2409c01192630cb601ec179817b04ca0fd6a8e88b084cb37e4934424d8512298453340f7801e010e2928f96801f003c07b80430d9e093449e969c808703dc1fa893d008611ac07b83f50086003c24385b304ca0a2428682378a3608da201c0c704dd0fd61fa804301ee003c1e3840300f60bd42938f951f0639044e982890a3618f49dd44038a4e196c7cd43ff851223f4adc43f5801e359400780430a960ab428d844517590ef68ae83b72041010e0078d6500850e06b1285550822550a153c55b07b614b2126c6cf2fad010e01780f7001e0414021946b033202a49ea819f2592093412484f90b650926b12855b18aa0924086424d81a60a9c62a813b25d20932153c72f049b09342a885b2849b01ec688877724a645748108283076e2eec1268c6e81a758942aa841118a9010e07b800f020a0ffc0698043054e0f1caa18381077a154491d8f830bbe0bdc61185650ace30b4b9e8a44877b342460d868d05ee0bd468885ff1f350e062468105001e03dc1ff80d300860a9c1e395430aa234242938f951f36196c2ef833119fe0e0468786550afe2eec0378a8e8703579c973951a854f0f1c276848d0aa20a9c08b96c0854f15442288a8f19da4af42b983f4808700bcb12855b008613dc128c55b2c4a1534086822307a60ef41c040d387fe03dc0078105051e034c117840304a20cd424882a70cb60f1a248d23509c6453a128cc1b04a2154491a42a7a2ce0a9c93344738bbe1e4c626440380de01b4aa1868109f248d48a785fb15450a9e2fd85511a1108beb12954281a70a3c1ff80f7001e041427684110aaa034c03782a7078d034e2088555051e0414069822f054f0a9c933923527ea154419a8c1a854f094419a93f52476459c2a88283177508be08284110aaa034c6a8810508221554117425196c2306c14182a681a70a3c97782512bde2fec19a80d327ea08be293822f13d5034e91d902b0aa22a3c67680d318dd094624887370806094430e82ab0be209b4239832f17f512465fd8cc701e911f691a84518aa22a3c687857919d910463818d0c87ff041400783fe845f08bc2a88cec87ff00bc1ff85271f2a1cb47c140eb8382)))) (q (q (ReplayFast.packedGroup 6 0x9243b7877300f6068c369802f0f7e197455e898d0a4e3e0c5af82cd1f25092614780a300861b4c1e3802f0f7e033c32e8abd061607141248b5f1f2634c43d58f9884931efc0e280410cba00bc55e82490da60bdc1e9859309ee09444f683a7090a081c6098c1b0ac229121d3c7bf038a068c1d383cb034611e41dc972d02fa1d3c81243d38a8e308a185c043019e197401787bf157a028c14782490b6a07143e4848508e22dcc18583d2851f033c1e3865d005e010c3df8abd0da6028c4f788c900f6130c23e85270f7e2d7c68e8cc10b26081c147447d81460f1c01780430f7e033c32e8abd27e616d423e879d0ece278223ec04301460922239c6d1084f01444f6874f23950e8e3a7850f19bd0aee15d96031a3a07fc58f42498da627ba0fcd2c109a24b1c95e948c819f010c06780a927aa1efc4da87a10a3e07e2100c6d100a211ca0fcd3d50ace010c05489b500f61dcca3587bf0da6130c66181f904022aa468f82490a3215f46704249a59615fc69740cf8a3e13e428f80430da600bc3df80cf0a322af42938f451f2a2d7c12484e309da01bc3df8abd09ee1044147c555051e1d3c5538cf90ac2343a147c47d24b509263a785fb1a55033e291828f00861b4c01787bf0a5a092460583350a4e35ac6b78f9109e2033c1d69135084e2d7c66f40cf98160cd401784f12672010c3df80cf0ede0e8a124c52300861b4c01785271ad635bc7c884f1049215ac89a84271f2a14247c14427834600bc278853d2672181455a93ed0f3208141038427008915ae01784f10a7a4ce46b78d6b00861efc7c185091f2a18143cc83a3893a0e8c7c94547890a1f2224ec1a30a7a1cd40178743157a13443ac860507aa134c38d8ab519aa1254215832e872b0e542b5849c84930a3c369807b066a09242618773185e581c600452d8a46149c5cb8f90849301ec19a8773185e30b42c98248819f29f460580cf19c1138e14184e3257a2f5a067c48f0916033c58345078f7e1e842c4805126ee27ba239c9ef0ee647fa05ac5d70e9e02d435743cb8f9630c215dcb2103fe347a0cfc50f2499061e36486db2499042e3618bf48087042c08280430152061ca35819f02b64f540cc8b390d120aec0a0851d0e163fec83d97c523010aee082810b008602a40c3946b033e4f540cc89c529ba26a428e82670d920aec02891ff0c9a454215dd0171fbe3fbc38c902e84fb188463f426780a2490a085c105008602a40c3946b033e056c0cc89c5167201ec085913922fe41e47fc8c1f2f85042e082804328d6067c03d80a90052021c16b818727aa06644e28b3929ba26a4248810b04ce453c8c98d3b2469099e1339253233a1c648ae4267824a074c36186210a1231fc11081f1876e44b20e9d1a100ba4272092d0251fba1c647f6410ba4ae40a485091a522ca0aec326405d816e3372021c105024a042ca6e81d3008603247b58f692a16177c3c786fb0b7e07c2021c68900ba012c0218da11f5a35e42ef878f0a5a09f42cd9657121a3c4429a8f2102ce50bc05b85f70c3226547a440438b16537402186c900a23e247c780d30f1e16fc287822f8b36371c66b40438b163ee47d880431f1a16fc2a8878f0db607c62a3859a83a7042c09281a180a25e72097c0511f19049608581051f263e647b294dd1f2a1b0c6b78f830a1218846fc8551116e243c56f8f5503c63d14141843f0bee08bc68582b31775042e2908105024a099c0858ff90192074c01185df0f1e14b4a31859b2cae01ec16b853520f205f4a1780b70c3244e41db95d901bd042e082812504ce537408592611c2a496c81185df0f1e14b42cd965700f614d40be909b285e02dc2fb8619132a457a085c105024a099c0f887e30146042c80a8e072476177c3c7852d0b3604bc03d853502fa4244a1780b70bee18644ca914e8217010405183cb0d86099c01794dd0aa214246fc88b1116e016442e890f15be11cc011810b1c4e469c0f18ab3117e459c03d8283076e05ec707410b8c42177c3c781a12cae507c0be859b1a162c440858b0888e740ac2ef878f0b3650bcb1284ed19a507c6017810529ba499c2ef878f0b3650bc27686191676028c21181f903e10f2e13394dd24da499471090290bbe1e3c296859b2cae01ec29a817d214250bc05b85f70c3226548b24267922e04aca3d85451362067430a827d01ea0f743a18e2708e60f2a092cb71020a00bca6e82670922049492f923324b61b0c31080a313d1049608294dd005e099c2488125014601044f5852524a61b0c2a886211a16140e084855b0a0e01c41ed8ac4892317bc2d6862c84cf0414a6e812b041a124492f923324b61b0c31080a321f24ecc15982671a151246082812b041a537409280a327660acc292925324621b0c153c6210aa2342a106d625286e0a9a0d0c09b066e09d468c8b4b0b52169c358891d28d901860d08060820b003c0828468825f062c0e08491025e0832234d1d900a24732082c105001e140c2bd85810a3e43742348eb3238a462c61c913902863fe2234d0dd28920a4ca6191c502b611a48eb458382e230f22c0c51f001e159a2bdc00f0a06147c04f92df0acf148c8e9452d89b21e4c3a281a30bbe2ad4051821283e3010421180752a124a9c6a583e503e2201a281c00f0a3e13e2125c02f122e2cfc2a28191017e092a26ec5df11d2) (q (ReplayFast.packedGroup 6 0x1040eb804527aa01ec06f91d70966476c5f98bdf238a47547b290790aa237e44588843280624b40dc8415183e2afcabc8275135206d489c40df80f6017402186f10bbe1bb43c79657014601149ea86b501be03ec3b285010412230409290912326405420d9238824b2304092812b24be496c129919e82570bcc051812b03321884110906d1bf222c445b8843121e500c0dc81450d59066685091a5083224b4424884510e22254b6982c0825749948d0841b213904967f6902904a6409206fc07b00ba010c37885df0dda1e3cb2b80a30082075c02293d5005e26a407280df24b6408c8af909b1f2605ec01182ed050602dc095807e81bf177c3c79657014601149ea802f0332230406f8125229e464c94b923883333e547cc8f831e1a3c7c7a28df902ce02dc1768283076e25c2092c5df0f1e595c0518045005e00f435a82f31182037c8488e07246a453c80a80b705060edc4c3887d033206e4a018849024a21120ccc34d01462afc19b834b06d24a54a1e412b906620bc092c8631076383206fc0a3008a24542ef878f2cae23041798501005e1ad40928551025601fc2a8882b105e22bc41d8df928ba2b2c00383b701ae31a42b980de8257140493290a122ca02dc14183b7130e2fac5bf88b10d2613ec27b8c6b0c761a0463841258f1e177c0519029204a3f746fc8621050622dc48788170cc61d2c35686ab066e1e9c55f880503d62cea072c041014600bc211807509e24a9c094853d080501162ef812b033a01140fc405d8082028c017804300ba02e628c961c80bb0104051802f00861bb434481d700ba05040728199092202e44e289a90a3a471c38591df1ff65c7c09241b5876e31b20ccc19901710396051804100861bb40eb91d323ae2f7c8e291db23aa16dc2a88df9116a238c2d781b9157e09d44ea405d8146010402186ed03ae00bc35a80e5167206644e287132b9212440da89a905ae1a4c2808c55027610e402e851d04ce01448a8923f1a764652092c3b70aa231b202ec07b03da017409281d3041a496c8af8719233d01768489193202a017491c41d3824a154410681d30c4208840f88c6c841b42848b288d72349075e017850281cb04fc072418180a23e12072c0430dda1ad403d80e5030206d4280820c836b0104051802f084601d499c84f101f64a9430a852f04dd060603d80e5030200bc02186ed0922075c4d48247049206d42929231077a494c92b862115c9091e7a28f991f2a3c347c88f831f260a0c21782468493028c0e08abf00861bb407281d7135200bc248807b05e6149491883bd24a6495c92885510c4231b45f782c71b1d075ea1b81d703c5039603d80430d6a43e4474850111e20394106c1ed0a4a08267cc8f951f06094c7aa41eda462494c92b8253233903960218d510cd609e487c85010dda083401786b500be08247cc8f951f223e0c7c98f450c4210fc2a885b705da30642fb8b0f19fa13dc0f680e48413010c376805f1aa219ac13c90f90a020834095802f0d6a0bcc292923124a6495c92885510c4210fc6fc8a8d183217dc45b88b509ee205c47180e50cc606e42bf85ae81cb3544095804101462afc13682c5176e006c072820a8173148405c40cd8a420332100d4dd0df107e62a2972e824b0494814418182b651ac0c041f58bf61daa0f0c7730eea478a0e2c3d12bca0f2420086ff0f7903461db817b01ad033e02880cd8a3e3e2a022c7f32b55010e02180cf0089010e068804529ba475c02187bf089a00bc06640d1808a0344067c0430f7e537422680a3005e1efc06793d5157a1484128414785da2e9209fc0511139034602280430f7e537422680d1027e03a403d84c30146010456989bc827f0114a6e80d1005e010c3df8abd089a028c02081c513c230344d0879b1726081c5db807081a3011402187bf29ba1134067c0a32686051a05ac2f3004605ec95d4045816a11a402293d5019d011602180450dba02d406780a9136a141a067c045016a1202022c043262202d401780430f7e011432e9263019b2af41474045816a03349ea8e1f1a8e00bc02187bf019e068c068813f0a324e5455a80452ad613c42c983d7099a127404692ff2e8904fe05a802f00861efc39f926281a302d491b80cd019e068c8b193d51c3e351c01780430f7e034428c8ab52ad613c410285932c4a497424e83de81a300bc3df9263157a0a0c284874f113e337a067c0b5019a4f547cb916305de010c2c48335098630040f082091846170492e40cd816a010c3df9255019e02a4a3589b50b121e843ba84c319864c6406640cf890e02d601780430f7e033c05a80a927aa34d40fc80d108e6159a068c0cf016a02a49ea80430f7e38943d0802f1a6a07e4a3586d301a227bc3b8820081a31b4c3df807b0ee6130c6978cc30e9e4c6492980cd8b9a347a05ac043059a1b4412483c7005e1efc067865d157a4fcc05a81a3019a1dbc2cf84270f7e07d4028838d2396223c3a78c972e622c7c5a6813f20ed033602186d1005e1efc32e8abd084e1efc02891cb0bae0e8c3a78d1d057601ac6978593154e5afc67c80d11fed02d6368842702821dcc36887bf00a23d8c8e585d7016a03343a782bb088630b46979337192d0b3601780430f7e033c32e8abd0492475c365828f8e9e028c4f6425180a227b43a78f888493147c02183c7019e) (ReplayFast.packedGroup 6 0x33c36486c116cd08be141830a8453019c06741f38f7e041209fc41902ce212a079c01f2716015a067c51f019d034e20c884a819f034c146805101a603cc06782fd2d6d033e06980f3006a033c76c86c906a23a4c09f8ed5055a0a0c28e8ed30ba62bbc96c8e5b1d8206041db82ed170a1a4c5a9413f81a603cc01a8ed9019e183428e8ed315de051c7608dbd1d46283476d40f39716034e067805101a603cc09f81f3249624f41b841f381a604fc07981f32b8e1624067805127e6184c0a1901d0fca466449e8063249e13042ec86c92dea5c0cb5841f3819e034c09f80f300a208da09fc0d3090103ce0288c4501a7033c0288351027e034c114803505fa174c577915901e6060490381f305020bb4117818725b20ab45c2869317c908be2e9901f28e6051c280919b02420864b18422981a604fc067822f006a0bf45778d6d045214440288351145a1b2449e8063058e10748a18bd122a50b1e028918917a2465a114c0cf05fa35b401a8aef00a20c5478495c5127a018c5d5822922a63f6c69c905a8453144c3648051058e047438382291042171c02c890d173e424a163c05120320b34803422f819e034c09f805106a200d417e94930c1a2bbc1178fdb228604846de915b127a175c26181330bce0a962738a6e845f1b24140955f1185051e18a8df081a701441528051028e034c2898ac281a7033c0a3813f26620da4028835101a62acc58e86f10a423e1c78e81011e16196c69c806281a704fc0a380cf06a24cc41568d6d0d92162c02885211e863dcc7c382ed17a22e2403180d30a3608ba0a3c0cf0d9204fc02883510c1a051c07d856f0a0226b42ea8dbd0a423dcc7c78f530bae555426183392b95051e306851100a224c43648051069a0a040288b7b1b7a14847b98f8f1f0e16fc0a3413f80a230fc09f80cf071a4cc4193944d0d920144307851d247a51cc30485010b7e46542948339118a220c48793e7248a28cca1382c700c50e3609f80cf0d92014401a851d22a20a0420e955f232a221c031436980a21b241a6c5211ea610747a1430b84320b644a142cd85da2f42163d1ff2dea465215dcbcd25a90a3e187957925f6527c5e28965096a35ea128c31f041a1e4437284d71aa508be2df8ba883db00dc97d8bc507860fea0f5c19529aa1a442cf40cf819e2bcc0f580cf03da014411782fd184d09262738b9d14e108be028803526b6473c03191372392171c11791cb0a2608a408e8ff70ba6309a117c051226e018c01a851f239a2bbc2e98df1028206047fb8133062a08ba0f6c0cf0a3a01448e341eb8e02033e067851d049209440f6805125b24f6c0318035071e3b040f5852b0ba618541e88e931cb60edc72d8ed50a362a0c099811f14ad07b62a781ec84a3033c128428d80a23b5a128c051171509260288ed2845f0edc0b885d9023e280452d894b032a165c0408a65146e116c2278a55260e294a067c0cf0a3a0284abb853b006a0e4c409831d0a3e1624117893d259a53540318051203a46648ab909704632e7ca298536845f204c29d831d0b120e4cabb924122da46b401f8d8d04620c5c8538de7206106061e885431c1503ce010801f1fcd030606093ec81cb0edc51b40cf8a3a14840c080cf01ca14ac03180511e863e3428885d9024603cc7c482298d8208a2079c52b00a23e34031890129261adc30686e313fa04cc7b980f31b7a3e3a079c6c5098a29144ac838714e10396117852b1e9e1a240728fab1a7a22e403c80f30a363ec499f828711463c5a079c3a50dc603cc7dc422f80a214ac7a182491f120a1c36085130a364cfc78581211f0e16fc1178f8f0e9e0944137c72b0ea909465d78a7f1336540a124c3a50dc63e3c0798f86848f154450f422f8f1e1b942ef822e845346ec38341818a420602106d4312b9e1e4424b41f98bbe1e3c0fc4209816e059c100c3b71a8507c62a28af083db01440f5c51f1dad075e387937083a708a416741b5a7fe56fc19b8415013600540ac41a1815a26d20ccc0390c360516278860d0a3503967c6943b249d037e1a28d5f002f005c04d40b980822d5421d807081530bcc17a8f9680bb088cabc802d08622dac30b828d293d011614185fb2d55010e021804501520174a6e865b0ddd017605494dd008a017420b80a929ba011402e8749040202a602280430de2196c054804500ba068429080a98152011402186f100ba196c4f540a980861bc4022805d0d6a02e47b28f950dda3e643c880df1f263d1428482830e3210fc0548f548173011402186f10172149432d91d28173011402186f10cb6037c05c93e081bf010c37680450c320c943d140b980861bc402286ed0f221ad4292925322ba495c14187190a1210fc8ce80a98bee2e4202ec0a91369011601780430146010405c805d27aa028c02186f10bbe0114376878f2cae037c0729513005e010409280a303ae4f542908f6f1ed63da4a8586210b7e33f2092c5ef0c662c2427b83eb2811039606f805d27aa039402893fc81cb037c02e80430de2177c376878f2cae028c02293d501ca1d9409285211f1a3c747858f530257059c20d412580a2037a072c5df0f1e595c051804527aa00bc4d480e500a214847c48f871e163d0c2df82ed05060edc5f68b810d2619ac27b8c7318ea1a0431d8c7881bf017402186f10bbe1bb43c796570146))) (q (ReplayFast.packedGroup 6 0x1932443c3df05060fea439c94f137215844db4867807215140c880bf08ea5cdc0a1871f81f21c7cb0441db942e2cf40ed8aae90cb106403d48598bc6255c422c5c30b9e16a2411c949010228d240bc52707a5202e357852f051a108c03d8ad909f120262e185db0b4913f62a884fc8b0f008400f8f0289fb13f445a88cf0b0d201e365849689cb047c1db80e500d61392400d48f00351fc629385f08faf1f5ca6e830b045e11f23f2c87311a11f862eb85270ca11f76292868a8faf537427f4177820216ba0b1c16302ee193a3e8c58b0a4a1eba39ac7350ca91f3e29185d68dbb05bc36e47cd80f61b24a9e47cb82de1cb23e2c5010a2a51cc2d747bd877e12ca39cd46707a21ce462a47b98c42142458247af878e1a2a3d6c57d06aa138a3d4cacb1aaa10e23d3c3771aaa10ea3cfc035062a051c2a582ad17c91e76291860e8f2f1ad4988800e8f23148c23447818a46184205cc48301710a6ea6e829a808b0bc4022443f8a1210fa3a1c01f241d0c0e0bf8302872b14041ca437b86f62f620a3c1471c590d0e960874284cf1e2c133400f86a2003a113c22706850a6e3f1829a8ee34c2c2cd425b84b650fc12f476b8a4617fa3b3c8091aee202a3afc63d0df633ac2f095988eb3143c3abc5250ca11d56292874b8a4e16ea3a4c525058d0c1e380830700f51d16291868a8e874c14b1f80f48e7f149c2ff4737804a54fa068c02501a11cd629386108e67062c59d81bf02f60edc574874f074e23bc2d2472f8a4e175a1fac3f51bf11cb629385d48e57130417683668b1f065403d858f07a21ccc39c96b28e4f048c08f856e8e43047c2c7470b816e03ca263c509098d078628581e081cb047c072470985020c2a054cd3d117201e4451405180a202a2222c051088904460288110877b01441de470780a223c2380c051160118e602886388a8301442a0454b80a2152a37fc05112291bf602887808df701445af46f980a2228236fc05127251b760288da68db701444b746d780a22f2236ac0511b591b4602896928d930144b4c46c580a25812360c0512d1d1aee02896948d630144b3f46af80a249a2356c05124c91aae0288d4c8d43014470f469180a2384a03dc05100f51a360288f988d1701447cb468180a2443a33bc0511b7d19ae0288dc28cab0144720465180a23cc2327c0511e3d19360288f548c7b01447cd463b80a24092317c0511c4518ae0288e168c3b01446e2461780a2498a308c0511dc5183e02891628bff014491b45fb80a2468a2f8c05124b91766028926a8baf014488645d580a2409a2e9c05123b5173602891d28b8f01446f645bf80a23e422ddc05124a916ce0288e108b5f014492945ad80a249622d4c05124a1169e0288f928b4b0144930459f80a244222c0c0511dbd15fe0288fec8afb0144811457b80a240a22b9c051204115be0288e5c8ad70144786456780a240aa2a7c0511f99151e0288ff88a5f014492f452d80a23b92294c05124ad1486028926c8a3f01448ea451d80a24372289c0512139144602891108a1f0144883450780a23ef2281c05120d913ee028909e89f3014485044f580a24172271c0512135135e028909889a3014485144cd80a239ba259c051212112760289078892f01448eb448780a23b82240c05124b511f6028910a88f30144933447380a2386a238c0511d4911ae028917e889f01448ce444380a2464a21dc051233d10e602891a0886f01448d3442780a2433a211c0512349106e0289238882f0144919440380a24052200c0511da10fee028914e87bf014491a43d380a23e0a1e5c05124610f0e02891c48773014470343a780a248ea1d2c0511db90e8e0288ee6871f0144741438d80a23aca1bbc05122bd0dc6028913886d301448b3434d80a23a52185c05121790b36028912c858f01448ae42b780a23f7214ec0511e890a36028916484cb01447b2423780a23e52114c0511add07a63d587d083c300fc543419f824208220c3c051008643720a0c86314b904be3a787ab164d033ebe384a880d305040f080c880c706542cf40518a4207a406794dd045201a4132802f025e0bf457780cf0086018c0289207239e067c9269159030e130417685d9050610da0f4c06900a20dda034c05100d10336a3383d10a86550a034c0cf04ca0334a6e8229008608dc03180690ba651ec99f8501020224c438085d90a52231444185211f1213d47b94069819a08a411b8265051a01a407d82fd0a02033c02180630bb214a446388592a2614847858c431ee501a611480cd04ca07a414680cf046e537438989310a42033c02180631ec63e240348f731f0e0a0c16641e9819e099406694dd045207a414689a90086018c11b802f0bb20274a2495c901720adc349869713ea0504901829d22850ade11480cd019e537434482650b16550c2cc85950d32269c4f189bb0de20fcc22b87bf158e0504901829d845e4622146c505019e00bc57794dd03d2148458e80cf0086018c7b18f8900d23c2c78e82b71f0d07a62908f431ec63e241178f52819b033c13282290086018c066851f239a17640f4846a819b08a413280cf019a0a3428f91cd24960a748ab428d819e010c14941f383e6179a133c197085a1262132c51d04ce14741328051019e537403391c7247e14847c2809d25aa1c4c8a8822f232908de36486bb239a) (q (ReplayFast.packedGroup 6 0x8dc361822909820a6c1e9829d0a121884176828306de21ec43f8881115e233442a946d0cc615b40f34119813a5724a2485e3017226ea077c07b006613040bc85cf0a4a03bc296868d1bd6048c4299323113e1ab4a39860d0836140430d803f0a6a262c6c88c9d051903be03d803302f2173c292803902fe096407784710232121ca39860d0c360cec1a6944d064e527219dc2191aaa1bdc43783a311b2237a08cc6c3045e5bcc1a683ab099903be03d831512ca0aec1a682ed080203bc243851b0c66513a077c315023251cc306861b1bae03bc37095450bd2308212cc07b0b9e37ac0918851109e214c46a886b115e4c8c44f833b05ae0bb40438259112210ba19dc12300f637ac4299323113e213c457885711062144435885d11aa13042e7833b04b3126ca2683270c3203eca1b80ef0a0259dc12c449b898205e43d494730c1a140430d80570a6a0a046c8877511be0da219dd2a9062a224419d842f87f634f41bb433b85020914004819e84bb0a0401f8244833f0084140823f11f20dba0bfc07b098205e42e78655016237ac0918a7710a2214c46a9323113e237c11b40338066153c29c85250ca21a040bf809d0b3e178c2db85dd04ba272a0bfc07b033e153c0bf8539071e048400f85dd0a1600fc0f093d908fa20840a38427067206120cfc2db05da109c15d830a80671494328868100661a0438987d7084d00ce1c7859f0bba00fc2858d490c3a34f407888b90a2201e44c5830b0c3250dc27f944d064e180c01941778242153a0b6c16d033e05dc69485be82ef010c1d281770ae60f2c61c85a882ef1d2c02183a50b9a1a44294805b058e0a041e584a5287205dc410840710d63554227419f82da067c29285231a521a2a0cfc16d0a4a067c49d80430caa15ac199c3d3057330e42d3419f833e24ec114805a833f24ec13280430caa1a3414e8281033e15ac15c864d1aaa21b49918332857324ec2b582b90c9e0d543d288250667228c1e9419f9276010c32a8265053a1a340cf864d04f700e414082d900423554436885f1eea17dc27985012646262c01f83d2833f24ec021865504ca0a7414082290d1a0c4c2038965046e0ab428a83d30a3618ccace416d808601ec0b6819f04f616ec29485cd074a0bd429385bf26660c5c04f92c925ba135c2b9830d02b602dc1e5844f16060ce42d79735117509ee450852504f61e4403d85230baa1a2c999809f259213ec18680b719ba17ea13dc3170fa1067e03d819f0eaa09ec02185bf0b7623242e683a5058e15cc1de9333013e00d496e828109ae0f2c0ad88a3016e381213dc79100f6010c3a280350f021e7414085230baa17fc21788211145067e3aa83170f5d05b603d8043033e509c13d868d1b8216fc32a822904ca05b42b58701024214e400f80fb006e1404326833905b60f4c01f818510424f620c2c05910d60cea0b6d42704ca08a402186551b821a3430c80fb286e00dc280864d06720f4cb1a81850c9e298c0b6886d0c7a225461a849a830b07040c283330b4d16ce1448625000a250a13dd42700f6010c29285290b9a0e9417985b30ae61c040908a67105e4c8c41d80fb286e140413d45b380f60bcc34885b3284e00dc22783cb0dae1c1c0e081850b520cce20a8d3d2ef60cca36bca6711ae20aa312c3390d860a241b5894310fe00249924307905e0826991883b1a81067e03d8043033e14b42e98529051a0bb414085250d1a4ccc18b809f09f215ec05b83b706aa20fc41b8863252208f4ac485f70fd2108a0cfc07b0e92067c163829d06e24ccc18b809f09ea0adc05b8cdd006a4aa4166419f80f6010c10485bf0b9a0e941e59333062e0a04285803f09ae067c2b9420980f6010c31282090caa0e342b7933305da0edc26680b719ba1e7c238420980f600841839333013e00d496486d725520b5c10487ad0966141c24e850b007e048414088691aa91eb699984190a6e212c43688b910760d542018d3d0f590826221857f08d6140c285803f02420a04104430784ca15ac1e98281024214e44518839060d189602183170caa09941e9802105020c5c01f850b0b4e189469e48df8c1a1b8430d94cb011d237614080212646217cb1d898a8e931d2402185250b9a0e941e582812872207c46bc8af1a7a16a22a4c0670a550a3e18682251e120a3a079d36f02b64d7c30993550a024d3429a827901e50a3e099872714890896376935f0c265c520f6c01f286e14d407d850101b203cc41f827910e252a44bb4033806615240778224806f50dc30c803b0fda0c3c111825b006e07b4023828e91a3148c26b48cf80f606dc2608967275e25021c0c2f50701201e403810491971e8427380c9173a4e9a17dc07b05f60bd41b848079186201a464c5cd05e20b1a463c1711215126e6ff95670c3e126a399c18b0e662cec55e48c5876e31ea056c0ad0342539c03d891b0bf5024604885cc91871ad436981049183148c22748bf856e1dde61c83fa8e171dcc3bb85ac82d304840b4870a917720dc9aa88b78a6a1d0a385c5390e1522d62938654915b010c1c648a7808616021e0c19b0781076e13085d6839f073c4fc81db155916462e7853902e6208441288d500b221542c880db08ae4ef20eec5250a51076e08b81dd03b5228629186ae913f14549e1489d8aaa0424bbe40458d9e0112445c2f705be) (ReplayFast.packedGroup 6 0xca446d8c3302b6135c05b8127089e05a416c82c7286e14d4a4487a5104a042a0b4c529089e0ce42b981ed058e1b04140886d07964c8c4514127908a0c0a019c7c50ae6007c2e68123098205c4019844f0a820ce42d985af0c1a31541e585351232061441040bf8b9a0e940158529017e16ec35e81272b4e5c44227841d058d049e01583a5017e049cade818d2011049e2dd85cd00f60bd428784c10a521af41d2812309ae5bcc2278127058e08941868a45276a3002093c02105020dbc43f9323021502fe2e6850f024614a422e807b09821f14019844f079602fc0c685a9289a462c16340bf88ba01ec28784d72d5e16a2019c2bb062a0b1c176828100ae2084413885d1106067c1b382150b1900ae2df874b006601042df802b0ae6008c287811f0dba173429480bf29ba00bc1e585af092214240938169089e0b74a52807e82d316bc29483cb0c42143c2148d8f296e16a2093c6c30c4201ec0db84c112d62c6c50787b907222bf205fc50f0ae6047c2df86dd0a5206bca6e802f079604942d786210f72017e4b5806b141d00ce287802b0ae6047c099827a805716fc3a5812700660104570802b017e16fc28785cd0d2214a4a6e85af04e6017c03d805b031e53f416385e3108a25e414183cb0c422efa02fc52929ba16bc361804115c2085428786bb05e6017c22792af26c25bd202fd4dd0b5e14a402f82c7079616a401283f4824f17342df80b10e9616fc1d2801d0a1e1a44294810b104220b4435811900f6016c16385e3108a0bbc6aa89930626113a08cc2f319b1042e48c83ca806716fc3a580330a1e16fc26b815f29ba16bc1e580ef9b3616a2019c50f0b7e135c0af85cd0a5202c41d2812300661d2c1d285bf0b9a1a4402d82c7252e0bbc140844f0626101c0934033816201ec0d984c112824ed44b3400182da00043c8816d0066000408587cf0b9e03bc04e944905264b2424786ed0f2e178c1bf8104821700cc000810b02d2148c2e781330c2217540b987dd02322084412805910aa0d549de929909f612fc0dc81930bc6073a08cc5d5003e0462085c0010066042c48987d082d300043e7410b800200cc3e780ef2b4e0694ada810a82771af420e410b91421e04291860f0bfe17ec010874d1aa903be3e8800180660004085825d01dd042e000851d0216151c29c8033071a03bc01a8c33093a210428f410b800200cc22e80ef8a4a0992000c03301de042c2e785250276097401794dd0ad61a341e98491046e047c31086c30a1205a4326833915be249c4848001000e01645d34169846e1fb41898965053a178c1418a99254a2efa09dc03301de042c2e783030e4e04cc29285e304f60ca409d833b0c321e8a09dc32925921c9c2f185cf02662904a3881930d1210f431b860d28e628cc54b8c550a0204ec67796250f6e2a245508169045a180447688f511ee225c49c8875060208d4527835706a617ac54d8a290aae2a6211ad5fb01260dec5348a1714de128ca76841f0b5613243d94169872e05a41a688bf06ed05a616c823508e205a428143978ade100c15b918b0af90c0e39381330fda178c13d83030c1a0cee2a582ad14510c0e189947107ee5694212869f0f1211ec04b82d084f702c442c425d8652572212cc443252e0fea0b1c2590a05042e07780330a9e14943288329006a5724619838f095204841aa87a5104a227c23e94730bba1404a8b40ef80661174077810b29ba14943468229046e016c14e8163045e19320b1c45d29ba08dc1cb83d30c9e058c6cd85a684b34a5c27a410b81de00cc22e85250d1a08a432a805b02460a7413d864d080e0f4c150823681df00cc22e8756806700cc3c880330a4a01ec08587cf0b9e13043a28259013a00a4077425980f61c9c29186110baa007c2c88119923217fa085c0330a4a01ec01c87cf0b9e13043a2810b013a03bea24829325921bb405c85e301de32da085c07b00661f3c08588a10a4618442ff85fb05b637ac428885310d64c8c4be410b8a4a00cc3e7874502160c3444892c8821701ec3c081231bd6214c99185230c1e09742ff40ef8216359435740338a4a01ec01985d304ca147407785470232027496a851f06e20f0c1818837115e0a4c6fc8496823300cc28e80ef0a8e047c03d838d003e0f0c2c8891881df149401982650a3a01ec077809d0e264b54ade851f08d60dc4597849c81df00cc2928265071a0f0c07783711bea13fa077c51d2316147a019c52500f600cc2e784c101de096408c809d2b9200a4389882925aa02e42f182930e72124462c8cb5054a0edc146884d07f50a962bd82b7080618ec38c857e823301ec26081790b9e1a340db856b0a72047c1528cef29ba18b411b83d30d86188408c42a5940e2b5c57b425981de00cc19d85cf00f613040998727054a05e412c83ab064e03eca1b851b0a6a12ac3b78d90854b17a415243ab8b9e01ec0bc84c103ce214c991885100b209641d594730c1a140462a8535085e15bc181834c885f015c6a08281056d0eae03d86390a960ab450c89fb073e251219dc07b02f21c9c12c8133062a1c9ca388609028e152c156851b0537111451142598162233a0bfc4810a265edc1ef411996362bf46e78b1281df01ec01984c102f2173c29280ef0056046434694dd046e1b0c0bf864d2dea21ec45783d31bf2169a0bfc68d29ba))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc36c8d1d198233e4a0f8bdb1a1e158455343118db21b2c2344303848219440be854e84830904327815d0ad509060be815f0a0d079601784f10a32019c2ad81e504821d442ce859b03524a2c3c9879b26161bac131c7c902e5090655e87930b3507962ad83110007027403380430bce1e4c94e802f09e2146413f8263000619442ee847d06f614fc18180670086167c1af854f004601fc41588af1bf21a02001c02f09e2146403380430bce1e4c94e809d04fe098c035806d0f7e16d4aa185f706b20d9c1c28173286e0e440dd81e510a2213c4218893292e5ce40058003000e100c1fd888704810e46080857c870b047c5cc81e70b4e21444168527033e17c4a1b837686cf019c02185e70f7e138c25985130aa20d7c283811f14da289c3ff8283020a03a427a435f80ce010c2f387bf0352040457c87ff02090d6603380430bce1e4c181c15b0b4109fe0338265093a061c0af833a84c700bc278806b00da019c02185e70f7e10f428c85012a8603fc3fc95e70e520414074953b0eb6073c1ec834f06060a9408f82630d9a0d64528426386ba0d9450d40ff80da019c021836706be03fc5a38579168103fe1fc84a103aa132c07f86770cd6177423e88ab106a098c13f86230c622ee21afc06d00d60d54513836506be5b021b3c06d00d6019c021836706f60e145128359012e292a1c2c56d03aa2d0a1bdc5dd0aa2167a1b3c3550ac2157c5178365154e0d7e34986ec86ab0d541b385610abe28bc1af8a4686cf0d9c2b68c1506be2ed21b3ca2506be28f21aac35506ce15e45d9835f181d0d9e5de835f18390d56513835f147d0c4603380430bce1e4c94e87bf0ab600bc27885192a86010455f85a102e6056c0d4831100e24a2cbba813508260d3c189833b06a60d541b3855f13020d7c4c84367931e0d7c4bf4355930a0d7c4cc4353936e26fc2af89b88677019c24e851f030e125c6cd83c286234bbc0378311139227642bc895486230c444e7856d12a50c462b0855f12b50b16033960d0e0a2afc162834e8607019c02181870603109c2ee847d06161c6434042ff84ca132431e42bb8c7e59120abc15710da2254157d4dd092e0f0c6fc851e82af2a741328b1d08d60b8c10c8025030e594c29a81970582105428f94a702ae151c059816f29ba0f0c24b8df9023e4854458429389f200342594285880600342bd427b8cda106a139c59f0cda14ba12ec3a30dc2121a128caa90f822a9a0e4c3950392334a11ccccd0472337c2bc8a7c847315d42bb8aa6846b0a0c21f422585ba17f456f41e98b9207a2106c4c90b921b4c65b406980d2232a0f6c2810e55074e36396a6839f0c4caed41b7850611f20dac1d30e3506ce18585dd077e11f20cdc19b09e906bea6487b50709069617982e708d5067e012961e83371ef42894193a86e0d320a4c5c90291063e17c8737251e29220b9c6ed020903be35c93e6815b58dc3074091808614b202dc07b0bf60bfc326403390761d0a000c00106a2019c0568529074a00ccabb844f0796003401f93330122135c16383170ae6379c694807a806714a42df80330e960f2c0068afb0382019c1d280df089e16a469e88b110d6152416382e3036900ce03383a50b7e007426b80330ae605f43a580b700ce0e9409083cb15f600fc0068239089e152416382a11bce38042d7807b10421b8c26a831f2eb2228a019c5bf0e960f2c03383a50a1600342df86910066113c077831f050a016c5e985af0a360b1c2d68ceb13b503be26b83cb0b7e019c1d2807b0e0e0b9c20c85a9017f171469e403380661c1c05f40ad800203bc40980ad266605ca0c6c6af001a17fa056c00101de063405681cd0b7902b600080ef031a204c03380f30726148c30884fb0baa17fc307803f01590636409920b02e71dac00688a082db1944345866d0d1903be00080ef0a4a05a6346800d07a5049e033852d001a1002079c681001a1772041c59f0a5e020c20b40ef81de019c292856b0caa0f4c3be85a681df1f4429280ef0336135405382850d1a0c7c12885a7041a36943af40ef91d201ec38385250b4e02fc326864f08321a34033865507a603c469e863d11721b9442587db005502fe01c80a700ce0e6406f89010dca111428d941f19d64d0c2f084f113ce29e2019c31f09aa029c0338399281e357c4b297930dc60064009950307820aba015c2e705c20a72000c16d000214a42e6850f005600cc04e8029017e512414992c9079612442d780b90a1203bc03d832907ee16ec263844e81df173429485af0d8618842608221197e113c38986ec817f00ac019809d0a1e512414995bd0796056c2d780ef09ad00ce015850f0b9a14a41d28123017e04cc01985bb0d7a049c079844f05be0ce420e82c72b6a56dc04b882281e714a42dd8573074a048c18895a509ae02dc0b488c901e616bca6383ca82d314a42e685bb0d7a0e945228225058e0f2c140850b1432551451d41278a5217342dd86bd074a15cc00f850f024601ec26082f502e2049c22783392e1a10741ff887d058e16bc9d08184824f15cc287807b02e216ec2e682f50a521af41d28123024e05a4112830d148905a603d85730a1e0b1c39c83bd01ca0e7c4a541278b9a143c03d84c1074a280c9b78951058e042e14089fa80670e9405f8573003e17342878123005614a401a803300f6) (q (ReplayFast.packedGroup 6 0x5ac207fc7a70a5d03363638de480ef0bac235407184ca222c345406f805e53c439485f300ed01b6001800080d701ac51f8c1d0af2303a035c06b147a15b460a406b8ac2157c5234003805e550c278851900da000c55e806b286e0f6c033804307ce13a437887bb0bce098a035c3db00ce010c1f384e9005e2af42fb80670de2010c3dd85e70f920e9c23c80c90b4a0da4121852080071efc03683eb07ce0f6c01784f10a32550c033804300de05cca1b878f0c0e0aac2d08071019a01ac115810f021a2dac55f809d000606b2066c3db2a8606a4630958080d71efc01784f10a32019c03781730e26010caa1806d286e0f6c1f582ab0f1e18542d080710eb60f9c2fb92ff019a01ec27081ad038e2dacb5a8abf042a0b2403580ff029a0424081414d84ca0dc40c7854682131304084814b85da0bcc14e410998062ff42bc8a3881ff01ec0338043078617741fd840305da1392066c7bf005e13c428c806700de05cc38980432a8601b4a1b83db07d60aac3c783ef0fc61684038815b0b6a594c18981cf04fe03fc16882cf0d6a10ac00c94c90a66153408480cd0bba105c1fd84b308060bbc35940cdaca650dc033802f09e21464aa1806d07d618c428085f700860334081c47d05fe167a066c0cd295a13e4289823509e90336240852f07220ddc310811f05de290a038c3ef0fc61e3c1f583e707b600bc03396eb0e26025c04c94b512661c1497f8103058a0b2c34e86530ffe124a037c7bf005e13c428c806700e101b601784f10a32019c036806f0f7e01c68a2817280df00bc2788519157a019c378806d00de156c1eb80430ee21d4403581351b5607c43e4859d0a220e9c23c84d10b4a056c6cd406d80ce010c2f3806d005e13c428c954300de0f5c03387bf0f26133c03884bd096e0534066817281ff19441e982370b4e366c32740cd87ae50dc08086932ea501c62ad806d0f264a7403784cf0f7e119c21e85b507ae0f9401784f10a32550c0338043008205cc13f94370c2a0404155875b060604d403880ff09d60d7c443837b0aa20d9c1c2857c80db01bc1eb83e5005e13c428c954300ce010c03d80cd0296156c0ea8173286e1854155875b00da12fc0d781cb0d2612d455f806b06aa061c12a83c2835f1e3c1f487e32a8618542d083d7005e13c428c875b100606bc25d85cb28b62afc04e81ac80db0f5c01784f10a32550c0a580cd00ce05cc30a875b07d21f8c1f2943705561e3c318806d03ca36ac25784ad0fd6027434e876d0656532455882d483cb0d4c0f284ea80db00bc2788519019a052c0ea83d72a86019c0b986150eb60f94a1b82ab0ffe13ac03681e5910e0f0a0eac14b019a01ec01784f10a32550c1eb8067096212f425b814d02e6072e3f98c6106b10536082878f0c2a1d6c401414b80ce010c2f3406f805e13c428c80670086079403787bf09ce1bf43788abd089a32942f3806700861efc27386fd198215c465b40cd80ce010c386406f83ca01ec017954300ce010c020824100de156c0e5824b2ac2052c0ea94370f1e03342d0814d06b21a7404a80b90cbd0d6634987ff08810756033802f09e214640b9414b8082530c01795430fc6166c2ce87850f1a1e3c0a58d930e361a840bfc527045101be12081e5005e13c42ad817f06b201ec03383c300861774260802f09e214641ef9543286e1e3c30a841b110e0fec36182ed0b42056c0ea8abf072a4d9c03785f309d50e56033804100e209b45db887283ab019c1e1809d06de0f4c43e882d033d05fe2ad824103ca00bc27885192a8617dc033804302fe07541ca825580f6156c28c850100ce010c02084c1092e147cbdb8551093a530c12582650d92151c08f839f1412165c549845b08ae28fc52c825501990e7e035806f2ebe5dd44ec89810c6219244ea41d580f600bc2788067073e130428f85c30aa22d140ea89d100d62a221cfc02f09e21464aa185f700ce010c1ca417f805e13c428c95430bee019c021817f072b061c23e859f02e60bfea1b86810616090e361823482ff01ec01784f10a321404aa187e300ce010c02082ff06b250dc3c78b6900da0d4c60293670ffa13843f5840900e2168404e815b02fe0e542a8851f0a5e0ddc3618242872b5ecc310839508a214ba1cac6410c8a2ef20bfd4370d5a05fc24b8acb046e558494b94c9299e10e21a9c07b0b420d4c2a88cab19520e543f392ef19622e6c35186450d590e5665788032862321c1af844b01ce315a1a9c51f090214bc3618621197d01b6a1b802f09e2146403387ff0ff20d4c55f806d00d613ac1af85510a3e1204141837686bf32b45368579193d0d4e04b835286b31464033817285ff019c021835905fe170c240835f0e521d6c1ec863119461884297435f8ea201ac1a94359a6ce1384206875085ff3284653855f0ac232e4afa8a6e84830794033804309ce1bf428883a70ab6179c2d285c31079079601784f10a32019c02181e504820bfc37883592ca604121acc1e500ce010c0e542ff8f264a740e5424188ce00bc278851900ce1efc55e82ff089a0d64120874f092d0906033802f09e214643df86f108ce010c3a786ad08fa149c30b9653286e04045598acb04824a5c21c4359805e13c428c87bf157a019c3788cf900ce1efc378941f1a1e158433042ff80ce1efc37880430df6194413282370bb6) (ReplayFast.packedGroup 6 0xcb43448001267214f46e0822900ce009403d81cd27da03040ad830304ce10b419796a516de024c9c840c19b8200040229339045201b429e93ed008200bc024822d065a0004012807b0f160114024856b023e01b42d385c307a658942a882770c9e065c2168155141207bc24a4077817601dc23440bb85ee0b742fd405d81fe147a024c04500da15140004045808a0124012807b00022c9439a40458092184445a8001004a01ec02283a30f260172022c1cd00020124022854502661c9c1c686110f7e1b4c2ed86ef039a179c54d405d800201142a287270a6a009403d8035142611c4ae3834d0b02170c02e88770a0216041c684010a5a15446aa87e50b0901760248001004a01ec0d581cd074604142c080450a8a04cc393853d006a284c23892dd2b8e0e34355829709da01749f684012c4a2cb429685510ffe0ce45368a09149a07440498a1480bb0ab42a5829a808b009403d8001035601143c985a0808b02ec266805d02ba15bc0248001004a01ec0d5838d0c220e8c26485a118aa00040d594712b8e0d3401a86ab052e1dbc3c5848b008a03e4060848680bb02ec266805d0b0102ee0e6802500f600040d59471071a4a7423a8793091612142b781330746132406a405d839a0124a7f8c55004a01ec00081ab28e20e34308813d0376017405d95270b460e8c3798485041902ee1c694ff18aa000401a8a1308e2571c1a680b5090e08bc29640b58ce207ca02ec0490c220e340878c550bee0004012807b006a284c23881ab2b8e0d34178856f0d62009c4249291120e218c438884f01ee3dd49ff85b52cd10126000802500f61e6c024805d0356168202ec001004a01ec3cd8049253a13340e681af071a1954058815f00ba11c41898581037602d41a682ef12c254540d4856e816b0004012807b035e0e3402486550f364a74266815f00ba1fb4238405d8a5a4a5c0c94049804a01ec0d7804900022dec238838d0a5a1e6c34c89ad0b020d3411780cd04b90126000802500f607342008581020213b43068727026658942228722804b0734093801b000200941a6838d00920bf4a3d86550ade05d408685808093006c1c684c10a5a00941a6803b039a184417a86bd00ba4d5427b86ed0bee012443e89030d1e1dcc0b94049890e0e3429686bd05ea00ec00093f32e1a0e042388279009202c4186936f26c63c242ae4049890e14b402486331d9e100202ec01b071a14b430886bd05ea1304012834d0002073429a85450e4e15bc0b8805d051e11c405a887d2e1902d619c886b11c2061202ec7350037009421e806d00ce010400081410292036c00d8051053e1514016817500ba04b4396405d8bb605ca016c68b046e1b3c0e686ed0d1a05cc2d387bf0bce07a200dc1411152006c0a780db098205240208067087a0a7c01681750176042402e80b50c76043424041098c12042205dc1750af6043429740b58d860ce405a8253080501760ba857f021a10ea016c041087a019c14f82290d1a08dc1e981e30d861884110864c8037053c06d84c1029200b4b4b804100ce10f40e682d701720bcc1119579211e4bec2b582290d1a006c25a82370176025c0b883d31812017431081ad15f9053e2a2806c81b701b42a280670a8e019c21e80db0a3e019c2e9806d0a6a010414f80fb092e0f0c280811f0b86091c6fc40db81b60526033806d039a2b6ca619449013a4b5436f85950b3208cc19d80670dda04143cb85db06fd0506033837102820b340a494c309ea0a34b5783768293019c1b8814900d90506033837100da05040a4c29d02ea151415b810d06ed050603381cd15b6530c38982b709ea0a341bb8149046605ca06dc067191e099205cc1a504ca0b6c3264025800207340e5806d00ce009456d94c3289200a404e8599010e02e421e822d00da2e340e680db0cbd03962e1857c81b7010406d8abf096a12e206dc433029e0b2400d402580da1514033822d087a039419a802504ca07942e98837115e0aba012c22d00ce10f4072833500da063c29a802502e20edc013811f01b61e9441d883110a601fc24685a6804b019c0c7856b0af615f40ba802500fe20ac45784031bf2537431d40e581ca10f4116806d171a019c0c7814103a90796036853500ce07942a3414182ea10f41168b8d0282151c28f83b70b862b242ca8bec828300940ba853500fe20bc418883b10aa05040f2c11f0f05050626081750afa170c224969b0a0e06e41699431080658942a884530b2a2b42072c067031e10f4116806d171a0cac0ea852701ca05d429a94dd03ca151c23583b7023e4d4c06d85f7028220fa0f2c43d045a2e3419581d5004a05d40c7853500fe20cc417935310c620ec2fb8cf30549039621e81cd0baa039423441d5831e10f40e6856b04ca03961db80e509822b5c5f341cb839a049c0e541cf85c20864013843d039a1f34419882f106221c441d885505825f3c2c18415016606e432981548397072c116843d039a0e342c088670e4e04cc2b7858f02e2043432a41cb899a16042e184012f6e15442808277267e15ba0d7c1cd024d063e21e89dd05da09920c3c83b01a1053616e85b2800f0edc0b8802705da0a0408e800701b608ec3d28009104a013a003c11d10c2218c3d288272f9e001c122410f8d12230a086c2f30b8604b2084d2fb061e025c4b041038bb6))) (q (ReplayFast.packedGroup 6 0x1b0c5c24145827a19520a0c1c92c4a08e209ec001127a04d6016838e825b20bc991938e824f087c9e9411f86e20a7456584a5051901de9aa811a80e301dc038410d8f7e11343788b60821705ec474856681770e8c01680430a21024e0dd82ba811310640bd8db080c7290451f8565148d01261128009124d005ebb482d52676005a021c0670085011600385250c79009645380670b01006e384851c800f000449e801b000e530c04486950d26018c5c392d8800f000417e80010216024c2cc81a7102603fc21e8181000e1c4c18a8147055a152c28d844516fa2d642308bb0800f03fc21e80010126069c0c0810b0a6a006c35a893d102602ec012804b026601240228007019f03642a340bb8002024c0d3893d01fe153c18580cf084d006e000893d102603fc05d8093021616640868327062a047c025801b024d047e00080bb0126043419383150216166449e8813023e049e28e808f0601047e40980010176024c0d3810b0b320434193831501fe24f408f8133087a060429a8049000e011208fc547011e0a92003c025000e08c4235410d800202ec08580930b321a72085c03518aa01b40a24093806a5124049814518a9024ea24944d000224f407f843d0a8a2e340998093071e153c1858121076e231c5004093a892000449e8545026603fc21e944d171a14d401a964b25ba204c01280930e4e1b7c024805f0216011205dc001127a00d440980ff087a30eca61819501125354099964b166e02ec3068b510d3236f429880950f0e164c61b930b0dfa055421a83d72eae1f2453d851102e2159a05dc00129860654a2688130a960ab461d80ff087a239c49e8133011204f42c5851b088a4b6434b80ba821300941c740ff806a01ec1949537000103e61dc85c708e65cac31740db83661a0206cc2b70afe10742bd40c18a3a0e3428f89ff078502ee55c8bb114462df43938182813311f428e972b0bb9014e010803f09824e140294097812600b4025813302e2048c21e84c1140625444fd8281003e00b41fd89ff06ed024e016804b026610f42a3837102e21ce4aa9405f805a012c099843d2b0a332c02f84c10a8e1c841b8405f805a012c0918a0302e20e5a007c43d171a1a2404e80a105f6003c02f8171071e167c037cc390bb9003e21e8b8d0d12027409980a105f6153c2b7854702460a04260806f0102024c27389510f7e28744fd846314621fd40074093887a2e345018a5502f2118c1de8a730b260394537406f9432332c51c405f813a04cc050843d076e017c1c7851d0502048450e8a01070628da02fc3b7005a048c4699552809300b427a85070a0604741db800705c228dc190849c808b00b415b884106ed00b6016804900be1f2c02f802d01260004037809700921cb4022806d0a6a009403d811f00460264419882f10620304438883b10aa197406c80b30f62054c0dc8c3d01fd0266011802500f601fc04c80ba8183047c033883110aa55940b9405f805a024c000806f00920114012807b29ba2c74060816f00bd03062bd863b0afe08bc28282b680bf01bc000802500f617b42da8b1d008a5374049802d00da14d408f802300be1ab421182dd00fe14bc417841b11661424a83405f808a047ca6e80970092073402f874707de0f741dc8473026a1884507405f808a047c012807b00de000458e85ed0f36024c036853d005e025cb35802d009201040e685e700be13b430c94c9065a10b46ad87eb0929017e011804529ba009403d879b00da00bc29a804126721a7c4d682d704b201fc06d882f00be20eca478b0881270114000806f00ce00b4012807b0ba6024c0ab850506e1026621495c101322dba049c067191d01be0228067005a01f4024806d0a6a0734181806f093a151c05b811f0046036441b92912c8a147a037c02d0092024c000804501f24ce40338049005a025c060811f00da14f43f1802f039a01f418185350082009403d879b29ba03ec03785ef065a042408685090cae2814bba92a4821b008c2898acb291237ec0cf41098772106c12c94c9062610ac24c40f9808a012401680970182047c0368001005e073403e83030082009403d851909da024c0928b7b00be03e420d89ad04b103e6012807b01b613e43568d9b0a5d036e5bd8621087226b494b8aca8183073403e83030a0e030428c863b01b6100a060c57b039a01f418193390a4e1754a6e85ef0c761ee42014097808a01b404b84ed012e009403d8001032e056c02280490a320304201863b0a0e036e6cd857c818300b4022804902b6009403d8001032e025c28c80c100da166429a811f0046024c06d94890f4a20c403f82d70d3d036e5bd819702b613e44d68162818301f413f4097808a4ce4022806d009200b40ad802500f600040cb859501261664033807d0082073401780fb29ba181c037827f2c4a29e4bba92a7012e0304559831305a21bc4a18846f1009030637f806d0a6a010415286f9023e01fc417822b10762002049c5270baa13ec2ff885b0be100b6022802500f60004233868d008a019c132800100da009403d80930a3213b411b83d3005a26b45bd829d0e321932049c0450d1a019c13293390bee024c34594dd01f608dc14e83d30d860a0c21f85a68127011403382650d12024c14e865d0059024e344804500ce09940168045008200bc0368049045a) (q (ReplayFast.packedGroup 6 0x254061c0ef0056019c00b93330b4e18f411b83d3093e1a3204ac07d01de00ac00081970186070407686e9022a025408485e70b82080c35686810e9e03f41a18d1c81db030c0e08a810001030e000819702a6030c059802b2d4a1054bae80ed01de019c00b8159014e1354490974f066e04dc202840f2bf21ba4b9d839d05ae064a0acc02b0bce17b40ac41099ace1abc35f861681df000408481c1014e25ec474972d2a0224840c580110032030c1a4818501de0a64b9d93550c26096c38b94e318a6082a077c1a50212248419b950101662db447493330056019c00b8191007e06a431e868d0d1619342b5829d0b4e03bc7008908835306940c2810912420d2419b9501018602cc015972d082a2db40e080a712f60d440328067002e064c16b86c509b61a841f841a5830a042449083492e5a18342e84193803a064401f85270bf6183c10c8815057d064620d83a7082e110c2ff83fb01de2444b65418582124ccc0c8818507a50646084892106ea0de4a8080190022029c0e0818b06fa082c061806711d204dc20282570dc602ccb96841516da4ccc00b803f030a1a2c32685870bf20a720c2c1091242540400880a70382062c1be820b0186083c03388e9026e0f741a88065018a5cb40bb818392420dd41bc95010032004405381c103160df410580c300ce23a409b840504ae104c08b802b2e5a223c5b6968d0da20a2a0bbc5930ed24fb427b4109800204243718158821304bc07980010056019c00b85e70106064c057810908ca05b20acc18d2966060a097c02b025e148208ac02b0a220454290413d97d204f467487c719c904f63e187d319cd04be00683a6822b19b42ec410981e600ac1d380af025d00ae0158000808f1c9c0bb402b808e0694033801710ce04cc08a813d0dca042401585952d022e34041828500f61c843bb413da966019c08a81a5002e05b404a8465025f09ec0c6402b808e211c00386e52ca6042403d812f00561b44326412f8f1e16840ad9653008e1b940848007108e06940b4807b00ce219c08a8727034a005c00e8a67105e4c8c48c8083050a110c0e783fa822b06940794047834a03cc0d28193008e596404a80670b86219c07ec067002e048c0b68133025e04f204ac2730be1011e0d48095008e065c03d8067034a064409981a90326005c07e81590a6203cc04181230b862a242a8841b0cda0634372878f0a561a7454f814f070e270a07ed43100ce005c2ad80f30106048c2e18a17154216ac5444047832e01ec03381a5032204cc0c9801706a203f41ed83e7008e071c0618115030a50c407980830aaa048c2e187030e2253bc50b8aa115320f3421a81bd0e7a296c1a288470742293c09e86a904d20ecc19f41a9834a019c00b80f30106048c2e1895710ce04ca0d2c0a70382137c000818b0bbe083a0c9c0a12aee2c940f5418f8a4e06320c2c1c72d69060e293816c83030ee4006862e82f31d9cba0875282c7142c0b141758a1a247a0b8c26f19cd058e01f855109fa2a3c3e38a9482bb57a4458415792b2253c1b28944828f591c533405b80b601ea09ec54f0baa19b42bd405b85ce016a09ac9e512be164c1d68207135d04be0b78a0a82271b4cb504017802e184409e88b4802f005c09a41098c4e2fda073cc0117c612bc98e8b9480931b0c19c86210091005e09e80e700021954296807b0226177c3c79657099a005c2388109071a0224970856e802f005c1a682970d5600da089c017069a0a5c35580bb022600dc23841138a5a00943d580e700f604f432a800105ce04241c686c72bc224244358a6329e616c42664109802e14ac1a640e78002068c59d8001002e0d3419281a30f3602ecae780e901ce0e34a1280a709aa1f644d740e786a2005c1a6832500021e6c6db869e802f04bc1c6802d071e009429682970d5604f432a8001021208b4a49860d0ade051c37080bb0f5603342e0847116f601ec0bd83b70986055c07380172e024c6463e401798b2317c0ff94312bfe1eec1eb801681cf08b40848001005a0e3c09e86550a5a04bca49856f028e1b8401280bb0f5618341c680cd08e22dec03d817b076e130c0ab8113171a377c1e483d101ce0f6c38184010ab215441af4157a926239c576970115b9051e3069493004a051c0a4c79b011d051e116807b0d3205ec1db878f2616029405d8145815e1eac2cb8aec825f00b41c7800102121b8c1cc84712926183435b856f00f65f1c266972d124212d42e84109821204f400086550d5600b414b807b071e04042b7812f02fa0704a80818900220314a6493ea825f00b41c7810900f600042968487025e0c7c189838d045e11c2097c0250f36068c32d85a10176573cb1f812e821304242968001028a10f411681470292177c3c781f90dca595c2b7838d055a152c26683b7011211c40a7852d090e10043108b8304ea18b431983e503ad053e70181c48293051c08480250a5a121c0a282f90de202ec3d5814908e20c2411384010fbe18cc3108c2a829304242438001028a10f41168de90ade5f1c2669501031600444738732828f04242968001090e051421e822d028e02ec35f8de90e9e15bc0bd83b7029211c4be389a3099905261cc8d97055a152c5eb4147821214b40008487087a08b42ef878f03f2595c2b784cd076e5f1c2388399285e0e34156854b28ce) (ReplayFast.packedGroup 6 0x5d60068d1a820b00340824171801a11320b6c00d0a9505ae00686fc81c300340704169801a2212065c00d019505660068b9282a700345bb4145801a4a9209fc00d15a904f600686d4819300340644137801a5baa097c00d2b9902c600680b0825b0034234411b801a1bc208ac00d0ba5042e00685cc821300342a34107801a1bb2081c00d0ddd03f6006851e81e7003428e40ed801a0d3a06fc00d0939034e00684e681a3003424b40c3801a0cc205fc00d0655029e0068334814300341974095801a0f0a049c00d0555020e00682b080fb00341544079801a0ab203bc00d06e1019e006826480cb008443e887f10ba539202ac28928ee2042026c95b12ae15944aa402b8f860942006c04d000201f43cd807b0f1e4c2c02a86e300ee0194006802b292602942dc806709f213d428384d1076e0512033c04d000201f43c780550dc601e41cc806500ce005c04980830886108c078843681270134000807d0f1e01dc0328067002e0a341fd80f106d1020e006802b009a000403e879b00f60154a4985b900ee1b8c03c83990da20194033801708325f1c05f840280fb013402a86e3011d01e602680550dc601dc0328001001a01f401580672d021b6c04a80f30126524c1cb405580ca01e403b804d000200340158067002e146c02a828d01be0fec99f80a71a7a03c415b88b106d205f442188470dca24b4166821310c90156033851b00024cfc0328079009a0004033801700aa18ec35683df016e00fc69e80f1116211e47008847087101560328067002e0a1c02a841b015215ea02ac06500f20134000800d00ce005c02a82850806029c69e82a101e222e408b8567108e1b94bca857f0426056c17180d300f50156033851b088a01e4032804d0002005c09082a100aa110c446884728620e9c3d5874f02e10156006802b02fa013400082e32f8e015403d80f303460c7c567407980ee00040158067002e13e428984f50a3612cc99f82a10242141a032c04d0002019c03b80651bd215f203bc5490099019601584e3016e0134033801702420004006837700ee120403286b710da061c03d407786ee019c00b81210a5e0a8420b4065809a1b8c01584e300021adc48087db00f610ec29b8376809b0034293804c80ab019c00b8515001a0b8c143812d14cd01362f886af009a00340158067002e17fc0008d3d01e222c445c85d900b221ac03c80550dce146c30b933f0baa05f405b81210e860a8403b4055800206342ef84df00ce005c2ff850b007e029c350835100ca020c02a920d07360b5c19b834506920d1c2fd817927fe0af40e1860f042a084401d810680ab029c0338017001a007402a4083814e01340068067002e146c109933f0b1217540b580b702421d0c06880778a6a183c02dc03b00ed013601584fa808b2bd43238db5163d0036022808300b6003402d8083008a013406181a100f50136041805b127a55dc050802b00ce005c4688d2925be4b6c026807a80b7016c03380170d1a169c07682370dce18f407883d281db01143468083053a1a2c033801705860f4a041c08300f600ac02283930c9e1a2c033801727d2193429185bf07a603b40a1856a81db169c20c82e902ce02fa041c39307a601141c9868b078e011402d83930d1a020c2d380a70d6a019c00b80ed26960cdc0ba82370dce03be078863c81db0a6432d86e8810701141c9816c80b7016c0509213008a016c041802b006a4d6ca94807b01862344022805b010600d49ad952900f6030cabb80a100ce005c96d804d8a46113c163804d0ae5030eabb802b00ce005c27d85fb0c1e013418b85d481070284909800d831a020cabb80a1005603cc964831d00f6202c00680c281bf0a3400683fa8187177422184b315b20fea04ac02b0525016e0b483d300ce005c285803f008a1a2c114835100ca029c2d38d3d117201e402d864d068a4fa43468001053a03c401082c30c7a08dc26f85df0736015613c82a30522015499d938880b70f4c03380170b4e34f4458885d117200fc022868b078e016c2b580390a8a245c0ce81430bee0a74010821905ca34fc40c405b808a1a2c1e98067002e169c69e88b900f222c4015864f014e00fc05b88a31c0209e414e973b00f60ba409f40458002001c1e9805b00ce005c00383d3007e00ac327804507325a04326807b012a18f4a328b3b0636067414e8de70ad502562d380f10d19016e00385a70d1a019c00b86e50dc618f424f8236808b001c0b4402b81fa030c47480fd0382029c04a807b01de00ac033805b01be0114490972d2a02062c29595ff2c2e004447384450a362af40c1869d027a0dcc08589f6808b016c01580ed008a16b2076c0ef00ce005c0ee852520d616a424f83ca80b71d5407e81c1005603bc37480a712f603b404a807b00ce005c490972d2a02062c5b681bf066e0d24aff84152c2e0044059805b088a146c55e84352602064c09e829508f2042c32c40fd81fa03b40c7816c81fb03f400080ed012a01ec03380170a56258c079812f02d20a1426286d119b220c442a810281fb03b40b4818f000206041a280ef06a201940338d5f111a0c2400984310e6206d429e811a81db025403d802b000e0284999853b063252ccade87390f42179418280ed0e1631ec29183bc81db176430785bb0baa1dd4462409581da0254495816881db)))) (q (q (ReplayFast.packedGroup 6 0xc8c6008a45027f04fc205804a825f005436981cd005a000c041815e81cf01c40e6812f00a600b400a8437017a061c08185210d7a0ce40738081064601ec0698ba0830f061c00a4053805a00540e684c902d610dc02995b5030f0da409d852080a706ac029412f830e005409784c900a504be0e692c925ba04bc0c5c02d039a000c0418123129d061e0e692c925ba04bc0168003035601ec0418123027b0054260894e80e301c400a8187002a01c42fd813d05b616240c4d5c70001061e17a82f105be01ec16695c7118106160588133805a1942076c3d907ae03b2098c6bd06720b7c1b6404b809604c2058c04b0161020e025813280fb012c0414079809601f2039c04b00f1005e039801680eb01d400b4183878a005a0c0c519002d04a60948016805f00bc00b40298052005a051c0a3002d027604e80168083010400b4039809600e209ac7bf02690196140806481b3000c06c417f84b200520bbc3010029033e00180ce82eb000c152414f80061f32052c0a5029d05c61ff801480db0b64515402b8ede00aa02dc06d00b505b63d3801482c31ea400a415f839a06020a6c24d0029039600180e48297053400a4143910e0052021c04309b904e6003817481c3001c070406780ce005202ac055002904b60a58014822b000c181411191160052087c7970029014602880148217000c2dc41098df20052080c4a5002903f600186c880e701040394075808201d207bc10f002903d60e0818881e71efc0b840ef80061bfa071c0030c75037e00185d481b7000c2bf40d1800615f2064c0030af50306001856a817b000c2b340b58006153a04bc0030805025600182b680ef0a2400a40478006012c0234069805a175a01cc01f00fe20bc991820900ae14d401c4015802a03cc07e81830006042461c8094807350dc0b6401580060424016801f009607340604003800600541e988a5000600541e9806929261cfa00ac317000602542ee802d0096001c2ff8077088600540a18917267e0fec2fb85010502008401c97b480ef000c00385ff2b4e508c00185dd012a01ec260802d009601a40a18917267e15140d38c3b07f619e4259828102c22adc6ce80db2ddd01ae35a81850c2e1ad40c5810480d30004034818f005901a600185dd00860cf2033c53f0ca1005600380148073218c09181b0802b000c2ff9423000702f401c8067000e04b404b8015000600b4025833d00d601ec05e803900ce0054003812d000601dc064816b01a601a448b933f1876069c33880df02c22bfc35c811480d3042c2f4806880ef00e405e8067000e04b403b80978a46042a03bc7bf017a00e40338007122e4cfc338810480d702f401c8067002a000c016804b2e2201dc01080c0807300e40004055830e1d0430740538a4616b201cc039002a000c01680bd0096245c99f854500a602c4035829d05020154a4986710cf21a2c087898280ab08dc04b868c80a70054001802d0096050c02a80d100a6001c99f8917002a000c01682cd16062b2c05a8d9c80ab034402981a70a8a3c2461d8007267e140448b85f7002a000c016830d2b4e183c27a807b0d7a13040b08055159619c457f8d9d0b42036e3fb80d281a3014c00a8003005a012c0a1828c80a73c2416b933f0a02245c2fb8015000600b401f80210502262c410885d1eea014c2118053034e151400a8003005a0a0448b85f71e120b5c99f8501007e262c410885d047a0ec407a8117004208fc10d82171eea207c45788dd10a621fc61d804b2b4e01ec26081ed2ace2f7431488fb10f20d0425381df02c213e2029cf0905ae245c2fb8015000600b40108281267e140401f898b104221747ba881f115e237443f8905034e1514b95956701a2569c03d81ed0d4a014a068c0070bf610e435e80b501ed02f600080d1002a000c016803f267e140405e828105de2e3c293880d00f6057c23a810109f502f600a8003017a034401680db104220b408c852700f6040430740db802a000c016801d1231034605e8015000600b403b85250a4e042c0968115077e524c06840bd800201ae00a8003005a012c0a140158002005402181428063010c00b85a701de1a3200ac0010062036c0bf806b267e00e40ce80430a36227400a406b875e0ea4a964015a67e245c33a86050d12151401c8031033a010c2d092e128b605dc3cc80a7030e1c7c00a8019017a01ac07181390221036e000804301b637a430740db8a8a010c0cc933f0a02010c00b803f025a145c2f840978a1a019c361947500a9000e0018651012e005c0c892b5122e149c2eb860d01b506460018651032251ec397419180061d6204bc0030ca201b42a292b48007000c00b8adb0001000e07980070bae000c21382df009600fc04b8917267e17dc28081430616006c0108f75253e262a0c7d33f031b012c28d4097800e076a001c0070bae098407981a7267e1514001936f0a02005c185803f1316207c457945d0b3d0196178806506dd00360068096821f0034087405d801a017207cc00d01f1039e00680e6819f003406740b5801a02d200dc00d003502660068098823f003408f40b9801a02e2086c00d0219017e006805e81830034060418b801a0c42038c00d00e105ce006817280d300340344187801a0bea0c2c00d100d02460068090830700344564181801a09220bcc00d12f1) (q (ReplayFast.packedGroup 6 0x1024029404f839a00b400180830246005400380b100f645144ab853525e2170c07289550b4e05bc2b183070231002e01581cd002a01ec2608007001600b200fc02b039a005403d84c1000e007c016402b80ca00ac00a800700f601f42cf802b80f6000c00380610026013c07d869928ce1834037847d046e038c56585df02f60edc23c92bd08b21654015406f8006004c02780fb0d32181c306946700f6018403780890bbe4af4316864280df03ec001800700261a64306806f0c0e00540398041005e4d24278853d274a4bbc34e80bf0126103c00b814101461b0c3404093812605e41f5826d04d6305c063406f87ba0fb40498b74809f01bc03080a90006019403d80130c3213b4a33802b002a11f405a8681061602241db86c30cce31fc31085dc805700542ef804f01e6130c062802b076e02e4071402b98ce316c6408c83015e081c2bc802a818b03cc56580b98e9e26cc66040af98b62ccc642408981120052054c06500f60054af3806f0c324bbc95e85df011311f405a868106161b0c141815080df004c34c40658026023a030c013011e01940098015000e01ec05780610c7a1a3406086512cae193c09580b702ce19344cf8699053a17dc4ca853522890186057807b000e0194009806f0d32166c29a801505e6000c2fb86190c0e13b42f7962500c22cb40ad8089015202e461480910d0102e600a85dd07f6595c4ca80b7096502a604b8c290191022600a8a670a2a053441788dd012901862a1864b274a0f543ad806080cb004c0018015000e01ec23e80af0d5a08dc071965708f2144c0448439133e1a640528acb076e02bc23c8065228a14f42aa83df0a16154405189a480cb451429e84ed0aaa2cd41ef401380261e3c00a800700f60194b0380d3004201bc057807d8b4e0344012848105e601f2037c06f00f501963c787870026001c0328021264201ec00a80a9015e130c05c802d004a167a05cc0150a5e0344363812114e102a63c7804e80cb01ecb01806500df02ec31e8153015101963db87c880271e3c009804f8b4a02ec05e8c39074d004e032804f0b261e3c03792fb000e005403d85e7025a004c306869700e635b408640138f1e1e1c27784f7031a004400980212a020b54a6d92ac80df01943c3878f0f6e165c2c987950006001c03d80b9286e0f4405f806f2c0e2f5401080f3088d01be00a807b098601bc6038be1159a3004353817b019101963ca878f07c6165c2c98003002a01ec261943707a2179c06280210fde362495680d507b60344064855b00c903160039437025a03cc062802f004a024427b87ab0d2e30c2062c0f32c0604b400a80731ada043422f8bd7158258640fb86fb02aa042a027c78f0f0e005403d84c3005a01043db804f01460094048809b03ee074a054c4790c7a02f403ec17b0299014e136807c80430084029860d005e13ca029c02100a618343434053804203ec30684ef0d321a0c2c9827100f20f6c20792f114f10086010807b0302001c00a85010c1a1a1413c805305e6027c06880970aa2049a04fc17b0242051a029c0c10b4e02a41e940218cca36f4010866f0a0218d402983e50f75014e03d8007002a1d1c30f92890c6a0f840ac8053011a1f243c387950b2e1c6c1ad806f01fa042c062950080df01ec00a84c30d1a074c2d3405380f618f405e80bb02a6014a010c6650c3e140434d942f05ae001c03d80210c7a02f405d8053813e0e9a010c665285e1c3c3db866f0e2a1a6434d82d7000e0084027807b002a187c28084c303021554029806f01a2169c20b809f82f60574ab3406f815e17042c9820700ca032420d812102c5019600a87ab0d8e33ec55585611a25014e00a87c90b2654d42758281051a074c1bb404f802a034c0b5859f0d02074c288402180f600540e6802d0982007e069800b8162062a004c02926b500160048005002a002c00f84270616008404e813b0d010086002800b003e00240708260803f027c09c400b806a001400a8001127a571c05a84270d0201ec2cf812b09525354037809c8013001400a85fb01be175c6949333127a01ec27d85bb016e33743574005800a00b406f85ff187217c2002c02d02460014016804f01b5001600f8053005a0054038800500120084005802c801300b400280090017106c61c852e801300b413c8005006a005435e80cf0a0200242a98821104e016443588831b965bd4005821500f60c8cada825702b60872004c01500124abc95b887b00c9033e3df935f02e50196b7a818900f50016016801501921af4010807701c64d7c0008501012e571c01f807b2dea21f443f886b2646372c00293ac80430ce435e836b10fa21fc4359323279e372a00fc02d002a01c4032801f0042036c09d80c880430084016804f888630e421d4021805a01c4032801f0042005409d804f104221ac20d8c3900b9013e016804f007e106a00fc02d002a0b3414680950d7a0ce400f836b10fa21fc4359323279a372a032c02d002a0a0404a805787f630e41bb4053806a00b400a807100a6039c369812f02be033c02b8281059a0a34098887d10fe21ac9918dcb0012154c28583fa80af00b400a86d3019e007c089887d10fe21ac991804f00ae002428084f30bee019416692af0519057e091802c825f039c0388053005a040c09180150da600b40e68003025e) (ReplayFast.packedGroup 6 0x28c00484f109e601d400b853d25e64bbc33381290026007400c805100f6007c30b85ff054e024200fc01502220bdc17882290c160a7200ec40f049e05140bc80a1069603ac06340199816306c2b48c2c8027001c08340118016028c0048007002a0604001802509e213ccb1b8075002e14f433983cf250a004c05685ff0d160bbc2a8810f0021004e0c0800b2c6e0054004801305ee0bc414e4013801603dc29e9285030258dc01280090022154440b4011800e002c082802501221eac2e087bf001233fc60d8d1303f6164c1039745014d002e003800b000a0042005c00700160046099852700d1002e0038003013a00a44b68087010a535416b830d02b60054034802d00f60c2c05a84a9076e009c39c80b70016045c06b883f10c607d423e818110ee0e2c03a400b80d2005401686810d7a005c0c181810566177423e810704f9001e00880070026007c00e800b007a000c05880470106006407c80210192038c03b8515128a052c039803701b5008600f80070026005400e80190022011c010816f00460bbc0c680fb023e0fea011c14d0072142c1ef402181321a0200cc01f000e004400180830016011c05886e10bce255c404859f0b821442008c01f0016008437080110192034405e80f1012d00460058021003e001c0098015003a00f4090803100465404b968011003202cc015803f0a1630e49ec852f1042183402c886b101e13cc27b86690cfe14d42fa80dd274a10c40b6402b80165cb4a18950100320044370803d082e106c1d3860d0f56170427984f7026a19a42fa93a50f0e03d4b2b81fd00f608142618a748047001c009801d02fa010c25980230c1a02dc03f802b105e14d40194043800e004c0be803f0a1630e49ec84e31042183405b8059116e00aa018c3b9187218aa015c007002650dc277802b0a022dec03d82f3013e0a0402b402b803a042403f8833105621c4457805d1a7a05fc20d40218042007c01580e318720f7a015c00b02361e3c2ef9657003e00540038013031a03ec01580c91872106a015c5150202066c04b83fb02ca048417780388043007c068852f0902078420b401f803e002c04880250006028c020802f0042046c2ef8043024a00c42a880450eca00ac4ea86211596038c2ef8003000e004c0be8969034601ec05283b713490116020801f0146009400580910042046c0218031002a001c009804501de05d4084817d00fe20cc4158871115e37e40b040458016007c012804101460244010811b008600c42a8802f0006049400a94372c4a196c4ea807b0c42038c21c812b0a2500c600a80070026002c01e86b50772025c259817d006200dc30c8443135a04ac03d4031812e00541fd814305de067ca8a88330372220ca00809a80470054003801305e60b74177807b088602ac1fd401f805a177430e800b0d0200540038013007a008423e801f0a1200dc0248426804300bc306818109e5007e18585dd000e004c05a802300161a0400a86b508fa05dc141859f1bf210fc45885f7105a2dec0a74013803e004c005811b02661e3c2ef9657004200aeb12914480430f4c11b868d026600942a886210146000c020802f024a275200fc3d30026002c37080310265004e1e982b90181002e005843d01fe2acc3cd801500260084015801f0a2202ec05e8521086e05bc16e9297008a0da43618d5d08f1007e0058ab30042005400f80b5019200b4363804b01b1007e0058ab3087a03fc0098021002a000c00f8427084600b4264811d0d8e02c44de813f12b1007e0058ab3087a03fc00980210056005416e801f0d0200b4264816f023a299c418885503ce1724297401f802a002c559843d01fe004c010802b05ba1b1c00f80450059007e010801f009703a40054045802a0ce4001843d01fe02c420e899d132e03b409b832500960764185402b802a000c31e868d0182194409981850c9a1b1c19c811d133a2564076813700950086009800b087a03fc559802101d2013a010c02b002600540058ab3004202ec05e8521086e11e419c82dd0d8605c2010c01300425c0400581a30f3600ac269875d008a03a400a8ab32bae11b4b96817d02e9013e00a863d0b4e1a3432680cd05390086010802b8292002a010c02b0016004c00a843d01fe2acc3cd95d70d320c9495e85f7011a008405d402b8016068c00980030f36223cae787bb092a0c9434c83d725fd008631e8521086e0da46b680ef00d9004e005865b0056004c005843d01fe194405a802300ce2acc21380e900420c2a009c01300162acc00a802d087a03fc05880030316048c041804f12b20c941b189468057004c005843d01fe2acc40e802b005a02c4027c015005a000c0c581230106055c4ac835d129203b413680788057002c40e801f803e0c2a010c681002a0ce49ff886d10be17dc30681b71ee9004e00584d90026007c074830a803f1a040058ab3084e00543cd822f011e11f2009c00b09b210f407f802d0162133c3df801500062acc3cd86890b16048c041895d12b21bd449a892f124a24e400f85ed022a2504241894706ae0d84009401f8ffa1fac4ad895f07fa4a1c009c94501962522005c6890b16004c01581cd0006001c01680b1003e1efc00581690246020c4ae8959009e1ff43f5802112b6257c38e87610ef224d4497892512721cec94389451292))) (q (ReplayFast.packedGroup 4 0x3e0088005000e1f84006c009000a003406080d108ca025a006c009002200140018083008e02c44a0816f066500160048011008e001c0018083002a001401a8a1300f6004c39c8019002e003c00e82810036003404a400f8022001c00b92dd002600d40028a1300f6000c004805f00e6175c185800f29fe19e462a401d80f6001c50e89fb08aa118c5108a3101a60e243df8104803300d40458017832a056c0088007006a0014509801300aa000c39c807b0012020c00a8017008e0074260801902d2156a00bc013002200240018083032a056c0038035000a284c02a80030e7201ec00a8009008e00742608019021e005c08187fb0ffe01340408062803b011c05a84a90bba006c18580b7007e142c100401994722954040813d016a0edc185401780f6005408287bf0986034c5384013800e00d4002830d1122021a008c93d000e004c00880de802700240038333002630e43f84013800e1cfa008c5270181002e33e8072801300bc0088007020e002c00484f72c4a0044003806b020a1efc55e87bf004a028c0208091002654e4aff809a80271eac6d18d130aa20f7a004c00900160044003806b09da016c6c184110aaa041c0b980130f7e2af2009c7bf004a02443db87ab1a62344c2af8cfa8013002c008800700d6009400180412692) (q (ReplayFast.packedGroup 3 0x25144a7894908120d2c03c400f800e251c0388015001200ec111800f12b20d841b18357128a253c4a4847f0812097c3098052801f00ec00381070c2658dc33f934e8017002400280110162011c0038003010600542c5800f001608b400980c3087a123c2418477091225744a7894d12961c943b183b5103624dc3bd877f0f7e1b4c08189588027004400380150012000c0418047000a02c4007800b0076088c0878959020e4d54b1b88bd0b2a19ec026400b8012001c2c580a7014210f4247848308ee122415a895d129e25344a587250ec60fcc21088991136222449b83bb0ef61dfc14086d30faa25144ac800b12b5) (ReplayFast.packedGroup 2 0x80110012000c0418047000a02c4005894700ce003400280070012004405880470006020c005894700a201ec00a800f00262514140829d05ee183a009c009000a004405880470006020c00a800b128e001c038805100f6003c009895900e619fc339867d09de14f42ca855514f1004e1b0836306ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39938 : (runProg 6 (evenMask 217) (s39938,get4 s39938 0) p39938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h71 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3311,Z7235,(R u1 Z3 1)⟩,⟨Z819,Z4908,(R (R Z7700 u99 99) u111 111),Z819⟩,⟨(R u91 Z1421 91),Z5460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2564 u34 34),Z6522,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨Z287,Z3548,Z7340,Z287⟩,⟨Z1001,Z5021,(R (R Z7846 u111 111) u119 119),Z1001⟩,⟨Z1539,Z5647,Z1539,Z1539⟩,⟨Z2693,(R Z6784 u99 99),Z2693,Z2693⟩⟩,⟨⟨(R u27 Z528 27),Z3799,(R Z7458 u99 99),(R u27 Z528 27)⟩,⟨Z1120,Z5145,Z1120,Z1120⟩,⟨Z1818,Z5820,Z1818,Z1818⟩,⟨(R u121 Z2932 121),Z6902,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z691,(R Z4791 u8 8),Z7572,Z691⟩,⟨Z1238,Z5345,Z1238,Z1238⟩,⟨(R u44 Z2243 44),Z6092,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3184,Z6991,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z7266 u104 104),(R u1 Z38 1)⟩,⟨(R u65 Z859 65),Z4941,(R Z7723 u111 111),(R u65 Z859 65)⟩,⟨Z1469,Z5488,Z1469,Z1469⟩,⟨Z2600,(R (R Z6622 u104 104) u119 119),Z2600,Z2600⟩⟩,⟨⟨(R u71 Z382 71),Z3601,(R (R Z7375 u104 104) u119 119),(R u71 Z382 71)⟩,⟨Z1032,Z5041,Z1032,Z1032⟩,⟨(R u27 Z1559 27),Z5718,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2805 u102 102),Z6807,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u44 Z580 44),Z3858,Z7483,(R u44 Z580 44)⟩,⟨Z1137,Z5188,Z1137,Z1137⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5849,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u57 Z2950 57),(R Z6927 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z712,(R Z4827 u8 8),(R Z7608 u104 104),Z712⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5369,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z6226 u119 119),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3208,Z7024,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R Z7292 u119 119),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z4959,(R Z7784 u99 99),Z907⟩,⟨Z1502,Z5535,Z1502,Z1502⟩,⟨Z2652,(R Z6723 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R Z7406 u111 111),(R u65 Z441 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5084,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1620,Z5747,Z1620,Z1620⟩,⟨Z2865,(R Z6830 u99 99),Z2865,Z2865⟩⟩,⟨⟨Z630,(R Z4733 u8 8),(R Z7510 u119 119),Z630⟩,⟨(R Z1174 u7 7),Z5277,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u98 Z2152 98),Z5974,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6947,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4857 u8 8),Z7640,(R u71 Z752 71)⟩,⟨Z1345,Z5399,Z1345,Z1345⟩,⟨(R u44 Z2441 44),(R Z6318 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3265,(R Z7183 u111 111),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z178,Z3493,Z7316,Z178⟩,⟨Z935,Z4987,(R (R Z7811 u104 104) u111 111),Z935⟩,⟨Z1518,Z5609,Z1518,Z1518⟩,⟨Z2670,Z6760,Z2670,Z2670⟩⟩,⟨⟨Z485,Z3753,(R Z7429 u111 111),Z485⟩,⟨Z1100,Z5119,Z1100,Z1100⟩,⟨Z1653,Z5784,Z1653,Z1653⟩,⟨Z2896,(R Z6859 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z674,(R Z4753 u8 8),(R Z7542 u104 104),Z674⟩,⟨Z1214,Z5323,Z1214,Z1214⟩,⟨(R u44 Z2227 44),Z6054,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z3106 57),Z6971,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4886 u8 8),Z7674,(R Z799 u8 8)⟩,⟨(R u91 Z1384 91),Z5420,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z6420 u104 104),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,⟨Z3284,(R Z7210 u111 111),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3315,(R Z7240 u104 104),(R u1 Z10 1)⟩,⟨Z823,Z4913,(R Z7704 u99 99),Z823⟩,⟨(R u91 Z1425 91),Z5468,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2574,(R Z6578 u99 99),Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3566,Z7347,(R (R Z297 u69 69) u102 102)⟩,⟨Z1008,Z5029,Z1008,Z1008⟩,⟨Z1543,Z5656,Z1543,Z1543⟩,⟨Z2753,Z6790,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z548 91),Z3820,(R (R Z7463 u104 104) u111 111),(R u91 Z548 91)⟩,⟨Z1125,Z5154,Z1125,Z1125⟩,⟨(R u44 Z1826 44),Z5824,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2936 121),Z6906,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z700,(R Z4800 u8 8),(R Z7579 u99 99),Z700⟩,⟨Z1242,Z5350,Z1242,Z1242⟩,⟨(R u44 Z2249 44),Z6100,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3193,(R Z7005 u99 99),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R (R Z7270 u104 104) u119 119),(R u65 Z62 65)⟩,⟨(R u65 Z875 65),Z4945,Z7727,(R u65 Z875 65)⟩,⟨Z1481,Z5499,Z1481,Z1481⟩,⟨Z2616,Z6662,Z2616,Z2616⟩⟩,⟨⟨Z390,Z3613,(R Z7386 u119 119),Z390⟩,⟨Z1036,Z5052,Z1036,Z1036⟩,⟨(R u27 Z1571 27),Z5727,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,(R Z6813 u111 111),Z2824,Z2824⟩⟩,⟨⟨Z596,Z3863,(R Z7488 u119 119),Z596⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨(R (R Z2036 u8 8) u39 39),Z5854,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2974 121),Z6933,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z716,(R Z4833 u8 8),(R Z7618 u111 111),Z716⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5375,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2392,Z6246,Z2392,Z2392⟩,⟨Z3214,(R Z7028 u111 111),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3447,(R Z7299 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4966,(R (R Z7788 u99 99) u111 111),Z916⟩,⟨Z1506,Z5577,Z1506,Z1506⟩,⟨Z2656,Z6728,Z2656,Z2656⟩⟩,⟨⟨Z459,Z3725,Z7411,Z459⟩,⟨Z1073,Z5089,Z1073,Z1073⟩,⟨Z1626,Z5751,Z1626,Z1626⟩,⟨Z2869,Z6835,Z2869,Z2869⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4737 u8 8),(R Z7517 u111 111),(R (R Z643 u5 5) u45 45)⟩,⟨(R u71 Z1182 71),Z5294,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u98 Z2163 98),(R Z5994 u99 99),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6954 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4868 u8 8),(R (R Z7655 u99 99) u111 111),(R u71 Z764 71)⟩,⟨Z1354,Z5403,Z1354,Z1354⟩,⟨Z2445,Z6338,Z2445,Z2445⟩,⟨Z3270,Z7189,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z184,Z3517,Z7321,Z184⟩,⟨(R u27 Z954 27),Z4995,(R (R Z7815 u104 104) u119 119),(R u27 Z954 27)⟩,⟨Z1524,Z5625,Z1524,Z1524⟩,⟨Z2679,Z6765,Z2679,Z2679⟩⟩,⟨⟨Z498,Z3763,Z7433,Z498⟩,⟨Z1104,Z5124,Z1104,Z1104⟩,⟨Z1657,Z5788,Z1657,Z1657⟩,⟨(R (R Z2906 u104 104) u119 119),(R Z6869 u111 111),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨Z678,(R Z4760 u8 8),(R Z7552 u111 111),Z678⟩,⟨Z1223,Z5327,Z1223,Z1223⟩,⟨(R u44 Z2231 44),(R Z6069 u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z3138 121),(R Z6977 u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z804,(R Z4894 u8 8),(R Z7678 u111 111),Z804⟩,⟨(R u91 Z1389 91),Z5433,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6458 u99 99),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3299,Z7214,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R Z7246 u119 119),(R u65 Z21 65)⟩,⟨Z828,Z4917,(R Z7709 u104 104),Z828⟩,⟨(R u91 Z1429 91),Z5476,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2581 98),(R Z6606 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z3574,(R (R Z7362 u99 99) u104 104),(R u103 (R u71 Z333 71) 103)⟩,⟨Z1022,Z5033,Z1022,Z1022⟩,⟨Z1547,Z5689,Z1547,Z1547⟩,⟨Z2790,Z6795,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z557 91),Z3825,(R Z7467 u104 104),(R u91 Z557 91)⟩,⟨Z1129,Z5168,Z1129,Z1129⟩,⟨(R u44 Z1836 44),Z5833,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2940 121),(R Z6912 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z704,(R Z4805 u8 8),Z7585,Z704⟩,⟨Z1247,Z5360,Z1247,Z1247⟩,⟨(R Z2352 u45 45),Z6182,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3199,(R Z7010 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,Z7280,(R u65 Z66 65)⟩,⟨Z888,Z4950,(R (R Z7770 u99 99) u104 104),Z888⟩,⟨Z1493,Z5505,Z1493,Z1493⟩,⟨(R Z2644 u99 99),(R Z6693 u119 119),(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨(R Z405 u104 104),Z3644,(R Z7395 u119 119),(R Z405 u104 104)⟩,⟨Z1040,Z5074,Z1040,Z1040⟩,⟨(R u91 Z1585 91),Z5731,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2831 u39 39),(R Z6820 u99 99),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z612,Z3874,(R Z7496 u111 111),Z612⟩,⟨Z1145,Z5214,Z1145,Z1145⟩,⟨(R u121 Z2106 121),Z5870,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),(R Z6938 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z720,(R Z4842 u8 8),Z7627,Z720⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6262 u104 104),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3233,(R Z7032 u119 119),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3470,Z7304,(R Z163 u8 8)⟩,⟨Z924,Z4975,(R (R Z7803 u104 104) u111 111),Z924⟩,⟨Z1510,Z5594,Z1510,Z1510⟩,⟨Z2660,Z6749,Z2660,Z2660⟩⟩,⟨⟨Z472,Z3732,Z7417,Z472⟩,⟨(R (R Z1092 u69 69) u117 117),Z5094,(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨Z1640,Z5763,Z1640,Z1640⟩,⟨Z2873,(R (R Z6848 u99 99) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z665 u69 69),(R Z4741 u8 8),(R Z7533 u99 99),(R Z665 u69 69)⟩,⟨Z1201,Z5313,Z1201,Z1201⟩,⟨(R u44 Z2175 44),Z6018,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3074,Z6960,Z3074,Z3074⟩⟩,⟨⟨Z780,(R Z4876 u8 8),(R Z7659 u99 99),Z780⟩,⟨Z1358,Z5408,Z1358,Z1358⟩,⟨Z2449,(R Z6370 u104 104),Z2449,Z2449⟩,⟨Z3274,Z7198,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z188,Z3524,Z7329,Z188⟩,⟨(R u91 Z971 91),Z5008,(R Z7834 u111 111),(R u91 Z971 91)⟩,⟨Z1530,Z5629,Z1530,Z1530⟩,⟨Z2685,Z6773,Z2685,Z2685⟩⟩,⟨⟨Z506,Z3778,(R Z7439 u111 111),Z506⟩,⟨Z1108,Z5131,Z1108,Z1108⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5798,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z6874 u111 111),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨Z683,(R Z4776 u8 8),(R Z7557 u111 111),Z683⟩,⟨Z1228,Z5336,Z1228,Z1228⟩,⟨(R u44 Z2235 44),Z6077,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3172,Z6981,Z3172,Z3172⟩⟩,⟨⟨Z810,(R Z4900 u8 8),Z7682,Z810⟩,⟨(R u91 Z1393 91),Z5439,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2523 121),(R Z6474 u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,(R Z7222 u111 111),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R (R Z7260 u99 99) u111 111),(R u65 Z31 65)⟩,⟨(R u1 Z836 1),Z4937,Z7719,(R u1 Z836 1)⟩,⟨Z1455,Z5483,Z1455,Z1455⟩,⟨(R u98 Z2586 98),(R Z6614 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z3593,(R Z7371 u104 104),(R u103 (R u71 Z346 71) 103)⟩,⟨Z1028,Z5037,Z1028,Z1028⟩,⟨Z1551,Z5703,Z1551,Z1551⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z6801 u111 111),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z566,Z3835,(R Z7477 u119 119),Z566⟩,⟨Z1133,Z5177,Z1133,Z1133⟩,⟨(R u98 Z1860 98),Z5843,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 Z2944 121),Z6916,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,(R Z4810 u8 8),(R Z7602 u99 99),Z708⟩,⟨Z1251,Z5364,Z1251,Z1251⟩,⟨Z2374,(R Z6202 u104 104),Z2374,Z2374⟩,⟨Z3203,(R (R Z7014 u104 104) u119 119),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3413,(R (R Z7285 u111 111) u119 119),(R u98 (R u65 Z70 65) 98)⟩,⟨Z901,Z4955,(R (R (R Z7774 u99 99) u104 104) u119 119),Z901⟩,⟨Z1498,Z5510,Z1498,Z1498⟩,⟨Z2648,Z6718,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z415 1),Z3651,Z7400,(R u1 Z415 1)⟩,⟨Z1053,Z5078,Z1053,Z1053⟩,⟨(R u91 Z1592 91),Z5735,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2861,Z6825,Z2861,Z2861⟩⟩,⟨⟨(R Z616 u108 108),Z3880,(R Z7504 u104 104),(R Z616 u108 108)⟩,⟨Z1152,Z5230,Z1152,Z1152⟩,⟨(R u44 Z2130 44),Z5954,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2982 121),Z6943,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,(R Z4851 u8 8),(R Z7634 u99 99),Z724⟩,⟨Z1326,Z5392,Z1326,Z1326⟩,⟨Z2437,Z6294,Z2437,Z2437⟩,⟨(R Z3260 u111 111),(R Z7036 u119 119),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3475,Z7309,(R Z167 u8 8)⟩,⟨Z931,Z4983,(R Z7807 u104 104),Z931⟩,⟨Z1514,Z5601,Z1514,Z1514⟩,⟨Z2664,Z6753,Z2664,Z2664⟩⟩,⟨⟨Z481,Z3746,Z7423,Z481⟩,⟨Z1096,Z5111,Z1096,Z1096⟩,⟨Z1648,Z5771,Z1648,Z1648⟩,⟨Z2877,(R (R Z6854 u99 99) u119 119),Z2877,Z2877⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4747 u8 8),(R (R Z7537 u99 99) u119 119),(R (R Z670 u69 69) u109 109)⟩,⟨Z1206,Z5317,Z1206,Z1206⟩,⟨(R (R Z2220 u99 99) u108 108),Z6042,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R Z3101 u108 108),(R Z6966 u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z787,(R Z4880 u8 8),(R Z7664 u104 104),Z787⟩,⟨(R u91 Z1380 91),Z5414,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2453 44),Z6392,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3279,Z7203,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z192,Z3543,(R Z7335 u104 104),Z192⟩,⟨Z989,Z5014,(R Z7838 u119 119),Z989⟩,⟨Z1535,Z5635,Z1535,Z1535⟩,⟨Z2689,Z6779,Z2689,Z2689⟩⟩,⟨⟨Z510,Z3789,Z7443,Z510⟩,⟨Z1112,Z5140,Z1112,Z1112⟩,⟨Z1773,Z5811,Z1773,Z1773⟩,⟨(R u57 Z2923 57),(R Z6879 u119 119),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z687,(R Z4786 u8 8),Z7561,Z687⟩,⟨Z1234,Z5340,Z1234,Z1234⟩,⟨(R u44 Z2239 44),(R Z6084 u111 111),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3179,(R Z6987 u111 111),Z3179,Z3179⟩⟩,⟨⟨Z815,Z4904,Z7686,Z815⟩,⟨(R u27 Z1400 27),Z5450,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2548,(R Z6502 u104 104),Z2548,Z2548⟩,⟨Z3307,(R Z7230 u104 104),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3312,(R Z7236 u119 119),(R u1 Z5 1)⟩,⟨Z820,Z4910,(R Z7701 u99 99),Z820⟩,⟨(R u91 Z1422 91),Z5461,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2567 u34 34),Z6524,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R Z294 u69 69),Z3550,(R Z7341 u119 119),(R Z294 u69 69)⟩,⟨Z1002,Z5022,(R Z7849 u119 119),Z1002⟩,⟨Z1540,Z5648,Z1540,Z1540⟩,⟨Z2694,(R Z6785 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u91 Z541 91),Z3811,(R (R Z7459 u99 99) u119 119),(R u91 Z541 91)⟩,⟨Z1122,Z5150,Z1122,Z1122⟩,⟨(R u44 Z1823 44),Z5821,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 Z2933 121),Z6903,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z694,(R Z4795 u8 8),(R Z7573 u111 111),Z694⟩,⟨Z1239,Z5347,Z1239,Z1239⟩,⟨(R u44 Z2244 44),(R Z6094 u119 119),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3186,(R (R Z7001 u99 99) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R (R Z7267 u104 104) u111 111),(R u1 Z40 1)⟩,⟨(R u65 Z862 65),Z4942,(R Z7724 u111 111),(R u65 Z862 65)⟩,⟨Z1470,Z5490,Z1470,Z1470⟩,⟨Z2604,(R (R Z6624 u104 104) u119 119),Z2604,Z2604⟩⟩,⟨⟨(R u71 Z384 71),Z3602,(R Z7376 u104 104),(R u71 Z384 71)⟩,⟨Z1033,Z5043,Z1033,Z1033⟩,⟨(R u27 Z1565 27),Z5720,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2811,(R Z6809 u99 99),Z2811,Z2811⟩⟩,⟨⟨(R u44 Z583 44),Z3859,(R Z7484 u119 119),(R u44 Z583 44)⟩,⟨Z1138,Z5189,Z1138,Z1138⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5850,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u57 Z2951 57),Z6928,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z713,(R Z4828 u8 8),(R Z7609 u104 104),Z713⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5370,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2381 u102 102),Z6234,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3209,(R Z7025 u119 119),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3443,Z7293,(R u65 Z116 65)⟩,⟨Z908,Z4961,(R (R Z7785 u99 99) u119 119),Z908⟩,⟨Z1503,Z5547,Z1503,Z1503⟩,⟨Z2653,Z6725,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z443 65),Z3692,Z7407,(R u65 Z443 65)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5085,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1621,Z5748,Z1621,Z1621⟩,⟨Z2866,(R Z6831 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R Z639 u5 5),(R Z4734 u8 8),(R Z7513 u99 99),(R Z639 u5 5)⟩,⟨Z1175,Z5282,Z1175,Z1175⟩,⟨(R u98 Z2160 98),Z5978,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6950 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4858 u8 8),Z7642,(R u71 Z755 71)⟩,⟨Z1347,Z5400,Z1347,Z1347⟩,⟨(R u44 Z2442 44),(R Z6319 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3266,Z7185,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z179,Z3495,Z7317,Z179⟩,⟨Z936,Z4988,(R Z7812 u104 104),Z936⟩,⟨Z1519,Z5612,Z1519,Z1519⟩,⟨Z2672,Z6761,Z2672,Z2672⟩⟩,⟨⟨Z488,Z3754,Z7430,Z488⟩,⟨Z1101,Z5120,Z1101,Z1101⟩,⟨Z1654,Z5785,Z1654,Z1654⟩,⟨Z2898,(R Z6860 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z675,(R Z4755 u8 8),(R Z7543 u104 104),Z675⟩,⟨Z1216,Z5324,Z1216,Z1216⟩,⟨(R u44 Z2228 44),Z6058,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u57 Z3112 57),(R Z6973 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z800,(R Z4887 u8 8),Z7675,Z800⟩,⟨(R u91 Z1385 91),Z5427,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),Z6426,(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,⟨Z3290,Z7211,Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3316,Z7242,(R u1 Z15 1)⟩,⟨Z824,Z4914,(R Z7706 u104 104),Z824⟩,⟨(R u91 Z1426 91),Z5469,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2577 98),(R (R Z6582 u99 99) u111 111),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3569,Z7350,(R (R Z298 u69 69) u102 102)⟩,⟨Z1011,Z5030,Z1011,Z1011⟩,⟨Z1544,Z5659,Z1544,Z1544⟩,⟨Z2764,(R Z6791 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z550 91),Z3821,(R Z7464 u104 104),(R u91 Z550 91)⟩,⟨Z1126,Z5155,Z1126,Z1126⟩,⟨(R u44 Z1827 44),Z5828,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2937 121),(R Z6908 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z701,(R Z4802 u8 8),(R Z7580 u104 104),Z701⟩,⟨Z1243,Z5351,Z1243,Z1243⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨Z3194,(R Z7006 u99 99),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R Z7271 u104 104),(R u65 Z63 65)⟩,⟨Z878,Z4947,(R Z7728 u119 119),Z878⟩,⟨Z1482,Z5502,Z1482,Z1482⟩,⟨Z2619,(R Z6666 u119 119),Z2619,Z2619⟩⟩,⟨⟨Z391,Z3616,(R Z7389 u111 111),Z391⟩,⟨Z1037,Z5053,Z1037,Z1037⟩,⟨(R u27 Z1572 27),Z5728,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6814,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z602,Z3866,(R Z7492 u99 99),Z602⟩,⟨Z1142,Z5195,Z1142,Z1142⟩,⟨(R u57 Z2080 57),Z5857,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2975 121),Z6934,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,(R Z4834 u8 8),Z7619,Z717⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5377,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2401,Z6250,Z2401,Z2401⟩,⟨Z3219,(R (R Z7029 u111 111) u119 119),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z141,Z3449,Z7301,Z141⟩,⟨Z918,Z4970,(R Z7791 u99 99),Z918⟩,⟨Z1507,Z5582,Z1507,Z1507⟩,⟨Z2657,(R Z6729 u119 119),Z2657,Z2657⟩⟩,⟨⟨Z462,Z3726,Z7412,Z462⟩,⟨Z1079,Z5090,Z1079,Z1079⟩,⟨Z1629,Z5752,Z1629,Z1629⟩,⟨Z2870,Z6836,Z2870,Z2870⟩⟩,⟨⟨Z645,(R Z4738 u8 8),Z7519,Z645⟩,⟨(R u71 Z1186 71),Z5303,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R Z2166 u108 108),(R Z5998 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3052,Z6955,Z3052,Z3052⟩⟩,⟨⟨(R Z773 u111 111),(R Z4869 u8 8),(R Z7656 u99 99),(R Z773 u111 111)⟩,⟨Z1355,Z5404,Z1355,Z1355⟩,⟨(R u44 Z2446 44),Z6350,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3271,Z7190,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z185,Z3519,(R Z7323 u99 99),Z185⟩,⟨(R u91 Z964 91),Z5003,(R Z7816 u104 104),(R u91 Z964 91)⟩,⟨Z1526,Z5626,Z1526,Z1526⟩,⟨Z2680,Z6767,Z2680,Z2680⟩⟩,⟨⟨Z499,Z3773,(R Z7435 u99 99),Z499⟩,⟨Z1105,Z5125,Z1105,Z1105⟩,⟨Z1658,Z5789,Z1658,Z1658⟩,⟨(R Z2907 u119 119),Z6870,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z679,(R Z4763 u8 8),Z7553,Z679⟩,⟨(R Z1224 u8 8),Z5329,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2232 44),(R Z6070 u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z3144 121),Z6978,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z806,(R Z4895 u8 8),(R Z7679 u111 111),Z806⟩,⟨(R u91 Z1390 91),Z5435,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2490 57),(R Z6462 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,(R Z7218 u99 99),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7247,(R u65 Z22 65)⟩,⟨Z829,Z4921,(R (R Z7710 u104 104) u119 119),Z829⟩,⟨(R u91 Z1430 91),Z5477,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2583 98),(R Z6608 u104 104),(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R u71 Z334 71),Z3575,(R (R Z7365 u99 99) u111 111),(R u71 Z334 71)⟩,⟨Z1025,Z5034,Z1025,Z1025⟩,⟨Z1548,Z5691,Z1548,Z1548⟩,⟨Z2792,(R Z6797 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z558 91),Z3827,(R Z7474 u111 111),(R u91 Z558 91)⟩,⟨Z1130,Z5173,Z1130,Z1130⟩,⟨Z1837,Z5834,Z1837,Z1837⟩,⟨(R u121 Z2941 121),Z6913,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,(R Z4806 u8 8),(R (R Z7597 u99 99) u104 104),Z705⟩,⟨Z1248,Z5361,Z1248,Z1248⟩,⟨Z2367,Z6186,Z2367,Z2367⟩,⟨Z3200,(R (R Z7011 u104 104) u111 111),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R Z7281 u119 119),(R u65 Z67 65)⟩,⟨Z894,Z4951,(R (R (R Z7771 u99 99) u104 104) u111 111),Z894⟩,⟨Z1494,Z5506,Z1494,Z1494⟩,⟨(R (R Z2645 u99 99) u119 119),Z6714,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩⟩,⟨⟨Z406,Z3645,Z7396,Z406⟩,⟨Z1041,Z5075,Z1041,Z1041⟩,⟨(R u91 Z1586 91),Z5732,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6821 u104 104),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R Z613 u108 108),Z3875,Z7498,(R Z613 u108 108)⟩,⟨Z1146,Z5215,Z1146,Z1146⟩,⟨(R (R Z2112 u97 97) u109 109),Z5871,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2979 121),Z6940,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z721,(R Z4845 u8 8),(R Z7628 u119 119),Z721⟩,⟨Z1319,Z5382,Z1319,Z1319⟩,⟨(R (R Z2408 u39 39) u45 45),(R Z6263 u104 104),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3234,Z7033,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3471,(R Z7305 u119 119),(R Z164 u8 8)⟩,⟨Z926,Z4979,(R Z7804 u104 104),Z926⟩,⟨Z1511,Z5596,Z1511,Z1511⟩,⟨Z2661,Z6750,Z2661,Z2661⟩⟩,⟨⟨Z475,Z3742,Z7419,Z475⟩,⟨(R (R Z1093 u69 69) u117 117),Z5098,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨Z1644,Z5764,Z1644,Z1644⟩,⟨Z2874,(R Z6850 u99 99),Z2874,Z2874⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4742 u8 8),(R (R Z7534 u99 99) u111 111),(R (R Z666 u69 69) u109 109)⟩,⟨Z1202,Z5314,Z1202,Z1202⟩,⟨(R u44 Z2179 44),(R Z6022 u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z3096,(R Z6962 u99 99),Z3096,Z3096⟩⟩,⟨⟨Z781,(R Z4877 u8 8),(R Z7661 u104 104),Z781⟩,⟨(R u27 Z1377 27),Z5409,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2450,Z6378,Z2450,Z2450⟩,⟨Z3275,Z7199,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z189,Z3525,(R Z7330 u119 119),Z189⟩,⟨(R u91 Z977 91),Z5010,(R (R Z7835 u111 111) u119 119),(R u91 Z977 91)⟩,⟨Z1531,Z5632,Z1531,Z1531⟩,⟨Z2686,Z6775,Z2686,Z2686⟩⟩,⟨⟨Z507,Z3780,Z7440,Z507⟩,⟨Z1109,Z5134,Z1109,Z1109⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5799,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2911 u104 104),(R Z6875 u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z684,(R Z4780 u8 8),(R Z7558 u111 111),Z684⟩,⟨Z1229,Z5337,Z1229,Z1229⟩,⟨(R u44 Z2236 44),Z6078,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3173,(R Z6983 u99 99),Z3173,Z3173⟩⟩,⟨⟨Z811,(R Z4901 u8 8),(R Z7683 u119 119),Z811⟩,⟨(R u27 Z1395 27),Z5441,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2529 121),Z6482,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3304,Z7224,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3339,(R Z7261 u99 99),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u1 Z840 1),Z4938,Z7720,(R u1 Z840 1)⟩,⟨Z1456,Z5484,Z1456,Z1456⟩,⟨(R u98 Z2587 98),(R Z6616 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3596,(R (R Z7372 u104 104) u111 111),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1029,Z5038,Z1029,Z1029⟩,⟨Z1552,Z5704,Z1552,Z1552⟩,⟨(R (R Z2802 u102 102) u117 117),Z6802,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z570,Z3837,Z7478,Z570⟩,⟨Z1134,Z5183,Z1134,Z1134⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5844,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u121 Z2945 121),Z6917,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z709,(R Z4812 u8 8),(R (R Z7603 u99 99) u119 119),Z709⟩,⟨Z1252,Z5365,Z1252,Z1252⟩,⟨(R (R Z2376 u102 102) u109 109),Z6210,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3204,(R Z7015 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3415,Z7287,(R u98 (R u65 Z71 65) 98)⟩,⟨Z904,Z4956,(R (R Z7775 u99 99) u104 104),Z904⟩,⟨Z1499,Z5517,Z1499,Z1499⟩,⟨Z2649,Z6719,Z2649,Z2649⟩⟩,⟨⟨Z429,Z3658,(R Z7402 u99 99),Z429⟩,⟨(R Z1063 u5 5),Z5080,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u91 Z1597 91),Z5736,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2862,Z6826,Z2862,Z2862⟩⟩,⟨⟨(R Z617 u108 108),Z3881,Z7506,(R Z617 u108 108)⟩,⟨Z1161,Z5243,Z1161,Z1161⟩,⟨(R u44 Z2133 44),Z5962,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6944 u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,(R Z4852 u8 8),(R Z7635 u104 104),Z728⟩,⟨Z1329,Z5393,Z1329,Z1329⟩,⟨Z2438,Z6302,Z2438,Z2438⟩,⟨(R (R Z3262 u111 111) u119 119),Z7176,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z173,Z3488,(R Z7311 u99 99),Z173⟩,⟨Z932,Z4984,(R (R Z7808 u104 104) u111 111),Z932⟩,⟨Z1515,Z5604,Z1515,Z1515⟩,⟨Z2665,(R Z6755 u99 99),Z2665,Z2665⟩⟩,⟨⟨Z482,Z3747,(R Z7425 u99 99),Z482⟩,⟨Z1097,Z5115,Z1097,Z1097⟩,⟨Z1649,Z5779,Z1649,Z1649⟩,⟨Z2878,(R Z6855 u99 99),Z2878,Z2878⟩⟩,⟨⟨Z671,(R Z4748 u8 8),(R Z7538 u99 99),Z671⟩,⟨Z1208,Z5319,Z1208,Z1208⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6046,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R Z3102 u108 108),Z6967,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z789,(R Z4883 u8 8),(R (R Z7665 u104 104) u119 119),Z789⟩,⟨(R u91 Z1381 91),Z5415,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2454 44),Z6402,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3281,(R Z7206 u99 99),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z193,Z3545,Z7337,Z193⟩,⟨Z990,Z5016,(R Z7840 u119 119),Z990⟩,⟨Z1536,Z5636,Z1536,Z1536⟩,⟨Z2690,Z6780,Z2690,Z2690⟩⟩,⟨⟨Z511,Z3792,(R (R Z7453 u99 99) u104 104),Z511⟩,⟨Z1113,Z5141,Z1113,Z1113⟩,⟨(R (R Z1786 u33 33) u39 39),Z5813,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u57 Z2929 57),Z6880,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z688,(R Z4787 u8 8),(R Z7564 u119 119),Z688⟩,⟨Z1235,Z5341,Z1235,Z1235⟩,⟨(R u44 Z2240 44),Z6086,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨Z3181,Z6988,Z3181,Z3181⟩⟩,⟨⟨Z816,Z4905,(R Z7687 u119 119),Z816⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2554,(R Z6504 u104 104),Z2554,Z2554⟩,⟨Z3308,Z7232,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3313,Z7237,(R u1 Z6 1)⟩,⟨Z821,Z4911,(R Z7702 u99 99),Z821⟩,⟨(R u91 Z1423 91),Z5462,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2570 98),(R (R Z6570 u99 99) u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3563,Z7342,(R (R Z295 u69 69) u102 102)⟩,⟨Z1003,Z5025,Z1003,Z1003⟩,⟨Z1541,Z5649,Z1541,Z1541⟩,⟨Z2695,Z6787,Z2695,Z2695⟩⟩,⟨⟨(R u91 Z544 91),Z3813,(R Z7460 u99 99),(R u91 Z544 91)⟩,⟨Z1123,Z5152,Z1123,Z1123⟩,⟨Z1824,Z5822,Z1824,Z1824⟩,⟨(R u121 Z2934 121),Z6904,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z698,(R Z4796 u8 8),Z7574,Z698⟩,⟨Z1240,Z5348,Z1240,Z1240⟩,⟨(R u44 Z2245 44),(R Z6096 u119 119),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3187,(R Z7003 u99 99),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R Z7268 u104 104),(R u1 Z41 1)⟩,⟨(R u65 Z866 65),Z4943,(R (R Z7725 u111 111) u119 119),(R u65 Z866 65)⟩,⟨Z1475,Z5491,Z1475,Z1475⟩,⟨Z2606,(R Z6626 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u71 Z385 71),Z3603,Z7384,(R u71 Z385 71)⟩,⟨Z1034,Z5047,Z1034,Z1034⟩,⟨(R u27 Z1566 27),Z5721,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2813,(R Z6810 u104 104),Z2813,Z2813⟩⟩,⟨⟨(R u44 Z585 44),Z3860,Z7485,(R u44 Z585 44)⟩,⟨Z1139,Z5190,Z1139,Z1139⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5851,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u57 Z2953 57),(R Z6930 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z714,(R Z4830 u8 8),(R (R Z7610 u104 104) u119 119),Z714⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5371,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2388,Z6238,Z2388,Z2388⟩,⟨Z3210,Z7026,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,Z7295,(R u65 Z117 65)⟩,⟨Z909,Z4962,(R Z7786 u99 99),Z909⟩,⟨Z1504,Z5561,Z1504,Z1504⟩,⟨Z2654,(R Z6726 u111 111),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z450 65),Z3694,Z7408,(R u65 Z450 65)⟩,⟨Z1069,Z5086,Z1069,Z1069⟩,⟨Z1622,Z5749,Z1622,Z1622⟩,⟨Z2867,Z6833,Z2867,Z2867⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4735 u8 8),(R Z7514 u104 104),(R (R Z640 u5 5) u45 45)⟩,⟨(R u71 Z1177 71),Z5285,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u98 Z2161 98),Z5982,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6951 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4861 u8 8),(R (R Z7652 u99 99) u104 104),(R u71 Z758 71)⟩,⟨Z1350,Z5401,Z1350,Z1350⟩,⟨Z2443,(R Z6320 u104 104),Z2443,Z2443⟩,⟨Z3268,(R Z7186 u119 119),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z180,Z3508,(R Z7318 u119 119),Z180⟩,⟨(R u27 Z941 27),Z4989,(R (R Z7813 u104 104) u119 119),(R u27 Z941 27)⟩,⟨Z1520,Z5613,Z1520,Z1520⟩,⟨Z2676,(R Z6762 u119 119),Z2676,Z2676⟩⟩,⟨⟨Z492,Z3756,Z7431,Z492⟩,⟨Z1102,Z5122,Z1102,Z1102⟩,⟨Z1655,Z5786,Z1655,Z1655⟩,⟨Z2900,(R (R Z6861 u104 104) u119 119),Z2900,Z2900⟩⟩,⟨⟨Z676,(R Z4756 u8 8),(R (R Z7544 u104 104) u119 119),Z676⟩,⟨Z1219,Z5325,Z1219,Z1219⟩,⟨(R u44 Z2229 44),(R Z6066 u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3118 57),(R Z6974 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4888 u8 8),(R Z7676 u119 119),(R Z801 u8 8)⟩,⟨(R u91 Z1387 91),Z5431,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2485 u104 104) u111 111),Z6438,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,⟨Z3292,Z7212,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3317,(R Z7243 u111 111),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z825,Z4915,(R (R Z7707 u104 104) u111 111),Z825⟩,⟨(R u91 Z1427 91),Z5470,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u98 Z2579 98),(R Z6592 u99 99),(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨(R u71 Z331 71),Z3570,(R Z7351 u119 119),(R u71 Z331 71)⟩,⟨Z1018,Z5031,Z1018,Z1018⟩,⟨Z1545,Z5661,Z1545,Z1545⟩,⟨Z2771,Z6792,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z3823,(R Z7465 u104 104),(R u91 Z554 91)⟩,⟨Z1127,Z5158,Z1127,Z1127⟩,⟨Z1828,Z5829,Z1828,Z1828⟩,⟨(R u121 Z2938 121),(R Z6909 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z702,(R Z4803 u8 8),Z7582,Z702⟩,⟨Z1244,Z5352,Z1244,Z1244⟩,⟨Z2345,Z6174,Z2345,Z2345⟩,⟨Z3196,(R (R Z7007 u99 99) u119 119),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R Z7278 u111 111),(R u65 Z64 65)⟩,⟨Z883,Z4948,Z7729,Z883⟩,⟨Z1483,Z5503,Z1483,Z1483⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R Z6682 u111 111) u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩⟩,⟨⟨Z393,Z3620,Z7392,Z393⟩,⟨Z1038,Z5062,Z1038,Z1038⟩,⟨(R u91 Z1580 91),Z5729,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2829 u39 39) u53 53),Z6815,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z605,Z3868,(R Z7493 u104 104),Z605⟩,⟨Z1143,Z5205,Z1143,Z1143⟩,⟨(R u121 Z2093 121),Z5863,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),Z6935,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z718,(R Z4836 u8 8),Z7620,Z718⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5378,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6258 u99 99),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3221,(R Z7030 u111 111),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z149,Z3456,(R Z7302 u111 111),Z149⟩,⟨Z920,Z4971,(R (R Z7792 u99 99) u119 119),Z920⟩,⟨Z1508,Z5587,Z1508,Z1508⟩,⟨Z2658,Z6730,Z2658,Z2658⟩⟩,⟨⟨Z465,Z3727,(R Z7414 u99 99),Z465⟩,⟨(R Z1089 u69 69),Z5091,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1635,Z5757,Z1635,Z1635⟩,⟨Z2871,(R Z6837 u119 119),Z2871,Z2871⟩⟩,⟨⟨Z647,(R Z4739 u8 8),Z7521,Z647⟩,⟨(R u71 Z1188 71),Z5307,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2170,(R Z6000 u104 104),Z2170,Z2170⟩,⟨(R u44 Z3066 44),Z6956,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z777,(R Z4872 u8 8),(R Z7657 u99 99),Z777⟩,⟨Z1356,Z5405,Z1356,Z1356⟩,⟨(R u44 Z2447 44),Z6354,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3272,(R Z7194 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z186,Z3521,(R Z7324 u104 104),Z186⟩,⟨(R u91 Z967 91),Z5004,(R (R Z7817 u104 104) u119 119),(R u91 Z967 91)⟩,⟨Z1528,Z5627,Z1528,Z1528⟩,⟨Z2681,Z6768,Z2681,Z2681⟩⟩,⟨⟨Z501,Z3775,(R Z7436 u104 104),Z501⟩,⟨Z1106,Z5126,Z1106,Z1106⟩,⟨(R u98 Z1752 98),Z5792,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2908 u104 104) u119 119),Z6871,(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨Z681,(R Z4764 u8 8),Z7554,Z681⟩,⟨(R Z1225 u8 8),Z5334,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2233 44),(R Z6071 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z3155 u109 109) u117 117),Z6979,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z807,(R Z4898 u8 8),(R (R Z7680 u111 111) u119 119),Z807⟩,⟨(R u91 Z1391 91),Z5436,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2511 u33 33) u53 53),(R Z6464 u104 104),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,⟨Z3301,(R Z7219 u104 104),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7257 u99 99) u104 104),(R u65 Z25 65)⟩,⟨Z830,Z4929,(R Z7711 u104 104),Z830⟩,⟨Z1447,Z5478,Z1447,Z1447⟩,⟨(R u98 Z2584 98),(R (R Z6610 u104 104) u111 111),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z3577,(R Z7366 u99 99),(R u103 (R u71 Z335 71) 103)⟩,⟨Z1026,Z5035,Z1026,Z1026⟩,⟨Z1549,Z5692,Z1549,Z1549⟩,⟨Z2794,(R Z6798 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z560,Z3828,Z7475,Z560⟩,⟨Z1131,Z5174,Z1131,Z1131⟩,⟨(R u44 Z1838 44),Z5839,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2942 121),Z6914,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,(R Z4808 u8 8),(R Z7599 u99 99),Z706⟩,⟨Z1249,Z5362,Z1249,Z1249⟩,⟨Z2368,Z6190,Z2368,Z2368⟩,⟨Z3201,(R Z7012 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3403,(R Z7283 u111 111),(R u98 (R u65 Z68 65) 98)⟩,⟨Z896,Z4952,(R (R Z7772 u99 99) u104 104),Z896⟩,⟨Z1495,Z5507,Z1495,Z1495⟩,⟨(R (R Z2646 u99 99) u119 119),Z6716,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,Z7398,(R u1 Z408 1)⟩,⟨Z1042,Z5076,Z1042,Z1042⟩,⟨(R u91 Z1590 91),Z5733,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨(R Z614 u108 108),Z3876,Z7501,(R Z614 u108 108)⟩,⟨Z1147,Z5221,Z1147,Z1147⟩,⟨Z2117,Z5872,Z2117,Z2117⟩,⟨(R u121 Z2980 121),(R Z6941 u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z722,(R Z4847 u8 8),(R Z7630 u119 119),Z722⟩,⟨Z1321,Z5387,Z1321,Z1321⟩,⟨Z2435,Z6282,Z2435,Z2435⟩,⟨Z3241,(R Z7034 u119 119),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z165,Z3472,Z7307,Z165⟩,⟨Z927,Z4980,(R Z7805 u104 104),Z927⟩,⟨Z1512,Z5599,Z1512,Z1512⟩,⟨Z2662,Z6751,Z2662,Z2662⟩⟩,⟨⟨Z478,Z3743,Z7420,Z478⟩,⟨(R (R Z1094 u69 69) u117 117),Z5100,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z1646,Z5765,Z1646,Z1646⟩,⟨Z2875,(R Z6852 u99 99),Z2875,Z2875⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4743 u8 8),(R Z7535 u99 99),(R (R Z668 u69 69) u109 109)⟩,⟨Z1203,Z5315,Z1203,Z1203⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6034,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R Z3099 u108 108),(R Z6963 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z783,(R Z4878 u8 8),(R (R Z7662 u104 104) u111 111),Z783⟩,⟨(R u91 Z1378 91),Z5410,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2451,Z6386,Z2451,Z2451⟩,⟨Z3277,(R Z7200 u119 119),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z190,Z3534,Z7332,Z190⟩,⟨(R u91 Z980 91),Z5011,(R Z7836 u111 111),(R u91 Z980 91)⟩,⟨Z1533,Z5633,Z1533,Z1533⟩,⟨Z2687,Z6776,Z2687,Z2687⟩⟩,⟨⟨Z508,Z3783,Z7441,Z508⟩,⟨Z1110,Z5138,Z1110,Z1110⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5801,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u57 Z2915 57),(R (R Z6876 u111 111) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z685,(R Z4784 u8 8),(R (R Z7559 u111 111) u119 119),Z685⟩,⟨Z1231,Z5338,Z1231,Z1231⟩,⟨(R u44 Z2237 44),Z6079,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z3174,(R Z6984 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z812,(R Z4902 u8 8),Z7684,Z812⟩,⟨(R u27 Z1397 27),Z5443,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6490,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3305,Z7227,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3341,(R Z7262 u99 99),(R u1 Z36 1)⟩,⟨(R u1 Z842 1),Z4939,(R Z7721 u119 119),(R u1 Z842 1)⟩,⟨Z1461,Z5485,Z1461,Z1461⟩,⟨Z2589,(R Z6618 u104 104),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z380 71),Z3598,(R Z7373 u104 104),(R u71 Z380 71)⟩,⟨Z1030,Z5039,Z1030,Z1030⟩,⟨(R u27 Z1554 27),Z5710,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2803 u102 102) u117 117),Z6803,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z576,Z3839,(R Z7480 u111 111),Z576⟩,⟨Z1135,Z5184,Z1135,Z1135⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5847,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u57 Z2947 57),(R Z6923 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z710,(R Z4822 u8 8),(R Z7606 u104 104),Z710⟩,⟨Z1253,Z5366,Z1253,Z1253⟩,⟨(R (R Z2377 u102 102) u109 109),Z6222,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3206,(R Z7022 u111 111),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7288 u119 119),Z88⟩,⟨Z905,Z4957,(R (R Z7782 u99 99) u111 111),Z905⟩,⟨Z1500,Z5528,Z1500,Z1500⟩,⟨Z2650,Z6720,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3689,(R Z7403 u104 104),(R u65 Z434 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5081,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u91 Z1598 91),Z5737,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2863,(R Z6827 u119 119),Z2863,Z2863⟩⟩,⟨⟨Z618,Z3890,(R Z7507 u111 111),Z618⟩,⟨Z1163,Z5261,Z1163,Z1163⟩,⟨(R u98 Z2148 98),Z5966,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6945,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z734,(R Z4855 u8 8),Z7637,Z734⟩,⟨Z1330,Z5394,Z1330,Z1330⟩,⟨Z2439,Z6306,Z2439,Z2439⟩,⟨(R (R Z3263 u111 111) u119 119),(R Z7180 u104 104),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z174,Z3489,(R Z7312 u104 104),Z174⟩,⟨Z933,Z4985,(R (R Z7809 u104 104) u111 111),Z933⟩,⟨Z1516,Z5606,Z1516,Z1516⟩,⟨Z2666,(R Z6756 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z483,Z3750,(R Z7426 u104 104),Z483⟩,⟨Z1098,Z5116,Z1098,Z1098⟩,⟨Z1651,Z5780,Z1651,Z1651⟩,⟨Z2879,(R Z6857 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z672,(R Z4749 u8 8),(R Z7540 u104 104),Z672⟩,⟨Z1210,Z5320,Z1210,Z1210⟩,⟨(R u44 Z2224 44),Z6050,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3103 u108 108),(R Z6969 u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z796,(R Z4884 u8 8),(R Z7666 u104 104),Z796⟩,⟨(R u91 Z1382 91),Z5416,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2455,Z6406,Z2455,Z2455⟩,⟨Z3282,(R Z7207 u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z247,Z3546,(R Z7338 u111 111),Z247⟩,⟨Z992,Z5017,(R Z7843 u111 111),Z992⟩,⟨Z1537,Z5637,Z1537,Z1537⟩,⟨Z2691,Z6781,Z2691,Z2691⟩⟩,⟨⟨Z512,Z3794,(R Z7455 u99 99),Z512⟩,⟨Z1114,Z5143,Z1114,Z1114⟩,⟨(R (R Z1787 u33 33) u39 39),Z5818,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2930 121),(R Z6881 u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z689,(R Z4788 u8 8),(R Z7569 u99 99),Z689⟩,⟨Z1236,Z5342,Z1236,Z1236⟩,⟨(R u44 Z2241 44),Z6088,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨Z3182,Z6989,Z3182,Z3182⟩⟩,⟨⟨Z817,Z4906,(R (R Z7697 u99 99) u104 104),Z817⟩,⟨(R u27 Z1403 27),Z5455,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2559,Z6510,Z2559,Z2559⟩,⟨Z3309,(R Z7233 u111 111),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3314,(R Z7239 u99 99),(R u1 Z9 1)⟩,⟨Z822,Z4912,(R (R Z7703 u99 99) u119 119),Z822⟩,⟨(R u91 Z1424 91),Z5463,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u98 Z2573 98),(R (R Z6572 u99 99) u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3564,(R Z7345 u104 104),(R (R Z296 u69 69) u102 102)⟩,⟨Z1005,Z5026,Z1005,Z1005⟩,⟨Z1542,Z5655,Z1542,Z1542⟩,⟨Z2699,Z6789,Z2699,Z2699⟩⟩,⟨⟨(R u91 Z546 91),Z3816,(R Z7462 u104 104),(R u91 Z546 91)⟩,⟨Z1124,Z5153,Z1124,Z1124⟩,⟨Z1825,Z5823,Z1825,Z1825⟩,⟨(R u121 Z2935 121),Z6905,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z699,(R Z4797 u8 8),Z7575,Z699⟩,⟨Z1241,Z5349,Z1241,Z1241⟩,⟨(R u44 Z2248 44),Z6098,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3192,(R (R Z7004 u99 99) u111 111),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R Z7269 u104 104),(R u1 Z43 1)⟩,⟨(R u65 Z868 65),Z4944,(R Z7726 u111 111),(R u65 Z868 65)⟩,⟨Z1477,Z5493,Z1477,Z1477⟩,⟨Z2613,(R Z6628 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z387 71),Z3604,Z7385,(R u71 Z387 71)⟩,⟨Z1035,Z5051,Z1035,Z1035⟩,⟨(R u27 Z1570 27),Z5725,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2815,Z6812,Z2815,Z2815⟩⟩,⟨⟨Z593,Z3861,(R Z7486 u119 119),Z593⟩,⟨Z1140,Z5191,Z1140,Z1140⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5852,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2973 121),Z6932,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z715,(R Z4831 u8 8),(R Z7611 u104 104),Z715⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5372,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2389,Z6242,Z2389,Z2389⟩,⟨Z3211,(R Z7027 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R Z7298 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z914,Z4963,(R (R Z7787 u99 99) u111 111),Z914⟩,⟨Z1505,Z5571,Z1505,Z1505⟩,⟨Z2655,Z6727,Z2655,Z2655⟩⟩,⟨⟨Z455,Z3696,(R Z7409 u119 119),Z455⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨Z1623,Z5750,Z1623,Z1623⟩,⟨Z2868,(R Z6834 u111 111),Z2868,Z2868⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4736 u8 8),Z7516,(R (R Z642 u5 5) u45 45)⟩,⟨(R u71 Z1180 71),Z5289,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2162,Z5986,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6953,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4864 u8 8),(R Z7654 u99 99),(R u71 Z761 71)⟩,⟨Z1351,Z5402,Z1351,Z1351⟩,⟨Z2444,Z6326,Z2444,Z2444⟩,⟨Z3269,Z7188,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z182,Z3509,Z7320,Z182⟩,⟨(R u27 Z945 27),Z4991,(R Z7814 u104 104),(R u27 Z945 27)⟩,⟨Z1521,Z5621,Z1521,Z1521⟩,⟨Z2677,Z6764,Z2677,Z2677⟩⟩,⟨⟨Z497,Z3757,(R Z7432 u119 119),Z497⟩,⟨Z1103,Z5123,Z1103,Z1103⟩,⟨Z1656,Z5787,Z1656,Z1656⟩,⟨Z2903,(R Z6862 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z677,(R Z4757 u8 8),(R Z7545 u104 104),Z677⟩,⟨(R Z1222 u8 8),Z5326,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2230 44),(R Z6068 u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3132 121),Z6976,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4890 u8 8),Z7677,(R Z803 u8 8)⟩,⟨(R u91 Z1388 91),Z5432,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),Z6450,(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,⟨Z3296,(R Z7213 u119 119),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7245,(R u65 Z19 65)⟩,⟨Z827,Z4916,(R Z7708 u104 104),Z827⟩,⟨(R u91 Z1428 91),Z5473,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2580,(R Z6605 u104 104),Z2580,Z2580⟩⟩,⟨⟨(R u71 Z332 71),Z3572,Z7352,(R u71 Z332 71)⟩,⟨Z1021,Z5032,Z1021,Z1021⟩,⟨Z1546,Z5682,Z1546,Z1546⟩,⟨(R Z2775 u53 53),Z6794,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u91 Z555 91),Z3824,(R (R Z7466 u104 104) u119 119),(R u91 Z555 91)⟩,⟨Z1128,Z5167,Z1128,Z1128⟩,⟨(R u44 Z1835 44),Z5832,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2939 121),Z6911,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z703,(R Z4804 u8 8),(R Z7583 u111 111),Z703⟩,⟨Z1246,Z5356,Z1246,Z1246⟩,⟨Z2348,Z6178,Z2348,Z2348⟩,⟨Z3198,(R Z7008 u99 99),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3375,Z7279,(R u98 (R u65 Z65 65) 98)⟩,⟨Z887,Z4949,Z7731,Z887⟩,⟨Z1487,Z5504,Z1487,Z1487⟩,⟨(R Z2642 u119 119),Z6690,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨Z396,Z3642,(R Z7393 u119 119),Z396⟩,⟨Z1039,Z5066,Z1039,Z1039⟩,⟨(R u91 Z1584 91),Z5730,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6818,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z608,Z3873,Z7495,Z608⟩,⟨Z1144,Z5206,Z1144,Z1144⟩,⟨(R u121 Z2100 121),Z5869,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),(R Z6937 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z719,(R Z4838 u8 8),(R Z7621 u119 119),Z719⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5379,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6261 u104 104),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3225,Z7031,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3469,Z7303,(R Z162 u8 8)⟩,⟨Z922,Z4972,(R (R Z7794 u99 99) u119 119),Z922⟩,⟨Z1509,Z5591,Z1509,Z1509⟩,⟨Z2659,Z6748,Z2659,Z2659⟩⟩,⟨⟨Z471,Z3729,(R Z7415 u104 104),Z471⟩,⟨(R (R Z1091 u69 69) u117 117),Z5092,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z1636,Z5761,Z1636,Z1636⟩,⟨Z2872,Z6838,Z2872,Z2872⟩⟩,⟨⟨Z656,(R Z4740 u8 8),(R (R Z7531 u99 99) u104 104),Z656⟩,⟨(R Z1196 u119 119),Z5308,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u44 Z2172 44),Z6006,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u44 Z3069 44),(R Z6957 u119 119),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z778,(R Z4873 u8 8),(R (R Z7658 u99 99) u119 119),Z778⟩,⟨Z1357,Z5406,Z1357,Z1357⟩,⟨(R u44 Z2448 44),Z6358,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3273,Z7196,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z187,Z3522,Z7326,Z187⟩,⟨(R u91 Z970 91),Z5005,(R Z7833 u111 111),(R u91 Z970 91)⟩,⟨Z1529,Z5628,Z1529,Z1529⟩,⟨Z2683,(R Z6771 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z504,Z3776,Z7438,Z504⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5793,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R Z2909 u104 104) u119 119),(R Z6872 u119 119),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨Z682,(R Z4767 u8 8),(R Z7555 u119 119),Z682⟩,⟨(R Z1227 u8 8),Z5335,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2234 44),(R Z6072 u104 104),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z3158,(R Z6980 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z809,(R Z4899 u8 8),(R Z7681 u111 111),Z809⟩,⟨(R u91 Z1392 91),Z5438,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2516 121),Z6470,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,Z7221,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7259 u99 99),(R u65 Z26 65)⟩,⟨(R u1 Z833 1),Z4930,(R Z7718 u111 111),(R u1 Z833 1)⟩,⟨Z1449,Z5481,Z1449,Z1449⟩,⟨Z2585,(R (R Z6612 u104 104) u111 111),Z2585,Z2585⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z3589,(R Z7367 u99 99),(R u103 (R u71 Z336 71) 103)⟩,⟨Z1027,Z5036,Z1027,Z1027⟩,⟨Z1550,Z5702,Z1550,Z1550⟩,⟨Z2797,Z6800,Z2797,Z2797⟩⟩,⟨⟨Z565,Z3830,Z7476,Z565⟩,⟨Z1132,Z5175,Z1132,Z1132⟩,⟨(R Z1841 u34 34),Z5842,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u121 Z2943 121),(R Z6915 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,(R Z4809 u8 8),(R (R Z7600 u99 99) u111 111),Z707⟩,⟨Z1250,Z5363,Z1250,Z1250⟩,⟨Z2371,(R Z6198 u99 99),Z2371,Z2371⟩,⟨Z3202,(R Z7013 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R Z7284 u111 111),(R u65 Z69 65)⟩,⟨Z898,Z4953,(R (R Z7773 u99 99) u104 104),Z898⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,⟨Z2647,Z6717,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z411 1),Z3649,Z7399,(R u1 Z411 1)⟩,⟨Z1047,Z5077,Z1047,Z1047⟩,⟨(R u91 Z1591 91),Z5734,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2860,(R Z6824 u111 111),Z2860,Z2860⟩⟩,⟨⟨(R Z615 u108 108),Z3879,(R Z7503 u99 99),(R Z615 u108 108)⟩,⟨Z1148,Z5228,Z1148,Z1148⟩,⟨(R u44 Z2121 44),Z5879,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨(R u121 Z2981 121),Z6942,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z723,(R Z4850 u8 8),(R Z7632 u119 119),Z723⟩,⟨Z1324,Z5391,Z1324,Z1324⟩,⟨(R u44 Z2436 44),(R Z6286 u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7035,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3473,Z7308,(R Z166 u8 8)⟩,⟨Z930,Z4981,(R (R Z7806 u104 104) u119 119),Z930⟩,⟨Z1513,Z5600,Z1513,Z1513⟩,⟨Z2663,Z6752,Z2663,Z2663⟩⟩,⟨⟨Z480,Z3745,(R Z7421 u119 119),Z480⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1647,Z5770,Z1647,Z1647⟩,⟨Z2876,(R Z6853 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4744 u8 8),(R Z7536 u99 99),(R (R Z669 u69 69) u109 109)⟩,⟨Z1205,Z5316,Z1205,Z1205⟩,⟨(R (R Z2219 u108 108) u111 111),Z6038,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3100,Z6965,Z3100,Z3100⟩⟩,⟨⟨Z784,(R Z4879 u8 8),(R Z7663 u104 104),Z784⟩,⟨(R u91 Z1379 91),Z5412,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2452 44),Z6390,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3278,Z7202,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z191,Z3539,(R Z7334 u99 99),Z191⟩,⟨Z985,Z5013,Z7837,Z985⟩,⟨Z1534,Z5634,Z1534,Z1534⟩,⟨Z2688,(R Z6777 u119 119),Z2688,Z2688⟩⟩,⟨⟨Z509,Z3784,(R Z7442 u119 119),Z509⟩,⟨Z1111,Z5139,Z1111,Z1111⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5807,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u57 Z2916 57),Z6878,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z686,(R Z4785 u8 8),(R Z7560 u111 111),Z686⟩,⟨Z1232,Z5339,Z1232,Z1232⟩,⟨(R u44 Z2238 44),(R Z6082 u111 111),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨Z3178,Z6986,Z3178,Z3178⟩⟩,⟨⟨Z813,(R Z4903 u8 8),(R Z7685 u119 119),Z813⟩,⟨(R u27 Z1398 27),Z5447,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2541,(R Z6498 u99 99),Z2541,Z2541⟩,⟨Z3306,(R Z7229 u99 99),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3351,(R (R Z7263 u99 99) u119 119),(R u1 Z37 1)⟩,⟨(R u1 Z849 1),Z4940,Z7722,(R u1 Z849 1)⟩,⟨Z1467,Z5487,Z1467,Z1467⟩,⟨Z2594,(R Z6620 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u71 Z381 71),Z3599,(R Z7374 u104 104),(R u71 Z381 71)⟩,⟨Z1031,Z5040,Z1031,Z1031⟩,⟨(R u27 Z1558 27),Z5717,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2804 u102 102) u117 117),Z6805,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u44 Z578 44),Z3854,(R Z7482 u111 111),(R u44 Z578 44)⟩,⟨Z1136,Z5187,Z1136,Z1136⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5848,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u57 Z2948 57),(R Z6924 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z711,(R Z4826 u8 8),(R (R Z7607 u104 104) u111 111),Z711⟩,⟨Z1254,Z5368,Z1254,Z1254⟩,⟨(R (R Z2379 u102 102) u109 109),Z6224,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3207,Z7023,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z7290 u119 119),(R u1 Z92 1)⟩,⟨Z906,Z4958,(R Z7783 u99 99),Z906⟩,⟨Z1501,Z5533,Z1501,Z1501⟩,⟨Z2651,(R Z6722 u99 99),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z437 65),Z3690,Z7405,(R u65 Z437 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5083,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1606,Z5743,Z1606,Z1606⟩,⟨Z2864,Z6828,Z2864,Z2864⟩⟩,⟨⟨Z621,Z3892,Z7509,Z621⟩,⟨(R Z1173 u7 7),Z5269,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2150,Z5970,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6946,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z751,(R Z4856 u8 8),(R Z7638 u111 111),Z751⟩,⟨Z1344,Z5398,Z1344,Z1344⟩,⟨(R u44 Z2440 44),(R Z6317 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3264,Z7182,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z177,Z3491,Z7314,Z177⟩,⟨Z934,Z4986,(R (R (R Z7810 u104 104) u111 111) u119 119),Z934⟩,⟨Z1517,Z5607,Z1517,Z1517⟩,⟨Z2667,Z6758,Z2667,Z2667⟩⟩,⟨⟨Z484,Z3752,Z7428,Z484⟩,⟨Z1099,Z5117,Z1099,Z1099⟩,⟨Z1652,Z5783,Z1652,Z1652⟩,⟨Z2885,(R (R Z6858 u104 104) u111 111),Z2885,Z2885⟩⟩,⟨⟨Z673,(R Z4750 u8 8),(R (R Z7541 u104 104) u111 111),Z673⟩,⟨Z1212,Z5322,Z1212,Z1212⟩,⟨(R u44 Z2226 44),Z6052,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3105,Z6970,Z3105,Z3105⟩⟩,⟨⟨(R Z798 u8 8),(R Z4885 u8 8),(R Z7673 u111 111),(R Z798 u8 8)⟩,⟨(R u91 Z1383 91),Z5417,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2477,(R Z6418 u104 104),Z2477,Z2477⟩,⟨Z3283,Z7209,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3547,Z7339,(R (R Z268 u5 5) u8 8)⟩,⟨Z996,Z5018,(R (R Z7844 u111 111) u119 119),Z996⟩,⟨Z1538,Z5643,Z1538,Z1538⟩,⟨Z2692,Z6782,Z2692,Z2692⟩⟩,⟨⟨(R u27 Z518 27),Z3795,(R Z7457 u99 99),(R u27 Z518 27)⟩,⟨Z1115,Z5144,Z1115,Z1115⟩,⟨(R (R Z1788 u33 33) u39 39),Z5819,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2931 121),(R Z6883 u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z690,(R Z4790 u8 8),(R Z7570 u104 104),Z690⟩,⟨Z1237,Z5344,Z1237,Z1237⟩,⟨(R u44 Z2242 44),Z6090,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3183,(R Z6990 u119 119),Z3183,Z3183⟩⟩,⟨⟨Z818,Z4907,(R Z7699 u99 99),Z818⟩,⟨(R u27 Z1404 27),Z5457,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2562 u34 34),Z6521,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3310,Z7234,Z3310,Z3310⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39938 ok39938)
