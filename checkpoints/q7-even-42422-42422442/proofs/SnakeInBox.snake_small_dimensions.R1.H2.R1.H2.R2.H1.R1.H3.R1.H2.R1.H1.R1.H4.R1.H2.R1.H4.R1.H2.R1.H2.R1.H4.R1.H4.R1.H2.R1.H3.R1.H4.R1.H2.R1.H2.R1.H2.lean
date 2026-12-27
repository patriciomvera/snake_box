import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s35807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249034485) (lf 936852081955274764) (lf 57349)) (node (lf 8412490009117514285188) (lf 774708756306296856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 9371702677753190219800) (lf 12953575609) (lf 12953575609)) (node (lf 8657838161) (lf 123159127523406) (lf 8657838161) (lf 8657838161))) (node (node (lf 84122371432583) (lf 3260675) (lf 7674692301558441803812) (lf 84122371432583)) (node (lf 59927477723149) (lf 13423108168) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 9372062965723380514840) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 8855365002464456196160) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3277117) (lf 7674701321951836094524) (lf 7600770206283894702214)) (node (lf 93696104703966975552176150) (lf 1008922877850550356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192783) (lf 8855446048566051340318) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 950352989393338382) (lf 15906480301) (lf 15906480301))) (node (node (lf 828746454143238280) (lf 3391851) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 102816351084699) (lf 109960827043856) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827033) (lf 8855274919476792344620) (lf 1827033) (lf 1827033)) (node (lf 66528306045013) (lf 7674611221371986198536) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1204363) (lf 70927023726655) (lf 8707601871202370748430) (lf 1204363)) (node (lf 22542605918217) (lf 774708756708950046) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926090784102505085681668) (lf 112160387203096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 9150422830154240180278) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3326221) (lf 7010564480006927826982) (lf 7379382255801213173892)) (node (lf 1958079) (lf 878304194132918326) (lf 1958079) (lf 1958079)) (node (lf 13893197963) (lf 8264916051025648255006) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 8265069196502723313736) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114358941237384) (lf 3375433) (lf 8781713131959281877052) (lf 114358941237384)) (node (lf 9076653869361651826838) (lf 83572547584016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595533) (lf 131952670539816) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 1004406082405629994) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684845205) (lf 3506545) (lf 12684845205) (lf 12684845205)) (node (lf 1548461) (lf 8265006115321614434320) (lf 1548461) (lf 1548461)) (node (lf 5973385289) (lf 9150539918246993887276) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 8560172030501967134728) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10000343173) (lf 70927023808577) (lf 8781695092272004923406) (lf 10000343173)) (node (lf 12416524453) (lf 900827139132686376) (lf 12416524453) (lf 12416524453)) (node (lf 5302198343) (lf 8264979098121896673304) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 8265006138411358617658) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 3293473) (lf 9445534699940041080874) (lf 42334217707533)) (node (lf 1974417) (lf 1080971125435793466) (lf 1974417) (lf 1974417)) (node (lf 114362968260804) (lf 7084369466302363254814) (lf 114362968260804) (lf 114362968260804)) (node (lf 7449976939) (lf 9371954907919625748556) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876933) (lf 3375445) (lf 8781695128555888640080) (lf 10268876933)) (node (lf 11511308769138242289688) (lf 7084261372214724771856) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 132505178546321) (lf 8855337967672552390696) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084186217) (lf 1062965523287736382) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 999903581552427150) (lf 3359103) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405471) (lf 8265069165716397735952) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885001) (lf 136351656640566) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 828743699054886924) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 141304358772929) (lf 6936741473815424745508) (lf 10134610055)) (node (lf 10994736881380117200906) (lf 1008913530458210348) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259970569) (lf 9371846792941266337816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9150666026733141884986) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3260715) (lf 9445795908718429044778) (lf 87420906365067)) (node (lf 11289920813158002606098) (lf 918844288233209928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 8265006123018195828766) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 9372026976508780085344) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282159251) (lf 3440993) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120665752) (lf 8855193839290336739344) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 102762974726248130400632900) (lf 105564659515436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952557) (lf 7674485120582419595272) (lf 17248952557) (lf 17248952557))) (node (node (lf 417827) (lf 13087408144) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 7084261376612771282968) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 136352327729216) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360920) (lf 828755793682972684) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 90119) (lf 16846266557) (lf 1098981670956531724) (lf 90119)) (node (lf 10847144912192706764834) (lf 13087473688) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17248559289) (lf 7379472332187444281368) (lf 17248559289) (lf 17248559289)) (node (lf 123709958062288) (lf 123159530176596) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110511187370119) (lf 3350935) (lf 9002857874867945439268) (lf 110511187370119)) (node (lf 12684992677) (lf 13826023502) (lf 12684992677) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 7379454321087469649950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 8855392024062220468288) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898509) (lf 3375425) (lf 7674728343549600366652) (lf 44531361898509)) (node (lf 101717107957911) (lf 1080987066810892384) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843418185) (lf 9372026940224896368670) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 950352989795991572) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 972878684850667656) (lf 3309933) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150619963546) (lf 123154966773776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728711) (lf 8855337969871575646252) (lf 1728711) (lf 1728711)) (node (lf 16712114419) (lf 7010591485112017682440) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 7158066364012550996100) (lf 115457138711701987074490430) (lf 8707628892800135020558) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 864780749256523806) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 131951596797976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 8265006136212335362102) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3293455) (lf 7231970444888118886438) (lf 7379454317793767399556)) (node (lf 16040386703) (lf 1008906383028650038) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162629) (lf 100066161770526) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 8855392028460266979400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 3375437) (lf 9445804925813288452156) (lf 10403094675)) (node (lf 35737953558553) (lf 7526956208386795044880) (lf 35737953558553) (lf 35737953558553)) (node (lf 114912858284177) (lf 7084387486198430908456) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 1044951123436044330) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1540250) (lf 3277173) (lf 1540250) (lf 1540250)) (node (lf 69823350956091) (lf 7527172381168909221904) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120967257) (lf 9371954890327439704108) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 8560226073697495678984) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221666949) (lf 70926621089889) (lf 8707691946493453205524) (lf 13221666949)) (node (lf 128105521160357) (lf 1080971124227833896) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181895) (lf 7379562404179991855128) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 7527172404258653405242) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270329483274) (lf 3260709) (lf 7010609518202224869418) (lf 9887797121270329483274)) (node (lf 12953428113) (lf 918841539252813888) (lf 12953428113) (lf 12953428113)) (node (lf 1695823) (lf 7379535385880762466334) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 9150539936938691559502) (lf 16040960235) (lf 16040960235))) (node (node (lf 954846693886673028) (lf 3359063) (lf 9445795942803289505896) (lf 954846693886673028)) (node (lf 101717107875993) (lf 8264852992934283558928) (lf 101717107875993) (lf 101717107875993)) (node (lf 8855378520966094717072) (lf 9371864816135868874792) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577380161132323242064) (lf 738665108095467528) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6509813785) (lf 3473791) (lf 6509813785) (lf 6509813785)) (node (lf 140200686117047) (lf 8855391997673941401616) (lf 140200686117047) (lf 140200686117047)) (node (lf 761931) (lf 112162668904506) (lf 761931) (lf 761931)) (node (lf 113643749955258445950812216) (lf 828752495148040204) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 7305658333200028598407) (lf 17248952545) (lf 8707628904894762926116) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 1116999921515298860) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485877768) (lf 9371864807339775852568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 8265042170506912530496) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 3506477) (lf 9445579740334361378866) (lf 9731956871)) (node (lf 133602945163411) (lf 1080973874818842696) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 7822320294045380313118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429720636300764741676) (lf 950362884595482632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1253401) (lf 3539297) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 6715389541134645952528) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 123156845821996) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175145169) (lf 6272631650169745866760) (lf 16175145169) (lf 16175145169))) (node (node (lf 1466531) (lf 878307490117713936) (lf 1466531) (lf 1466531)) (node (lf 4362592317) (lf 7822131139562495524888) (lf 4362592317) (lf 4362592317)) (node (lf 6241820749) (lf 116561655005256) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302006923448) (lf 936842186350477324) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1138821) (lf 16443613373) (lf 1062957271447273484) (lf 1138821)) (node (lf 12282306727) (lf 900827138058944536) (lf 12282306727) (lf 12282306727)) (node (lf 581699) (lf 8264916047727113371672) (lf 581699) (lf 581699)) (node (lf 843877) (lf 131956428636256) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3211529) (lf 8560226089090658467876) (lf 110510650499205)) (node (lf 1400999) (lf 15033983072) (lf 1400999) (lf 1400999)) (node (lf 1663051) (lf 9371702681051725103134) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 9150593972437638709312) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140957193) (lf 3522881) (lf 8560226102284798001212) (lf 1140957193)) (node (lf 101717107859607) (lf 1144037463741677664) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843418129) (lf 7084324435803647606824) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995278) (lf 1004406082002976804) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1269907) (lf 3244399) (lf 1269907) (lf 1269907)) (node (lf 1423172670715281452) (lf 9371765723749927010320) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2023647) (lf 7822338316140471222316) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 7674692286165279014920) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 9445881521099734106334) (lf 7674692289463813898254) (lf 2483101701)) (node (lf 57728185999369) (lf 954870333990141982) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 7822239225953552613400) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 8855364996966898057270) (lf 1990891) (lf 1990891))) (node (node (lf 10403045515) (lf 3424537) (lf 8781496947082539794470) (lf 10403045515)) (node (lf 1581229) (lf 1116992774085738550) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114947140) (lf 112160789856286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 9371954905720602493000) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 3539277) (lf 9445615775728450175038) (lf 1220629)) (node (lf 66524279136281) (lf 8855121781696298680336) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709085556937) (lf 7600923341861002149928) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 1153037514493132842) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080595983) (lf 3408249) (lf 2080595983) (lf 2080595983)) (node (lf 34638576148511) (lf 8855337954478412857360) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120901657) (lf 102266795671606) (lf 8120901657) (lf 8120901657)) (node (lf 17114783927) (lf 9445669789237164769288) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 17249067257) (lf 8707709960891962720276) (lf 1006706695)) (node (lf 15637749897) (lf 878301994438541356) (lf 15637749897) (lf 15637749897)) (node (lf 15503843527) (lf 8855301930079440338968) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 9150503897146556252218) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270727) (lf 3211559) (lf 8707709972986590625834) (lf 43431850270727)) (node (lf 16174817449) (lf 1008911880586788928) (lf 16174817449) (lf 16174817449)) (node (lf 61028197556239) (lf 8264979101420431556638) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 9150666037728258162766) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563219) (lf 3490135) (lf 2080563219) (lf 2080563219)) (node (lf 136902151184553) (lf 92368640737296) (lf 136902151184553) (lf 136902151184553)) (node (lf 696403) (lf 8855446054063609479208) (lf 696403) (lf 696403)) (node (lf 16175194349) (lf 855758700151930888) (lf 16175194349) (lf 16175194349))) (node (node (lf 4362280977) (lf 878285499884830736) (lf 4362280977) (lf 4362280977)) (node (lf 12819325111) (lf 9371954874934276915216) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608356753915930) (lf 131953878499386) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554745) (lf 936838887815544844) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 40134926016521) (lf 141303956119745) (lf 7010564478907416199204) (lf 40134926016521)) (node (lf 24741897609229) (lf 13087719478) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 8855392002071987912728) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 7600977398250670227520) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892722831) (lf 3277107) (lf 7674692312553558081592) (lf 13892722831)) (node (lf 1089973376418857106) (lf 954875282128011340) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1712209) (lf 8265060166213724373022) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 1062965519663857672) (lf 15906726061) (lf 15906726061))) (node (node (lf 3825410057) (lf 3309923) (lf 3825410057) (lf 3825410057)) (node (lf 32439015923739) (lf 7600833256674315042832) (lf 32439015923739) (lf 32439015923739)) (node (lf 1098995421161226388) (lf 6863008545114027376684) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679219) (lf 8560027915313891016712) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773348923201055662114) (lf 1008913528579162128) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8657575999) (lf 9371657641756916432920) (lf 8657575999) (lf 8657575999)) (node (lf 778271) (lf 139651399532616) (lf 778271) (lf 778271)) (node (lf 8255332411) (lf 1153014971685486604) (lf 8255332411) (lf 8255332411))))) (node (node (node (node (lf 1138823) (lf 137455329968316) (lf 1071986461069115404) (lf 1138823)) (node (lf 15503646887) (lf 1080971123154092056) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 100065759117336) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 139654083887216) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3178765) (lf 9445795905419894161444) (lf 110511187435657)) (node (lf 1564839) (lf 17046683683) (lf 1564839) (lf 1564839)) (node (lf 13893214411) (lf 7379472335485979164702) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487591464) (lf 9372062987713613070400) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731956873) (lf 3227973) (lf 9445669817824467091516) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 1144050657881211000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192721) (lf 112161460944936) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 1004406082137194534) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671579275) (lf 3408241) (lf 10671579275) (lf 10671579275)) (node (lf 12953559227) (lf 8264979093723850162192) (lf 12953559227) (lf 12953559227)) (node (lf 2023575) (lf 9371864818334892130348) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 9445579717244617195528) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630618117) (lf 9408965512754617893054) (lf 8707718964792682594318) (lf 4630618117)) (node (lf 11342766217) (lf 1116982328389730334) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 7379535382582227583000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 7379562422871689527354) (lf 1990819) (lf 1990819))) (node (node (lf 909820593553129611) (lf 3473695) (lf 8560226090190170095654) (lf 909820593553129611)) (node (lf 1384593) (lf 900827140340645946) (lf 1384593) (lf 1384593)) (node (lf 130306155323595) (lf 131951999451166) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150634525732254580904) (lf 8855365009061525962828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243039678052057092) (lf 3457359) (lf 8560226106682844512324) (lf 1243039678052057092)) (node (lf 66524279021593) (lf 6346391609265000529936) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709085556881) (lf 9371810772940340330536) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 1062972120223285308) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014032031887) (lf 3506553) (lf 105014032031887) (lf 105014032031887)) (node (lf 11732417495893935570974) (lf 8265060158517142978576) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14564368537) (lf 113261912113206) (lf 14564368537) (lf 14564368537)) (node (lf 70926621139049) (lf 828740400519954444) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 9597689991) (lf 141304358969585) (lf 8707610890496253411364) (lf 9597689991)) (node (lf 10994520700901422022666) (lf 918828892922937388) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535120453701) (lf 7600959361861928157208) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 9150539925943575281722) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593089371192508422) (lf 3326247) (lf 8707718980185845383210) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1080971125838446656) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 7379562407478526738462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 9150666041026793046100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671562903) (lf 3490139) (lf 10671562903) (lf 10671562903)) (node (lf 1116998273120780456) (lf 7527028265980833103888) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728659) (lf 9372026945722454507560) (lf 1728659) (lf 1728659)) (node (lf 16175194321) (lf 1152996279987568648) (lf 16175194321) (lf 16175194321))) (node (node (lf 1297089473536000016) (lf 774708755769425936) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 140200551866527) (lf 6198817661073102192664) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 113262583201856) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 1153011673150554124) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 8781478931584518651940) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 12886237248) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 9150593950447406153752) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 9150503900445091135552) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3277113) (lf 9445579743632896262200) (lf 10671480967)) (node (lf 31339772796967) (lf 1080976073842098252) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523155985) (lf 9150512888952648220702) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057627309) (lf 116011093688332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715094462601) (lf 3228009) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648923) (lf 9371720687753653223440) (lf 103916399648923) (lf 103916399648923)) (node (lf 581655) (lf 9150404810258172526636) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 8707610875103090622472) (lf 16846315699) (lf 16846315699))) (node (node (lf 95119098552453) (lf 1116999919636250640) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575993) (lf 7527028270378879615000) (lf 8657575993) (lf 8657575993)) (node (lf 1826975) (lf 131955086458956) (lf 1826975) (lf 1826975)) (node (lf 2056379) (lf 1062950674377408524) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 90117) (lf 17249034477) (lf 1044938474622779404) (lf 90117)) (node (lf 1026913085091496068) (lf 774702703288090648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17248559295) (lf 94568200896536) (lf 17248559295) (lf 17248559295)) (node (lf 106390194929471084095537232) (lf 131955220676686) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 92918464454791) (lf 3285391) (lf 8560136017098110894116) (lf 92918464454791)) (node (lf 11068532865973856010252) (lf 13422362691) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906121) (lf 92369580261406) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 9150512907644345892928) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3309885) (lf 8560145037491505184828) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1080980471888609364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412305) (lf 9150593953745941037086) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 950362884998135822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972861642219094152) (lf 3457387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001260109995) (lf 112159850332176) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777863) (lf 9150422824656682041388) (lf 1777863) (lf 1777863)) (node (lf 1675405039932162148) (lf 8560054936911655288840) (lf 1675405039932162148) (lf 1675405039932162148)))) (node (node (node (lf 1597579) (lf 115457138711704186634747998) (lf 6936723447322287325198) (lf 1597579)) (node (lf 57727112241189) (lf 10940039198) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 113259898847256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 9371783759039157452854) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3162383) (lf 6936804525309719674918) (lf 7379454313395251101828)) (node (lf 1958031) (lf 864791194952532022) (lf 1958031) (lf 1958031)) (node (lf 15772246155) (lf 8855211861385427648542) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 8855365006862502707272) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 3408201) (lf 9003074060844199149628) (lf 1204243)) (node (lf 9076653868811560468630) (lf 6862873421732043227152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858316945) (lf 136350717116456) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 950363986388828202) (lf 16175194319) (lf 16175194319))) (node (node (lf 12617728148) (lf 3178869) (lf 12617728148) (lf 12617728148)) (node (lf 1564735) (lf 8855301925681393827856) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 9371900847131911159852) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 8707745983091911983112) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074084997) (lf 70927023743073) (lf 9445777878926756741134) (lf 11074084997)) (node (lf 11342749833) (lf 918841537642201128) (lf 11342749833) (lf 11342749833)) (node (lf 6912811079) (lf 8855274908481676066840) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 8855301948771138011194) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887652990688889487364) (lf 3178789) (lf 6936804527508742930474) (lf 9887652990688889487364)) (node (lf 12953428137) (lf 1116999922454822970) (lf 12953428137) (lf 12953428137)) (node (lf 129756332400842) (lf 9150404802561591132190) (lf 129756332400842) (lf 129756332400842)) (node (lf 7315742763) (lf 9150666036628746534988) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295441557) (lf 3391829) (lf 9445777915210640457808) (lf 14295441557)) (node (lf 106115288719529) (lf 7379409277394614468624) (lf 106115288719529) (lf 106115288719529)) (node (lf 132506252353681) (lf 7600977385056530694184) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 1071972722542493758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140077751713934) (lf 3383707) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 8855364976076177129488) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564270233) (lf 139650191573046) (lf 14564270233) (lf 14564270233)) (node (lf 70926621024313) (lf 747687700647411724) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 13355835527) (lf 17249018097) (lf 7010528450110397169700) (lf 13355835527)) (node (lf 12550774955) (lf 1080958479508570156) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 8265060162915189489688) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 9372026955618059157562) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 3309867) (lf 7674674294856513683506) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 927851487487967304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405532717199) (lf 8855301933377975222302) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 9372063005305799114848) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671546503) (lf 3473761) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 9150341744470226436112) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 109962706092076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177937) (lf 8559928836122088685576) (lf 16175177937) (lf 16175177937))) (node (node (lf 1351843) (lf 878301992559493136) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548574) (lf 7379409281792660979736) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1126021966727823514) (lf 139650862661696) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445854497302812360888) (lf 846770192460890124) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 548883) (lf 17248985325) (lf 1153024867290284044) (lf 548883)) (node (lf 10847144904496058220550) (lf 878301993096364056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620231151800) (lf 7527046284777389129752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 131955623329876) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110512261111943) (lf 3482023) (lf 9445579732637779984420) (lf 110512261111943)) (node (lf 15906218149) (lf 14228414548) (lf 15906218149) (lf 15906218149)) (node (lf 8560262138234951729288) (lf 8264898036627138740254) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 9150539929242110165056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973577) (lf 3408193) (lf 8560172059089269456956) (lf 1140973577)) (node (lf 135802102669491) (lf 1080987068958376032) (lf 135802102669491) (lf 135802102669491)) (node (lf 44535388905489) (lf 9372062969021915398174) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574799) (lf 950352990869733412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 972878684850651272) (lf 3342701) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224218816401005428890) (lf 131951059927056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023635) (lf 9150485875051465343020) (lf 2023635) (lf 2023635)) (node (lf 16443662549) (lf 7674674271766769500168) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 115457101795695841518534718) (lf 6936804512115580141582) (lf 1089541)) (node (lf 31338833158153) (lf 878307491057238046) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 136349643374616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 9371810780636921724982) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3326223) (lf 7674692302657953431590) (lf 1006739467)) (node (lf 16040583311) (lf 1008913531129298998) (lf 16040583311) (lf 16040583311)) (node (lf 44535388872717) (lf 102265185058846) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 9150539933640156676168) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3391821) (lf 9445831947411052724284) (lf 12013707411)) (node (lf 66524816023607) (lf 7600743184681767469072) (lf 66524816023607) (lf 66524816023607)) (node (lf 132506252353743) (lf 9371783751342576058408) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 1062965521945559082) (lf 17114718439) (lf 17114718439))) (node (node (lf 12617728148) (lf 3309941) (lf 12617728148) (lf 12617728148)) (node (lf 35738356211743) (lf 7600959357463881646096) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288921) (lf 9150666019036560490540) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 8707800026287440527368) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221798021) (lf 70926621089857) (lf 7231970434992514236436) (lf 13221798021)) (node (lf 128104447385737) (lf 11544059948) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 7527136356769936703512) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 9150485882748046737466) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3309861) (lf 7231970447087142141994) (lf 9887797121270128132100)) (node (lf 16174817453) (lf 927847087293972544) (lf 16174817453) (lf 16174817453)) (node (lf 44535523106831) (lf 7527109338470707314718) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846266603) (lf 8855446074954330406990) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3408215) (lf 9445804950002544263272) (lf 1237015)) (node (lf 136901614297257) (lf 8855148803294062952464) (lf 136901614297257) (lf 136901614297257)) (node (lf 8855446076609906966672) (lf 8265069178910537269288) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577380161132323209296) (lf 765686706262343688) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 4362330129) (lf 3506559) (lf 4362330129) (lf 4362330129)) (node (lf 12953575583) (lf 9371900831738748370960) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 113262180548666) (lf 680011) (lf 680011)) (node (lf 113643749955258445145505848) (lf 846766893925957644) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1122313) (lf 17248952513) (lf 8781415881189735350308) (lf 1122313)) (node (lf 8633913990596238000266) (lf 1144008874291871788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 7822347312344609701912) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 8855337980866691924032) (lf 7047274567) (lf 7047274567))) (node (node (lf 113809185431687) (lf 3162419) (lf 8560145031993947045938) (lf 113809185431687)) (node (lf 837769598262853778) (lf 1117002671837872200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297806) (lf 8855337962174994251806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177963) (lf 1004406080123928584) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677893641) (lf 3162467) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487963) (lf 6862963493724590800912) (lf 33539064487963) (lf 33539064487963)) (node (lf 1098997070630109380) (lf 131952938975276) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248952529) (lf 6936714436824497684488) (lf 17248952529) (lf 17248952529))) (node (node (lf 1351717) (lf 900827137522073616) (lf 1351717) (lf 1351717)) (node (lf 70922862583869) (lf 8264852997332330070040) (lf 70922862583869) (lf 70922862583869)) (node (lf 794719) (lf 123158724870216) (lf 794719) (lf 794719)) (node (lf 9445854496202495295672) (lf 1044928579017981964) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 1204357) (lf 140754267570412) (lf 1153029265336860684) (lf 1204357)) (node (lf 11342766215) (lf 918841536568459288) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 8855211858086892765208) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 136354475212896) (lf 876645) (lf 876645))) (node (node (lf 92919001325701) (lf 3227913) (lf 8707800041680603316260) (lf 92919001325701)) (node (lf 1564843) (lf 16107724912) (lf 1564843) (lf 1564843)) (node (lf 5302231115) (lf 94568603549726) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 9371954901322555981888) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361882121) (lf 3547567) (lf 8707800054874742849596) (lf 44531361882121)) (node (lf 105015642841255) (lf 1117024662070427760) (lf 105015642841255) (lf 105015642841255)) (node (lf 62128917192777) (lf 9150359772062875484200) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 1062972118612672548) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 173727132655674) (lf 7084387473004291375120) (lf 173727132655674) (lf 173727132655674)) (node (lf 1826967) (lf 8265060173910305767468) (lf 1826967) (lf 1826967)) (node (lf 1117027414004498644) (lf 8560136001704948105224) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630585349) (lf 9445881521099733975230) (lf 8560136005003482988558) (lf 4630585349)) (node (lf 11342766245) (lf 1008913529518686238) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 8264961083723387158552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 9150512902146787754038) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3490073) (lf 9002857875967457067046) (lf 13624270987)) (node (lf 1417361) (lf 1144021519950659638) (lf 1417361) (lf 1417361)) (node (lf 100344237589254090412032012) (lf 113260301500446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 9372026963314640552008) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46730922074131) (lf 3359055) (lf 8560226103384309628990) (lf 46730922074131)) (node (lf 35737953443865) (lf 9150269686876188377104) (lf 35737953443865) (lf 35737953443865)) (node (lf 132505178579145) (lf 8265006128515753967656) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1004406083345154104) (lf 1974385) (lf 1974385))) (node (node (lf 2080563215) (lf 3424633) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705591) (lf 9150485859658302554128) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272277) (lf 105565330604086) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 9445777875628221857800) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 17249067249) (lf 9445579723841686962196) (lf 2617319431)) (node (lf 128105521160329) (lf 837764099630121004) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165191) (lf 9150449835259330035736) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 9371864826031473524794) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3227943) (lf 8781496949281563050026) (lf 43432789811215)) (node (lf 16174620817) (lf 1008913531800387648) (lf 16174620817) (lf 16174620817)) (node (lf 61028197523471) (lf 8855274911780210950174) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 9372026966613175435342) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080563207) (lf 3359067) (lf 2080563207) (lf 2080563207)) (node (lf 136902151184537) (lf 6862945479326081286160) (lf 136902151184537) (lf 136902151184537)) (node (lf 1745107) (lf 9150593959243499175976) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 882780298318807048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6509764625) (lf 878288798419763216) (lf 6509764625) (lf 6509764625)) (node (lf 140200551866551) (lf 9150666003643397701648) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 139650460008506) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 1044925280483049484) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 40134926082057) (lf 141303419248833) (lf 8560090981101837107236) (lf 40134926082057)) (node (lf 59926403964965) (lf 12483584058) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 9150539907251877609496) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 7822338327135587500096) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3424567) (lf 8560136028093227171896) (lf 10671480971)) (node (lf 8929061901273685835922) (lf 954875284275494988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 8855355976573503766558) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177957) (lf 116009482878988) (lf 16175177957) (lf 16175177957))) (node (node (lf 84628054252196339615170568) (lf 3342691) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 8264916043329066860560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729159) (lf 7379517379178834346028) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 8707601867903835865096) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274378863047984037892) (lf 1080953530431176720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575929) (lf 92369177608216) (lf 4362575929) (lf 4362575929)) (node (lf 1843423) (lf 113263388508236) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 846774590507466764) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204359) (lf 140753864851644) (lf 1153051255569743884) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1116999920173121560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 102264782405656) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 139654620758136) (lf 942187) (lf 942187))) (node (node (lf 110512261177481) (lf 3195149) (lf 6567806593440074252326) (lf 110512261177481)) (node (lf 1368207) (lf 17046986878) (lf 1368207) (lf 1368207)) (node (lf 15772262603) (lf 7527046288075924013086) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205353373736) (lf 7600977402648716738632) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114908697059465) (lf 3260741) (lf 8707908141265799938108) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 5829855753602429288464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 101553901283135817486237712) (lf 113260972589096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194347) (lf 950357389318963242) (lf 16175194347) (lf 16175194347))) (node (node (lf 12550660251) (lf 3441009) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 7379562399781945344016) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002143725928598) (lf 8855364991469339918380) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800691) (lf 7674701293364533772296) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 8560226076996030562318) (lf 2483200005)) (node (lf 15637749927) (lf 1116999920575774750) (lf 15637749927) (lf 15637749927)) (node (lf 8412670170696942895236) (lf 7527109335172172431384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 7527136375461634375738) (lf 1597603) (lf 1597603))) (node (node (lf 24740152582155) (lf 3490079) (lf 8707908129171172032550) (lf 24740152582155)) (node (lf 1974441) (lf 918841538850160698) (lf 1974441) (lf 1974441)) (node (lf 130305886871749) (lf 136350046027806) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579047833768) (lf 9150512914241415659596) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1243039678253408260) (lf 3490127) (lf 8707800059272789360708) (lf 1243039678253408260)) (node (lf 11511056563710617518104) (lf 86871082516496) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 132505178579089) (lf 7527172394363048755240) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202601) (lf 1153037515701092412) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 999886538786652302) (lf 3187075) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11732696719620923932726) (lf 8855355968876922372112) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101272265) (lf 116560447045686) (lf 15101272265) (lf 15101272265)) (node (lf 66528440295481) (lf 846754799297871884) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10134560903) (lf 141304358969569) (lf 8781397866791225835556) (lf 10134560903)) (node (lf 10994736881380184383522) (lf 918841537910636588) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729259986953) (lf 7822320290746845429784) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8855446063959214129210) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593097067841052682) (lf 3162411) (lf 8560172049193664806954) (lf 9961593097067841052682)) (node (lf 63225878470707) (lf 1116999922857476160) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929432590) (lf 7527136360068471586846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 9372026969911710318676) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3318163) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 7600815242275805528080) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1744981) (lf 9372062974519473537064) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 6789041405042750504968) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 303139) (lf 774698305241579536) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 6346391613663047041048) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 116561118134336) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 765703198936973324) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 79791760605869319544422404) (lf 3195139) (lf 9445561718239270469668) (lf 79791760605869319544422404)) (node (lf 33538124849165) (lf 12885450816) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906181) (lf 9371954879332323426328) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 9371864829330008408128) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3391803) (lf 8707718987882426777656) (lf 113810124955783)) (node (lf 34638441930791) (lf 1117004870861127756) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412361) (lf 8855392005370522796062) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 122608163454988) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094446217) (lf 3260777) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393267) (lf 100065222246416) (lf 138001394393267) (lf 138001394393267)) (node (lf 974871) (lf 9371765739143089799212) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 6789167505832317108232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692598437) (lf 1144021517400522768) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601592) (lf 7822176175558769311768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 136353133035596) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 1153022668266995724) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 155653) (lf 17249034429) (lf 1062952873400696844) (lf 155653)) (node (lf 1026915284114751620) (lf 878296495538143256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559225) (lf 6715389545532692463640) (lf 12953559225) (lf 12953559225)) (node (lf 141302345441489) (lf 136353267253326) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110510650499207) (lf 3293443) (lf 8707709969688055742500) (lf 110510650499207)) (node (lf 11611234469) (lf 13423370312) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 6862945487022662680606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 9371873836529263165504) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9346855575561) (lf 3211583) (lf 8707718990081450033212) (lf 9346855575561)) (node (lf 105015777091763) (lf 1117009268907638868) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843434513) (lf 9371954882630858309662) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1004406080526581774) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850667668) (lf 3178861) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010609527555859234970) (lf 113259361976336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023641) (lf 7527172396562072010796) (lf 2023641) (lf 2023641)) (node (lf 13724918087124272316500) (lf 7674647250169005228040) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1335443) (lf 115457138711704186634616894) (lf 8707610878401625505806) (lf 1335443)) (node (lf 31338833174537) (lf 13087522846) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 116558433779736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 7379562420672666271798) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 3211535) (lf 8707691956389057855526) (lf 7379454317793297612932)) (node (lf 16040583339) (lf 918841538581725238) (lf 16040583339) (lf 16040583339)) (node (lf 8634004080183119200394) (lf 9150359766565317345310) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 9150512912042392404040) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422724115) (lf 3424585) (lf 9445795918614033694780) (lf 3422724115)) (node (lf 1515577) (lf 7084234350616960499728) (lf 1515577) (lf 1515577)) (node (lf 123709085573321) (lf 139649252048936) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 950367284923760682) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1261716) (lf 3195253) (lf 1261716) (lf 1261716)) (node (lf 35738356244535) (lf 9150449830861283524624) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 8855446056262632734764) (lf 5973385241) (lf 5973385241)) (node (lf 17114800375) (lf 8781532959386884407304) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13221568645) (lf 70927023743041) (lf 6936714443421567451156) (lf 13221568645)) (node (lf 15637749925) (lf 1008898686447255592) (lf 15637749925) (lf 15637749925)) (node (lf 4899528711) (lf 9150422813661565763608) (lf 4899528711) (lf 4899528711)) (node (lf 7047258181) (lf 9150449853951027707962) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797105876965343236) (lf 3195173) (lf 8707691958588081111082) (lf 9887797105876965343236)) (node (lf 11611218065) (lf 1144021520219095098) (lf 11611218065) (lf 11611218065)) (node (lf 129756131049668) (lf 9371765731446508404766) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449960491) (lf 9372026965513663807564) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 3473749) (lf 9445795929609149972560) (lf 117108257235077)) (node (lf 106115288719513) (lf 7526983229984559317008) (lf 106115288719513) (lf 106115288719513)) (node (lf 8855446076609906966728) (lf 8265060171711282511912) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084153425) (lf 1004417079266902084) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2080579601) (lf 3408255) (lf 2080579601) (lf 2080579601)) (node (lf 12953575607) (lf 9150512881256066826256) (lf 12953575607) (lf 12953575607)) (node (lf 16711884953) (lf 105565599039546) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950943320) (lf 765702099425329164) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 11208417415) (lf 17249018081) (lf 7674611236765148987428) (lf 11208417415)) (node (lf 11611234443) (lf 1080971124496269356) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 8855355973274968883224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 9372062984415078187066) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 3326251) (lf 8560136024794692288562) (lf 113809185431691)) (node (lf 102816619585683) (lf 954873085252239432) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 9150449838557864919070) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 9372063014101892137072) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12282224791) (lf 3490145) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 9371702673355143708688) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 112161729380396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314385) (lf 7674512142180183867400) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1368227) (lf 878304191582781456) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 7526983234382605828120) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 112163608428616) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812229816) (lf 855777391849848844) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248985277) (lf 1062953972912341004) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 878304192119652376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 7600833261072361553944) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 136353669906516) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 84122371432581) (lf 3514795) (lf 8707718976887310499876) (lf 84122371432581)) (node (lf 15906349229) (lf 14228676692) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769480) (lf 8855193846986918133790) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 9371900858127027437632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3440961) (lf 8707746011679214305340) (lf 44531361898505)) (node (lf 105015777091735) (lf 1117015863829921888) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192781) (lf 94569274638376) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 846766895469658148) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3959676955) (lf 3162479) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 136349106503696) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 9371846803936382615596) (lf 1728663) (lf 1728663)) (node (lf 16712114405) (lf 8707691939896383438856) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 872488965) (lf 141304358953199) (lf 8707691943194918322190) (lf 872488965)) (node (lf 57728185999397) (lf 900827138461597726) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 139648178307096) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 9150485880549023481910) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3277077) (lf 8560136018197622521894) (lf 2885787659)) (node (lf 1071961176328683662) (lf 1080963977066709046) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 59928820162573) (lf 105563719991326) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 8855446071655795523656) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013723795) (lf 3457357) (lf 7674728344649111994430) (lf 12013723795)) (node (lf 31339772715033) (lf 7822104113566684741648) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709085573265) (lf 7379562412976084877352) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 1071972721200316458) (lf 16040911055) (lf 16040911055))) (node (node (lf 1540244) (lf 3252619) (lf 1540244) (lf 1540244)) (node (lf 69823350956087) (lf 7822320286348798918672) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901705) (lf 9372026947921477763116) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 8781587002582412951560) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 882795696851320965) (lf 70926620958785) (lf 7674692292762348781588) (lf 882795696851320965)) (node (lf 12416524425) (lf 13087637548) (lf 12416524425) (lf 12416524425)) (node (lf 15503794375) (lf 7600923333064909127704) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 7600977394952135344186) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270329483268) (lf 3326245) (lf 7674692304856976687146) (lf 9887797121270329483268)) (node (lf 16174653585) (lf 954868685058244672) (lf 16174653585) (lf 16174653585)) (node (lf 61028331806735) (lf 7600896314765679738910) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 9150593980134220103758) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080579607) (lf 3424599) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297241) (lf 9150296708473952649232) (lf 136901614297241) (lf 136901614297241)) (node (lf 8855446076609906933904) (lf 8855392010868080934952) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577380161132188991568) (lf 828737101985054728) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 6509813777) (lf 3539327) (lf 6509813777) (lf 6509813777)) (node (lf 17114341567) (lf 8855446040869469945872) (lf 17114341567) (lf 17114341567)) (node (lf 1007699) (lf 116560715481146) (lf 1007699) (lf 1007699)) (node (lf 113643749955257345633878072) (lf 855774093314916364) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 22541666230281) (lf 17248821441) (lf 9445498667844487168036) (lf 22541666230281)) (node (lf 1417261) (lf 1144021519279570988) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 8855364980474223640600) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 9150485886046581620800) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 3195187) (lf 9445588747533616136242) (lf 10671497359)) (node (lf 1089973376620322978) (lf 1144024269602144328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125265038) (lf 9150485867354883948574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 950373879711924232) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825410069) (lf 3195235) (lf 3825410069) (lf 3825410069)) (node (lf 67624059232307) (lf 7379472327789397770256) (lf 67624059232307) (lf 67624059232307)) (node (lf 972894631594852500) (lf 136350985551916) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107210014928) (lf 7231862342004387381256) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 55528088969221) (lf 918841536031588368) (lf 55528088969221) (lf 55528088969221)) (node (lf 4362592313) (lf 8855148807692109463576) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 131954818023496) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 1062942977795899404) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 140754267570364) (lf 1062963868517138444) (lf 1335429)) (node (lf 100616656707719) (lf 954870333587488792) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 9150359763266782461976) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 139653010145376) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 3293449) (lf 8707908128071660404772) (lf 110511187370117)) (node (lf 1400975) (lf 16644333688) (lf 1400975) (lf 1400975)) (node (lf 7181279307) (lf 6715389548831227346974) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 9150666030031676768320) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3178821) (lf 8781587031169715273788) (lf 5435957261)) (node (lf 100617327796375) (lf 1144046257687216240) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750363153) (lf 105564391079976) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541540430) (lf 950352991003951142) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1532059) (lf 3342703) (lf 1532059) (lf 1532059)) (node (lf 173726931304492) (lf 7379535378184181071888) (lf 173726931304492) (lf 173726931304492)) (node (lf 2023623) (lf 8855355984270085161004) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 8707709954294892953608) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 9445881521099197104318) (lf 8707709957593427836942) (lf 1409392645)) (node (lf 92919941079177) (lf 1080953531370700830) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 9371765728147973521432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 9371954895824997842998) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3359007) (lf 9445579733737291612198) (lf 11476885643)) (node (lf 1974445) (lf 864793393975787578) (lf 1974445) (lf 1974445)) (node (lf 100344827939109294114897932) (lf 116558836432926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 9372062992111659581512) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46730922074117) (lf 3408207) (lf 9445777905315035807806) (lf 46730922074117)) (node (lf 66524816023593) (lf 9371630615761105649680) (lf 66524816023593) (lf 66524816023593)) (node (lf 114912724066449) (lf 8855301938875533361192) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 936849883133509688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4228112399) (lf 3449251) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705567) (lf 9371846788543219826704) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 109963377180726) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968363702) (lf 8781713103371979554824) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2617368583) (lf 17249067233) (lf 6272640672762163413028) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 878304193461829676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486430125394151096454) (lf 9371810764144247308312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 9150512904345811009594) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3260711) (lf 9002857878166480322602) (lf 9961376916589078724614)) (node (lf 16174817425) (lf 1080969474624847936) (lf 16174817425) (lf 16174817425)) (node (lf 100949364644900102929465414) (lf 9150422816960100646942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 9372062995410194464846) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 3391835) (lf 3691241495) (lf 3691241495)) (node (lf 136901614182553) (lf 7084306408210998558736) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728707) (lf 9371954888128416448552) (lf 1728707) (lf 1728707)) (node (lf 16175194345) (lf 936823494652559368) (lf 16175194345) (lf 16175194345))) (node (node (lf 6510092313) (lf 756694357259911184) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 9372026932528314974224) (lf 12819325087) (lf 12819325087)) (node (lf 1826971) (lf 109964048269376) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 1062939679260966924) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 79790579942186610048679940) (lf 9482770504547611443392) (lf 6936804524210208047140) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 13087752250) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 9371900836136794882072) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 8265060184905422045248) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3178809) (lf 8707709980683172020280) (lf 113810124955787)) (node (lf 1499191) (lf 1008918477656555596) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 9150503881753393463326) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 122606552645644) (lf 16175177933) (lf 16175177933))) (node (node (lf 84122774184073) (lf 3178857) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559987) (lf 8855211853688846254096) (lf 105016045559987) (lf 105016045559987)) (node (lf 974937) (lf 7527091331768779194412) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 6936723444023752441864) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348921001831055364) (lf 1080971122617221136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 70922862567481) (lf 6862945483724127797272) (lf 70922862567481) (lf 70922862567481)) (node (lf 1827023) (lf 116561923440716) (lf 1827023) (lf 1827023)) (node (lf 2056435) (lf 846777889042399244) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 6272631653468280750094) (lf 1335431)) (node (lf 1384489) (lf 1144021517937393688) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 105563317338136) (lf 55530505183301) (lf 55530505183301)) (node (lf 106994141370981130044981282) (lf 7084387493895012302902) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3244301) (lf 6936741474914936373286) (lf 110512261243017)) (node (lf 1958055) (lf 17046683715) (lf 1958055) (lf 1958055)) (node (lf 13758980235) (lf 7600833264370896437278) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 8265060189303468556360) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940559) (lf 3293509) (lf 8781695117560772362300) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 6198790635077291409424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912858317001) (lf 116559507521576) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 950360687853895722) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550627475) (lf 3457393) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 7527136352371890192400) (lf 1548475) (lf 1548475)) (node (lf 1777753) (lf 9150512896649229615148) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 8707718961494147710984) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630683653) (lf 70927023808625) (lf 8781587005880947834894) (lf 4630683653)) (node (lf 128105521160359) (lf 1144021518340046878) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 7600896311467144855576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 7600923351756606799930) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42332338626571) (lf 3522847) (lf 6936777505910978658346) (lf 42332338626571)) (node (lf 1581201) (lf 954870335869190202) (lf 1581201) (lf 1581201)) (node (lf 130306155323589) (lf 139648580960286) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 8855446073854818779212) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268876947) (lf 3211601) (lf 9445669822222513602628) (lf 10268876947)) (node (lf 11511308769138242404392) (lf 6715326490739862650896) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 132506252353737) (lf 7822320299542938452008) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 1153044112770859068) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459926) (lf 3219847) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405495) (lf 9371864802941729341456) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711950553) (lf 123157516910646) (lf 16711950553) (lf 16711950553)) (node (lf 70926621122665) (lf 855761998686830604) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11208302727) (lf 141304358969537) (lf 6567806592340562624548) (lf 11208302727)) (node (lf 10994736873683535806474) (lf 927836092177694764) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 8855337958876459368472) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 9150593969139103825978) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593097067841052678) (lf 3195179) (lf 8707908131370195288106) (lf 9961593097067841052678)) (node (lf 11289668611578869858322) (lf 1144019869408149568) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858300615) (lf 7600923336363444011038) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722712141) (lf 9372062998708729348180) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12282175639) (lf 3375457) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628641944) (lf 7822176171160722800656) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 64327403610181) (lf 100067101294636) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 6936615357632695353352) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 319523) (lf 878296495001272336) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 86871619387416) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 123158187999296) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 846767993437601804) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 7010609514903689986084) (lf 79791760605869320014209030)) (node (lf 59927477723173) (lf 13087801408) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 9150666008041444212760) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 7822347334334842257472) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3178813) (lf 8707908139066776682552) (lf 13892706439)) (node (lf 34638307680295) (lf 1144026468625399884) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843434569) (lf 9150539910550412492830) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 129756532932620) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007061) (lf 3309929) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399583387) (lf 102264245534736) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038938879508502) (lf 7084387488397454164012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 6936741458422261956616) (lf 2007157) (lf 2007157))) (node (node (lf 774711505958748292) (lf 878288798956634136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691421881) (lf 8264898033328603856920) (lf 106115691421881) (lf 106115691421881)) (node (lf 8657838173) (lf 139651667968076) (lf 8657838173) (lf 8657838173)) (node (lf 17114816747) (lf 855787287454646284) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 548869) (lf 16846332141) (lf 1071960072789655564) (lf 548869)) (node (lf 10846928731713944436742) (lf 10939990040) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17248559293) (lf 6862963498122637312024) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564909264) (lf 139651802185806) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92919001325703) (lf 3318163) (lf 8781496945983028166692) (lf 92919001325703)) (node (lf 15906218155) (lf 13825761358) (lf 15906218155) (lf 15906218155)) (node (lf 7969930299079227113608) (lf 7084306415907579953182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 8265096213702441074752) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3350935) (lf 9445588753031174275132) (lf 1140973581)) (node (lf 101717107957927) (lf 1144030866671910996) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 9150666011339979096094) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 1004417075643023374) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7969822186296669536392) (lf 3244397) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150620029098) (lf 116557896908816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777815) (lf 8265042159511796252716) (lf 1777815) (lf 1777815)) (node (lf 1675405039932047444) (lf 6936804508817045258248) (lf 1675405039932047444) (lf 1675405039932047444)))) (node (node (node (lf 1597587) (lf 115457138711704186097745982) (lf 6936741461720796839950) (lf 1597587)) (node (lf 57728185999399) (lf 878304192522305566) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 123155503644696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 7600923349557583544374) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 3244303) (lf 7010609516003201613862) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 954870335600754742) (lf 16040419471) (lf 16040419471)) (node (lf 1679437) (lf 9371720695450234617886) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 8265096218100487585864) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3457353) (lf 9003083068043453907004) (lf 10134659219)) (node (lf 35737953558569) (lf 7379382255796850196496) (lf 35737953558569) (lf 35737953558569)) (node (lf 132505178595529) (lf 7822239234749645635624) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718443) (lf 950373881993625642) (lf 17114718443) (lf 17114718443))) (node (node (lf 12617728148) (lf 3228021) (lf 12617728148) (lf 12617728148)) (node (lf 35738356244511) (lf 9371810759746200797200) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 9150593961442522431532) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 9445615746041636225032) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074183301) (lf 70927023611969) (lf 6789167512429386874900) (lf 11074183301)) (node (lf 101716168319113) (lf 1008913530189774888) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912860231) (lf 9371783742546483036184) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 9371810782835944980538) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 9445561721537805353002) (lf 81000834017446539126980612)) (node (lf 16174653609) (lf 900827140743299136) (lf 16174653609) (lf 16174653609)) (node (lf 129756332400836) (lf 7084387480700872769566) (lf 129756332400836) (lf 129756332400836)) (node (lf 109412288176133265261412394) (lf 9372062994310682837068) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14295408773) (lf 3490133) (lf 9445804936808404729936) (lf 14295408773)) (node (lf 136902151184567) (lf 7600770206279531741200) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265082710607389065360) (lf 8855355982071061905448) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111225898279995991999184976) (lf 1044951125180874820) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 4362330137) (lf 3441023) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372703) (lf 9371873810140984098832) (lf 106115691372703) (lf 106115691372703)) (node (lf 9150593986187708924056) (lf 109963645616186) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 113643749955258445950943288) (lf 801730896981164044) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13356032135) (lf 17249018049) (lf 8560054952304818077732) (lf 13356032135)) (node (lf 12550758539) (lf 1116987276527599660) (lf 12550758539) (lf 12550758539)) (node (lf 99135164195684672269221896) (lf 9150503878454858579992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 7527172407557188288576) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3391789) (lf 8707709977384637136946) (lf 87420906365063)) (node (lf 133603213631667) (lf 1008916280780783688) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 9371810767442782191646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 950352988990685192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159239) (lf 3514795) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 94567664025616) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311307415701) (lf 116559775957036) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952553) (lf 8707529810309797806088) (lf 17248952553) (lf 17248952553))) (node (node (lf 1400995) (lf 864780748316999696) (lf 1400995) (lf 1400995)) (node (lf 35738356260921) (lf 7600770210677578252312) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321741) (lf 113263120072776) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 882798990016725004) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1106053) (lf 17248919741) (lf 1044942872669356044) (lf 1106053)) (node (lf 10847144912192639614982) (lf 878307490654584856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 7822194189957278826520) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 139652204838996) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92918464454789) (lf 3178761) (lf 8560172045895129923620) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 15033720928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443753096) (lf 9150341752166807830558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 8855446067257749012544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957263) (lf 3473729) (lf 9445615774628938547260) (lf 5435957263)) (node (lf 135802505339063) (lf 1117015865977405536) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750395921) (lf 6862963506918730334248) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573222) (lf 950362886474530852) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302683) (lf 3211631) (lf 1302683) (lf 1302683)) (node (lf 35738222026797) (lf 139647641436176) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827015) (lf 7600977387255553949740) (lf 1827015) (lf 1827015)) (node (lf 16712114389) (lf 7231970428395444469768) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1409359877) (lf 141304358887615) (lf 7231970431693979353102) (lf 1409359877)) (node (lf 57727112224777) (lf 918841536971112478) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 7379517368183718068248) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 9150503894947532996662) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3293461) (lf 8707709970787567370278) (lf 2885804043)) (node (lf 1417385) (lf 1080971125167358006) (lf 1417385) (lf 1417385)) (node (lf 59928551661581) (lf 109961766567966) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 9150593976835685220424) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013756563) (lf 3490125) (lf 8560172060188781084734) (lf 12013756563)) (node (lf 66524279136297) (lf 8264825971336519286800) (lf 66524279136297) (lf 66524279136297)) (node (lf 132505178595473) (lf 7527136365566029725736) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 1098994318964588586) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 8265042144118633463824) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973286937) (lf 9372062976718496792620) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 9002947931467330224136) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 70926084087873) (lf 8560136008302017871892) (lf 1105927)) (node (lf 15637881001) (lf 819749701120606252) (lf 15637881001) (lf 15637881001)) (node (lf 13490512007) (lf 8265006119719660945432) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 8855355991966666555450) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3162407) (lf 8560136020396645777450) (lf 1171471)) (node (lf 12953395345) (lf 954870336271843392) (lf 12953395345) (lf 12953395345)) (node (lf 43435743043599) (lf 7822257243650597011486) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 9371954909019137376334) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 3473751) (lf 3691192343) (lf 3691192343)) (node (lf 106115288604825) (lf 9371657637358869921808) (lf 106115288604825) (lf 106115288604825)) (node (lf 8855446076609772716176) (lf 9150539916047970631720) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 846751500762972168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092319) (lf 107212584542232) (lf 6510092319) (lf 6510092319)) (node (lf 140200686117023) (lf 9150593946049359642640) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 123157785346106) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 882795691481792524) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 40133852274697) (lf 141303956250849) (lf 6936777502612443775012) (lf 40133852274697)) (node (lf 33538124898341) (lf 12215148598) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 9150512885654113337368) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 9371846814931498893376) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124972175) (lf 3227955) (lf 7231970454783723536440) (lf 113810124972175)) (node (lf 1089971177395601554) (lf 927853686511222860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 9371846796239801221150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726093) (lf 1004417075240370184) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759285257) (lf 3228003) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 7527046280379342618640) (lf 34638576115755) (lf 34638576115755)) (node (lf 1098997070630109332) (lf 139649520484396) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1990771) (lf 7674584199774221926408) (lf 1990771) (lf 1990771))) (node (node (lf 10773096719422698307588) (lf 1008895936393117712) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 70922862583865) (lf 9150296712871999160344) (lf 70922862583865) (lf 70922862583865)) (node (lf 1040479) (lf 136352864600136) (lf 1040479) (lf 1040479)) (node (lf 8523833403) (lf 1071950177184858124) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597573) (lf 140754267504828) (lf 1062977062656868364) (lf 1597573)) (node (lf 12282290311) (lf 1008913529116033048) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 9371720692151699734552) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 136355548954736) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3326217) (lf 8781713118765142343716) (lf 92919001391241)) (node (lf 1958059) (lf 16644595832) (lf 1958059) (lf 1958059)) (node (lf 5167996939) (lf 6862963501421172195358) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 9372026958916594040896) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957257) (lf 3195205) (lf 9002947960054632546364) (lf 5435957257)) (node (lf 135801968418983) (lf 1144046259834699888) (lf 135801968418983) (lf 135801968418983)) (node (lf 62127843385361) (lf 109962437656616) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584176538450182222) (lf 950362886608748582) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671579283) (lf 3375473) (lf 10671579283) (lf 10671579283)) (node (lf 173727132655660) (lf 7822257235954015617040) (lf 173727132655660) (lf 173727132655660)) (node (lf 1630359) (lf 9150503889449974857772) (lf 1630359) (lf 1630359)) (node (lf 8523817079) (lf 8781496930589865377800) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483134469) (lf 9445881518900173848766) (lf 9445579720543152078862) (lf 2483134469)) (node (lf 12416524455) (lf 1080971123556745246) (lf 12416524455) (lf 12416524455)) (node (lf 7822338331541218279556) (lf 7084387477402337886232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 9372062982216054931510) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3440927) (lf 8707718977986822127654) (lf 13624500363)) (node (lf 1581225) (lf 878307492936286266) (lf 1581225) (lf 1581225)) (node (lf 114912724082885) (lf 123155906297886) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 8265069198701746569292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243006692703223812) (lf 3440975) (lf 9445795919713545322558) (lf 1243006692703223812)) (node (lf 66524816023577) (lf 6198817656675055681552) (lf 66524816023577) (lf 66524816023577)) (node (lf 132506252353741) (lf 9150449844055423057960) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202605) (lf 1062965522885083192) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 86441664369572064459407374) (lf 3473785) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 7600977371862391160848) (lf 69823216672799) (lf 69823216672799)) (node (lf 16711885013) (lf 112162400469046) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 738668406630367244) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4765048839) (lf 17249067201) (lf 6936723459416915230756) (lf 4765048839)) (node (lf 1400875) (lf 900827139401121836) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7527172385566955733016) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8855392020763685584954) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370651179753903570950) (lf 3309863) (lf 9445579735936314867754) (lf 81605370651179753903570950)) (node (lf 1080969475229286544) (lf 1080969471201927232) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 100948774286038799349235726) (lf 9371783745845017919518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 9150593983432754987092) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (node (lf 864792845495894168) (lf 7379454313390888255504) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990867) (lf 9150666016837537234984) (lf 1990867) (lf 1990867)) (node (lf 17248952559) (lf 1062924286097981448) (lf 17248952559) (lf 17248952559))) (node (node (lf 6510092305) (lf 774698303698001936) (lf 6510092305) (lf 6510092305)) (node (lf 17114325179) (lf 9372062961325334003728) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 112163071557696) (lf 1728715) (lf 1728715)) (node (lf 141303956283577) (lf 1071946878649925644) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 8707691955289546227748) (lf 79791760533807327459983364)) (node (lf 59927477723179) (lf 12885426211) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 8855446045267516456984) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8855355995265201438784) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 3211577) (lf 8781496956978144444472) (lf 13892706443)) (node (lf 34638441930803) (lf 1008918479804039244) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843434573) (lf 9371864810638310735902) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 116009885581324) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094462613) (lf 3211625) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399648939) (lf 9150359758868735950864) (lf 103916399648939) (lf 103916399648939)) (node (lf 974919) (lf 7600878308063751618604) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 7674593206973476683784) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348923200854310916) (lf 1116982327450206224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8657575997) (lf 7379454317788934766616) (lf 8657575997) (lf 8657575997)) (node (lf 2089183) (lf 123158993305676) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 855785088431357964) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597575) (lf 70927023792239) (lf 6936714440123032567822) (lf 1597575)) (node (lf 31338833174565) (lf 878294296917508126) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042054213) (lf 109961363914776) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 8264979114614571089974) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3293453) (lf 6936777503711955402790) (lf 6198790635083801870468)) (node (lf 1564815) (lf 17047249022) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 7822194193255813709854) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 8855355999663247949896) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940553) (lf 3342661) (lf 9445777904215524180028) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 6346364587667236257808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573325) (lf 123156577386536) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 950362886877184042) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 3482023) (lf 12550627467) (lf 12550627467)) (node (lf 1581245) (lf 7600923328666862616592) (lf 1581245) (lf 1581245)) (node (lf 6510288981) (lf 8855392013067104190508) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 7674728314962298044424) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630814725) (lf 70927023808609) (lf 9445669792535699652622) (lf 4630814725)) (node (lf 128104447402121) (lf 11274838056) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 7822257240352062128152) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7822284280641524072506) (lf 1876069) (lf 1876069))) (node (node (lf 42332338626565) (lf 3244321) (lf 8560090984400371990570) (lf 42332338626565)) (node (lf 1974465) (lf 1008913531397734458) (lf 1974465) (lf 1974465)) (node (lf 1062963875027697860) (lf 6863008537417445982238) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1925227) (lf 9150593979034708475980) (lf 1925227) (lf 1925227))) (node (node (lf 14295408787) (lf 3244369) (lf 9445777908613570691140) (lf 14295408787)) (node (lf 11511308765289750265880) (lf 6862900443329807499280) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709085524113) (lf 8265042157312772997160) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084202577) (lf 1044951124778221630) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 999903581552459918) (lf 3416479) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 7822347307946563190800) (lf 12953575611) (lf 12953575611)) (node (lf 15101272217) (lf 131953610063926) (lf 15101272217) (lf 15101272217)) (node (lf 70926621122617) (lf 1062927584632881164) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 13355786375) (lf 141304358904033) (lf 6789167521225479897124) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 1008900885470511148) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 9150485864056349065240) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 9371954898024021098554) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593097067773902854) (lf 3244331) (lf 8781713122063677227050) (lf 9961593097067773902854)) (node (lf 11289920815357227327522) (lf 1144021520621748288) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858300559) (lf 7822284265248361283614) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722662989) (lf 9150666047623862812768) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671546515) (lf 3408225) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405433495704) (lf 8264898028930557345808) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 64327135043605) (lf 102266124582956) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 7010402333927667777544) (lf 16175177961) (lf 16175177961))) (node (node (lf 352291) (lf 10939924496) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 6862900447727854010392) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 131954281152576) (lf 1663131) (lf 1663131)) (node (lf 136904835801273) (lf 801734195516096524) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 7231970443788607258660) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 13422362659) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 9372026936926361485336) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 8265069192104676802624) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892837519) (lf 3244349) (lf 9445777902016500924472) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 1008919579315667022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535523123217) (lf 9371900839435329765406) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307497500845) (lf 129757338238988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007049) (lf 3342697) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 105562780467216) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 7600896322462261133356) (lf 1777875) (lf 1777875)) (node (lf 66528306159701) (lf 7231889363602151653384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1026915284316102818) (lf 774702701744513048) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575613) (lf 8855193843688383250456) (lf 12953575613) (lf 12953575613)) (node (lf 8657838169) (lf 116562057658446) (lf 8657838169) (lf 8657838169)) (node (lf 17114816699) (lf 882808885621522444) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p35807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df43c28f8511060bd417d8f9b110e3e4409d8fa9048a19648e082011f3e00ac2af8f55134e1d7c1fa840305ae040c14982a11f023eb43628275015a030c12e88af91d62262443c1e3235504ee8d891c51f161f043218db71eca089c33689a30d2e115c8e687871356221c457813aa3c3104c0258665087104ee8d891c51b6e3d947aa803522aa04ea8e6c55b0abe3e7c8c2c4130096199421d49a3a36247147c587c10c8636dc7b281e312ee21f44d287870abe4612441cf771b6e3d948d891c51f16268c10e82451f52190c3e0866d23c2156c2af8f9f0826012c332843b08ae1a5c4bd888311f247328f0d1e11eed46167cf804b230947866db89a3048a3ea48d891c51f161f04321821d239a23dc43e89a50f0d47368e68f8a934736dc7b291b1238a3e2c8e08f9f0c9a157c8f08fa90f821e1c113866d03ba268c8f3c87923cb233c10451e1a36247760f1865903fd269e7aa8f9f1dda3eac26384af050215c46c848eb9376236a1facf910c9a103c7c58fb107ea1efc3c389a7135221fc44188ff12360e5c213828104ea129c7d58f810d9e1c0a3c2c1dd1b6e3d948d891c51f1604943b882f905c223ac43c8915134647748e08f9f081e193401e855f0f0a10943db87c10f7e115c7d48fb10ece1aea8eed1b1238a3e2c17c81dd0ee236dc7b2812505c223ac43c88f5043a09147d487c1239b455419f4db7a362078c0238db71f56197c10251b391a226f44764db79eaa1b6c02391b1238a078c8ee8f81040a07f48e686230cb21994331823305023e7c2638f91095e46cc7d78f8b1f521f046fd8f771f0a0be46db87a9063e161c3f351dd84f2473636d80472362078c10286651f3e12bc2638d64a363078c136828b05120a147d58f911eaa3e0436180ad239a46c47cf84130cca080c10e8233048209147bb8f8b1f5219b48ee8f6523ce47a421d91e123c947a632084130ab615a47d787c10f0e26944d3887d10fe25dc4c386970dd2115c2538438a3cb104c8f2843ca3cf077c091812b1f0a0da417c825f11be26b447782dca3cb00a48f1c49d0985478600d844f0292170c24651dd9f5219042098f5504da04c401a91dd094e10e421e85b5091a113c8efd17f0355477605686c30dd2476e06591d99312475e4ad889ea3ab16d42b751afa35e236a8e9c89d23a326b448c51b19eaa00e41458fab095e192420782891f220a147c091cd015a1b0c0ef826d03c6474410186230cc63ebc3748985130e21e443f88db1232097c213836306d2157c7c291b11ec947467aa803905163eac2578289050a3e04056826d03c608cc1228f771f5219b48e891af90f246ba8e8cfab1eaa192420780ad0d86077c7c888db12d6097c30e836306d21dbc7c282f1239f04ac09781a2a39b02b436181df04da078c009802b0096011c7cf8f65081e192425780cb1132227443c887f11b6246412f842706c60da42af8f851f5e472e3ba82f0a38b09040f191c11f3e47140ff91c7808e3d947aa802b0026103c0f186230c7e196432f86631f523eac7d784af0abe109c48a891910f221fc467896b113a471c7c091c9815a09e406551c7852e0a541488fad1ec23ddc360866900aa077430e820f0ee20bd41778f84a38b09048e1c1e303f947060f1804b0cca08028dfc987237b26b446346d78c9600ec0fb40b78dae02dc13551bb8eea0ddc17851b986ee3e428dbc663236b1dd41788013040946ce1bb91b182560bc28d7c899019546b643f896f0c3946ae1ba82eb05da004c3118204a35316cc30451a783be015410548b5938622d28d1c6570d65344e32e881297572eac8d18d130a1213cc5e14baba34e344c5d884f71755469e8d38e9f09f23a8a8d3c5110a0a3a6a1facf911f620fd47c551a583d206440ca82f0a347145c28584ff1d71344e5db8bbb09fa2ea2493c0530cda082a459cd130d1a362a446c9b3136a24323b2c765191233b43458cea911726dc4dc888b111a249c45984690af205ca8d0c9b7233f267c493519d8be616ec29f8608a3372f8c5f6868917dd46666578cbb0d1232e2647c01f001e198421d4c8d81ce464a3b2c765191e1a2464647658d1a1a3c68346bd8eca1aee35e861f0d75465e2f985bd10de182a8cac5f30a3e12642745193831e06ea8b9c5f522e546460ee81db03be41528c7c47b08de166a8c6c6d10e61462e0cc8028891f19b41064489891e160c2445189882615a4330843ca30f078c8c2c66504091b4636986d10bc5460e24f85e30da213ba8c0c5c3030d45fe0c88193005145f62e18188a2f7257c34dc9bf12851a6634d86110d3145e624984b2a2ef1284277493b911a24ea8bac5f50896126428e84e8a2e7112c27651718ffe20d28b7c5f30a62181a8b6c7f9103145ae1d081ac927b0d342e28188831722ec4b389ca8303062c2c3818086fb0df405a826a870f245c4de893c870b0e1c2f08384a2d3195435951678dde1bec31e51658de21bf431e5163833606f28b0c73d0e72446a8afc14322bb060c0c2809706b1455e8ab915d1a06072c5e7515d839e075c5a6515799ca3a440e68ba498f331e46728e910392314a63cd1571a06071c63c515b831e06f28accc2b1bc20ca46e0515783aa073c5f751559eca05b47c55153808e08128a8c1df06ce096a8a7c12b05dd45360ed81f29f9f3f3c01b80311ea53f3e7e7802d1ed9) (ReplayFast.packedGroup 6 0x473e1ca81f684bf02b40158f6f006e3e4413781db0ea21bcc3758fad239e1b1490d825ea3cb0e7409c412f827204bc09591e5073a3e428f2c38d034d473e0158f6f1dda3bbc32886471f3e3ea48f9875f0e050e5646389ad11fe0e524d1c02b1ede076c0fb88c31376236c12d82590d8a26360578fad05463d8247ec23704350ba636180ad08de23ac12e41a3849e1f644d14139a46e04e41f28401080a3e6c7c891e51f52093c8e7830906160c1c1a38f7703460ba47d741a383d21dd48e591a503450ba60158f6f03b63bb4777864f072e23fc47e89ad1376231c4c681f705d200fc35d918f1f3d473e0f491cf05d5068e09581a2a3cb04e42048fb1246e07a48f282ed05d61dd40958faf1eca1ef491151e580563dbc323923705ea0c1c7bb866d0446485446189bb00563dbc0ed91e493471e4c1b085b9240a15b209cd239060e3ddc1828f9b05ea48dc0f4802b1ede076c09c82f123963ebc32789a3135348340fb49a380563dbc0ed88c31376233c91d88c9132626a446189bb131a00ac7b7864f0ede18ac311824f243e0ba639987550ebe1d9c7d68fab1f6219bc36088210e1d04e691c83071eee0c147cd830b06120bd491b802b1ede076c0098027024604bc09582e91eca00ec91e8faf23ce48fc2ad8139115a264c46481f71346069a91fc02b1ede1e4c3ec87d706963ea47d882231a1a34541d083eb1f21479e0158f6f03b618fc32a81f71f52230c336822323cd48f60158f6f0076076c32781f71186231c46489bb135a264c467889d115a04e42ad855f1f3e10f432b923b9f5219b41118208887b00ac7b781db1dda3bbc21e843b094e463c7d48223091e00240658f54a47348dc0f4802b1ede076c17682eb0c4618dc3ba8013024604ac7d78f650c9e00ec0fb88c5119226f44c98977115a04e409b855b0abe05a47cf835b06ae10ec3db821d049e08dc22b8fa91eee19b434b523783d200ac7b7922f246b3e04919c2711ea948c66e283b5195948be136802b1ede3bb477780b7245a3e447aa827f1f561b3c404837d0bc548b60158f6f245709ec7aa522980aa083a913c36704b6096430b8009041d21fe39a887ea44b113c01452238ede00ac7b781db0c9e00ec0fb88c9132626a43c15221815a032a90fc6b50f6e1e0a90ec40f0abe109290dc8df243326b446381f6a42b00ac7b781db2429485e1d383a5195145463629150a42b48340f949a380563dbc3278faf00563dbc32589a2a42700ac7b781db242307bc907c02b1ede483601b8f5490ff1b0437246ed91b6233c12d82590c2e0024105447b91fe0e42237c0ad00563dbc7cd81db08de097412c86c306ce3eac1468f9088df230c0158f6f006e3e6c0ed8eed1dde237c43f88ef0dda3ddc0fb81ef0c2a18fc325864f0c8e194410e821f1f563ebc7d48f9f1f161f643af828d0d761ad47c8846f08f618ac317867306ce166c9068f8505fa0b7a906c309025a0bba905c65706b20d84184830b02fa48168c7859b0cea1ae237cc5b50b351bb6461802b1ede00dc7cd92051f521be43768f84a4131f647c552078caa1ada3e7c74f0d6d1bb633b81e500563dbc0ed8eed1dde07dc0f7863f0c96193c328821d1f563ebc7cf8775082618f437686b50d6e1f3c8c7831500ca086a37cd2051f5219dc0f288c300563dbc01b81db06de07dc0f786150c7e192c3278651043a0b7c1718fab1f5e3e7c17a82f7024a086c7c58f65001e1f648c486f90d694816461802b1ede00dc901c1db0c8e07da4bcc06704351fae02491888fc71f8c2c287ea833f26b44bc419d833e06740145201815a1b0c12e489b937a226a8ffc8df2356469a8fec7f9071547ee3628fac90ef21dc006487b90f600328fcc1dd05f60824103866f00aa3eb41538f60a3ef26b44c351f5881e19342af8426a2a7078c8a951f38976178a8f8c3670721080e0f18659040547be0f1820290f321e447e8390a3db104c21e51eb80ce166a8f4c6710d6d473633886b49237246c8e3c9931351471633181ff83c607fa8d7d1af04b946de0f191b6a377187446889bd12d946e67d7898b8256472a444c889131546d64dd88cea363078c0258665040546ae43f88d289cb20447d74063882a018c272867b08a936de8dc8f8093571b0c12d49a78d96221e36685e290fb1de440c4785882e178a102c1e30cc61dd4102801305dd07f6468813b937a2372015c02b046646c48e08f9f03c607fc8e381fc805736dc7b291b1238a3e2c0f18f7703ba00ac7d7866302763e6c17d87851f2207fc102821d048a0044009804b1f523d5433688870412234443e88dd11da269c7c089ab23763e124d5c12505b9269e05682610d86268e4088faa910f3e7c7aa836323963e141b78f8104d61b3c36a82bb1f56131c7d684af0e6a37e23c2c13b1f3600ac7d786632362078c3c2836306ca46d47c24785a3623ddc09d8f9b0f0a3e048e28f8b07ce0bec0ee8297052a3eb47b0866f00aa083c467887911fa0e4a3c2d1b1238a3e2c09d8f9b07ce3ddc0ee83671eaa02b413a839104b223ac47e413b80563ebc09d87849107078c10247859f56198c8d881e3040a012c7aa8f9f098e12bc6b282790f0904ee0158faf02760fd64088f90827704ec1fa878585263e021fac2751ea904ee6db91b1238a45540c08c0280573ddc0ee8db71eca46c48e28f8b03c6)) (q (ReplayFast.packedGroup 6 0x203c21e420980563dbc0ed832d118626ec46788db0412081c30b866f001209747d682971f010cb60158f6f03b607c44078394862f04bc7c582fb00563dbc0ed922d2426230c4dd88cf1b6e47e47c0425f86763e6c173812f1f1600ac7b781db0682087c47b8f771f020a6c7b080af062e3e441f3922d06ce301c12c832d11ba26f4482825e862f04bc7c5802b1ede087c7bb822d1f5219dc4d48fab22a21d7c32986b70b8207a440788110fca1ddc18b82ec868300ac7b783ed1f0248cc1a043ed825e3e2c1f68138887b3d5413f8faa87db07a417380b7067604bc0158f6f11a226f44b68bf322aa04ac23782f11f5e1dbc3bc87770c9e28fc0158f6f03b63bbc1488295052e3ddc7d684eb0cde346c41c861d0e1a34921a0c2e71a190cee7cd833b1f2248b41a0843d1f020fb447bc12f1f1600ac7b7821f05223dda21ed22d025e3e2c1f382e700563dbc0ed8eed1dde0d9c687821f045a3ddc7d4867705363d84057825911ba26f4482843d05ea097a21ecd0f03d235c410d832f0036019c0328d8305e617143bb859a86830adc19d8f91245a04bc7c58f9b07ce0b9c6be83671f020d0410e83eda426230c4dd88cf13150d060978f8b05ce48b41f3802b1ede34446be821f06ce3ddc1488f8086773e6c0978f8b00563dbc1f68fab06763ddc1a0821d045a3ea43af86530cee1adc0f4818122fa04ac0ae82ea868304bc7c5880f1f6205a40f4802b1ede0d0447b89bd134a0604095846f05e23ebc3b7864f087945463af865309cb19dc11d86b4868304bc7c583ef06821efc272433b82d204bc7c5802b1ede087c17d833b11eb076c47a88f91376264c46788c90412081c308800103e90fb60158f6f03b6192c4d4915111f2264c46483ed03e126a60158f6f0c9604bc7c581db043e3ddc14d8f6107da0a447c086c3015e097446f89ad118e26a28a8c3ed00563dbc32581691f3604bc7c581db03e2230c4dd88cf11b6262c7c086c306760bec7bb829b13470c1c7b0498b825e04e47c543ed805624047b7433b87da0cea480c27f1ea911be0f4898a887b1efc3c142e98d8a0c1a173c43d1eee0a6c7b082e71f0202bc21e8f7705d23e4414c826d00563dbc0ed8f9b06ce096446d89bb08de3d52174c43d1eee0b9c7c0829905d110f61738f8104da04bc7c5802b1ede087c21e889f853e3d8402a81db1202082c308861703e2227c183490183b6233c46889bb137a230c46e81f10c260c1a21ec02b1ede087c13681db1f360bec1748f911b6e26ec461921085d309b40158f6f03b60a347d582e91ea90e563258faa8707264c480433d82560c2e0f482ea861304bc7c581e9067a0cec3df91b922a90c1e057825c85cf09b40978f8b00563dbc0ed82871f563d54325803703ee230c4dd88cf0271068e0ed821f041104e60158f6f05220a4c7bb8f9b043e47e2097c1a305ce04bc182813907ca47947c883071eee0bd41b183091f020e040d443099f3600ac7b781db10f236da173c6e902710b9632d881483474794097813905ce0c2c18482e50dd23e441b1839500563dbc7b2803b03b63bb477781f72406193c7d481a31f5d0b968f28f91025e0c1c7bb83051f360bd40158f6f03b60b941c1826d050e3e047aa8db7137611ba1c1c2e523ca3e4409c802b1ede3bb4777843d1f3e0e0c7c0826f1dde3bb409c91e505ca10f47cf83831f0204bc1838f77060a3e6c7c882f500563dbc0ed8db71376230c90789a32406193c7d48faf049e45421c1c0490cba0e041c186cf23e646243818761102945463ec920a887b47947c8812f060e3ddc1828f9b05ea00ac7b781db0ca200fc21e8f8104de268c46189bb1b6f233c46d9226934700ac4438f6e931b00ac7b7826f03b645444c68258887b04bc1838f77060a0b948f2813905ea10f4374d2191ea910f60158f6f007e19447c881db052e0a547d692151ec219bc02a820f119e26ec46181f3043a048416b42e5a3ca3e4409783071eee0c147cd813905ca0c2c18482f503d200ac7b781db1f56192c13e89a31186231c4dd89ad119e236c4c3889d244e3d547c08383087a3e7c25782971f5a1b04374443d80563dbc7aa80371f223eac13e82f5082636dc133843ca39f185c107443d80563dbc0ed80490052013c21e820f0cae19b47d44db78ad220624d1d1e51f2200ac7b7827d0c960ee60ed89a884bf06d41dc41a38caa068a097c13900563dbc12f8fab025e09f41398db6825f00ac7b7812f23ce3ebc327813906c63d5401b91cf1f220ddc4d18f80a39f00ac7b78f55006e04bc8f38faf0c9e04e41b181db239d227e47588c284bf04e444f819504bd479e0f4877505dd227e09781e90ef20bba12fc13900563dbc7768eef04be129c8f98f9f1eaa194401f889f2432479a48ec95b123948660158f6f04e209ec6db51e780563dbc0ed80cb2432227244fc0ad01563e0414a8f6084bf04e41b1825f04da0a3414383891f023d54056920500563dbc01b88e312b6227c061829f020e3d8212fc25f02720ddc7c886cf06fe04bc0f48291052e3ddc90a91e70e05486e8da88c2a42b3eb47cd802b1ede3bbc3af8761057e0aec7d48fb122e2088c1f588211a7148160158f6f03b60a848fd825aa40700ac9018f6e910f076c0fb425f9f023d548f2813906c63bb4777825f240a221c3815205825e07a48f3c62305dd) (q (ReplayFast.packedGroup 6 0x4947cd812f1f0a00ac7b781db0076001c308864b1f5604e414a82911ec23ddc17e80551022202c1078f551f223ec4467827b06ca0fac43c41398076001c0928f9b025e3e140158f6f1f020dbc09c8f6105363ddc12f82fd11be26b40d1425f824a3e6c0978f8506de00ac7b7803b000e192c16e8faa834718540ed81a2827304947cd812f1f0a3e041b7825f1f5a00ac7b7803b000e191c7d4864b1f56076c06780af055a09848a888df11ba1f643ea89ad137a3e2c7d888d3120a208409c425f8076001c30881251f3604bc7c2802b1ede076c14b829d05463e047bb8f6106de0bf402a80af041e07f4130403b824a3e6c0978f8500563dbc0ed861703da3ddc17e825f1f5a0a5c151803b1f023d847d5836f00aa083c46889bd11ba0b764c683f484bf04bc7c281251f361b047d5825f06ca0fd212fc02b1ede076c0f68f770c2e04bc7c281251f360bf43628f81052a3d8402a820f11a226f4476861b05bd096e08380c483db0a4414e91fb1f01001e0928f9b025e3e14003866704b60bd417e82f71eee3e2c14e82371f5a19a47d486550fb21ad415f81ec84b7199c0928f9b025e3e140158f6f03b6096c7d68297053a0a8c7c08f771ec20dbc3368055015e3ea413086550eaa237c4d688d3040e087410f92090d69096e30c81251f3604bc7c2802b1ede076c3378f7705220a6c7c08f6106de02bc13088df135a068e47782de800f04947cd812f1f0a00ac7b781db04be3eac01d8fad000e25cc48388d911ca096c7c0829505223d847bb805505fa083a01dc1251f3604bc7c2802b1ede076c14b829d05463e047bb8f6104b60bf402a88df2356083a003c25f1f5604947cd812f1f0a00ac7b781db000e26f446288dd11da096c7c0829505223d847bb805505fa083c46989ad1322068c7d882dd06ca00ea16ec02b1ede24040978f85024a3e6c1488f7705fa00ac7b781db05ba00140fb425b83b60dbc13989aa827304947cd812f1f0a0bdc09c83ef1f020dbc1dd400784be3eac0928f9b131e001c7d881a390421cdc387400791a204947cd802b1ede001c7d486550ece1f5412d8f8b034613947bb425b8faa1d9c32a825f1f5604947cd812f1f0a00ac7b781db049e1ad433b8f7705fa083c00080551ec20a547c0827304b600ee4068f90800f25dc12f8fab00563dbc0ed873505d620347c882e7000e00fc01d861d1f3e3d943b78661061315a43c942eb80563dbc3db87d70d2608b47c542e7824a3e6c0978f8500563dbc0ed825b04de3e0414a82911ec23ddc02a82fd0446123c90d81f484bf483c0158f6f10223e44915825b825e3e140158f6f024a3e6c1b281db03ee230c4dd88cf11b6096c1848f811eee0a5417e92291ec10826107800904c104960158f6f05263e049198125135a237c18b41ed8fb20d62092c125118e00ac1dc8f6e824b23bc0978f8500563dbc0ed86150c96193c7d58faf03da3d9409282e306d20fd20f7c3fd06b107b60158f6f0c9e3ebc3288f9f03de07b430981db009246242538f55015a46ba0f7c25f00563dbc1498f8103de3eac139820883df0b9c0f78f9085cf0a4c7c0802b1ede09bc104c2931f0200ac44f8f6e83df0a4c7c0812f1f0a00ac7b781db053e0a847b08fad0d8a19bc8d388cf11a226ec4de88c312da20447d7864f0ee207d4003861c83470bec33781a2825f00ac7b78f55006e0c5410481db025e0d8c1bf92191f0207bc46189bb11b64812097c2e7025e3e02173c293041104be1048315025e3e449169213118626ec46d8316825f00ac7b78f55062a082417381e91dda3bbc097812b05d60bc4189877903423ddc2f180b71f0209c444f412f80563dbc7aa81db1eca04bc7d8880f06763eaa196c0b50bc504be10483ff00563dbc7aa82e7025e3e2c1498f8104e20cb219dc27f0dae230c4dd88cf11b60cea196c3f91ac10c5e15091fb00563dbc0ed829f13450c56104812f1f1600ac7b7821f04bf0a647bb420984121ba412f4309852226347c0425f84120c2412f83e506c63e6c173812f1f1600ac7b78eef073206547c8839111fe26b44639213043e3ddc18a829b1ec2070c0da8c928613097c1048309043a0f941b19213118e0e644d6847b1f210c2612f82e71a1a04bc7c581e900563dbc7768eef043e08b47bb8fa90cee086c15f801b00ce019417786230eee1adc35a85c10b35097e173825f061204bc7c58d611aba0c9c686430984be08247cd82e7025e3e2c0158f6f1dde358468683e706660cd410f8f91180635b47bb837b06f205743d4829b03860a746498839075e35ba12fc20906c600ac7b781db043a097c7c083091eee1bb44dd88c324250c2610e825f1f0208241b1802b1ede076c11d8fa90c8e0a747d686c504b6237c4d688c703e1097e1048f9b05ce04bc7c583771f220f9c6b042099f36097c1848f91043a48b490988c7135a23fc0978f8b07ce00ac1048255052247c47c0430980563dbc7cd825f04123ea4323812f04aa087418488c31376236c18b832d1f5600ac7b781db05220a6c7c08f610d860c1a19dc02b1ede076c4c592011f010cb618b825f1f3604bc1738f8b101e3ec41f782b71ac10c5e0158f6f04be04bc7cd820904aa0a4491a430980563dbc0ed920d03e9082610e812f1f1600ac7b7823b1eee0bec47a83171f2208247d883ef061108260158f6f0412) (ReplayFast.packedGroup 6 0x139e2fa84e689db17d427644ef8bea13ba41cc5f7107120c62fb8830906b17dc41a402b80563dba178c1e905e10bce0f482f285df07a417742ed83d20bb28a7c1e9229d24f60ae893c838317e40e041bb8bf206ea0dec5f9037920ce2fb8832906f17dc41b4f8b8b7647da7c0c7f31f150f261e48f80913f1eac44f40b783ce02da8b7c5bb22dd499e014839102ae060a305c5f30b76182a932c83b11f9498e2f9854310d21832930c045098123d63f287e31f561e8c47a525f8262069292ec7f307c23e2a92dc041034934462fc8d10838717e40e1515b8bf2456a92cc44b0a52123292bc4930961495600d8148a4a7482c2335251a4563eb421c524f8bf2063c0b280ed037549362e088630d561f82925c0ed2493066c1ea81bf8bf206fa923c5f702ca0f7c8ad4f9b8aa61e447cd43138f5e0c4a922c7f3025d490e0a381a4a4831bac4d4523f8b32061291ec5f50896166a91dc22920ad06662fc8198a46f1a0c24251f78be648da48cd1f7123124be4b3892ea2f311048bc846706770cec49552398cb21ada073c34108c9038607080e7005148de2988608a46b165c24652338a3e12fa917c91107f548b612f83faa4571fdc3fa863ca453178440c4925936a2492913c63d05c61e8c3f052238de61bac31e4d9389e6364a90fc7f307c23ec290cc5f310d2182a90ac7cb135e27064e185ef13822092909c7ef0bde0ecc3d08824a4231ea41a687e8931b17cc4c6520f8bee1c7c418859501e223da43cc5f9089614a443c520d865e1e643e5412f8bf20f7c097520b926624828d7c4990985158e2a885628ad717e48d7442f8ad61f3c2178702a41317cc30552058d9226a2901c68b0d1e3622900c41b227d47ee2208468a3f31d348f8c9b3136a266a2b7c5b70add479e3d287e4910b00344ad8884a3cb1fe41eb8fb0827317dc09c51d58302473e0c1815d06b146e62cb81829f5f1f2c3858faf136d251e4b38946a36717cc8d7c5bf0c1524ce4e1893280db01b40388c08a35321a430351898772265a8b1c7e1113e0baa7d8c5f71f6115be2a9856e8f9f154c3e751558d1e16b4038844109fe11a27d8c8530e4220d27d7c74b133b267c4ce4fad8dea204a7d5c7a70d3a1f827cfc68b0f953e6e217856a9f1717dc42887a5106515be3c7856e9f0b149c8b94d839b061f2218dc68908d10c6618c859906353e063d886109eef050c0ae85b9030918462fb88570c210f4e344874a82730f4c09c4f65813245f27b0c5f310e626327aac04903593bbe0c18eed811a02046dbd17f0349360e34d89b09afb023404080289a2305940c783db0379343e2fc818f03760fb4070811b0722060a646c55323a923ee4df88fa947f1c9c4d449ab877226ba4a4c9c3129215f24d4c7ab0f5e18f2463c5f7118e0f3c2cc883292271df43e446078be614f42dd86069223244c48849a5939224e64cf893893471bd429d84c2931b150c306498b90da182a4bcc8550c1525ce2d6896f8d121f2a1fac18f07e925962d385130c05250e33b86b6920b01040408901a2fe06a247fc7f5102923f62f985bd0c1523de29784ec91eb1a9431e86eb0fee204a1e0c5f90782458a479c0f122e922f648988bc91e314e430448ef8bc22052476c18f073e06a2470c9b511e522c64da88b091bb1e9c3d1863c91b71fe41ce881484bf097c4e048d38bf205640769192919f17dc1e788330bc206f2463c5f7079e456a45dc7fd0ff618f244fc5570ff61dea43cc0ef09d121c62a9856e8f9f10a42b547778a46126426047758aa615aa376c96712c91ba6364874f000d19f61c881a485bf17dc16f461b8bee0f8439088368153113c2cd40a7814e003c05442eb8d4a0baa30cc6710ca61f3a30ac7050e95184e393872b0c79139642c87a50bee1e243c687f309c918463f9883289cb20c4247c7190e3a18f223dc131035910f60c781a887eb17e41e3816503790b9e2e282e687db058c6464199833203840dd43e78b821aac3f443bb832a06a21bcc5f30b7a0de21dcc9c313810e5637a88168723050409e802886ff17cc16f437b889612321bcc8710c150dde235834192860cee4df8922862f1ffc3d285f710ba0f0c41942df8b7a0b7a18ac15903090c4e338883085d71e942fb869d0c7a1ff438c883085cf05740c242e38f121e3431e42e192ce22ea16fc8650c150b764b289671371097e4e18908841317cc8d441f3807e07ca0fbc5b50ad907b603c88cf1376223a0d1c67f0cfa166a09cc7ff025f1ec44194125a3ce1dd4013863c80cf079433f89788077194c35a400b815e0352003c6530e0500160928f9b025e3e140158f6f03b6001c7d7864f0ee2002c1b1836f1f02079c14a8291052e3d847bb8fad00aa0bf4337820f119e23444dd89bd118623b41708005245e07da005c12f1f0a001c7d7877100563dbc32781251f36076c7768eef00763e0409c8f7703ca0a7414d81ed1f5a3d84057826111be26b446388ef12de0b7c17182f505ee00140058f8b03ee187413986670cd23eac47e8fa922a2019c03287d30fbe166a09cc03b1f0204bc7c280071f5e1dc40158f6f024a3e6c0ed82fd05be23c44c988d511c204e47b082a31f5a1b143378208827302bc02a91cf04c100ee0978f85000e3ebc3b8802b1ede04947cd81db052a0a4414b8f611eee3eb417e80550cde0b7c8d9820e800f)))) (q (q (ReplayFast.packedGroup 6 0x32ea9a8c5e91b054d3e20d8562a69b07145e5534b87320eea9a4c7c905bb0b743014c358f2e1e6461a5347838a2e3212cc0af04b14d16295860ca68714dc30653418bc2069a218c09d069205748be41f78862051c0fb533f8e4220da4e0c9c112b94cf637a84bea67717043558484a673004405052878b424a1a99bc65310354cd6270854ca6671d8c30740a98152136a8b8c7230a43148427543c3a6560e7c42b87f3102e196c2fb8195078645c41c486110d92079c2c5878513514cc638f84e6a65f22ec418532d907a36a2354c6a30d5218f2902d32b073e1fcc42b88170cb618449028834a657215c3f9839f10294ca632d8792a64f1b2431e5325923e2332991c83b24114c8635687e28e4b1ca4392863ca63f197421c531d8d1216b43cb85ef0926110438584d5126e24e498789c90b9a208a98dc4550b354a3e069928e925b158449684b4a54724dc4e392a2a61f25ac492894d0f9611a40a58325261d4c664a589b8a62f1e844a689c6a62b1274262531382b6028a988c59509194c3e0358188a61b112c273530b82ba0622984c15b03054c1e04c8180a4831bcc92053058b0a16640c1530383220692980c5df09854bfe2f081a4a5fb11044dd52858bca167c283841b25094bee0758028a5f3012421d52f78eee126497ac43b0cba130a47ac86311e94bce07980f900514bc6347920ca5df131436d874ca5db0d54975c09703014ba60ac819907da0e42973c8510fe64b963d288308d4f1a9c31e4615819e185427752e3883644ea970c66523d94b7e0ac9192a5bb16640c452db9272258a96cc15903114b5e20c848aa4cf056c93352d58896152a687c1591a1d4b4e395872705c54b463648702a51303ac072839125114b3e1ef81bca59b24e44e48828a59721c440681a6a4b7496c0504377883617a41bb85629b07360c2b252c98d36497c2b152c78bde053c3d0894b1396208a962c4d5134a208a961c0fb23254b062dd8608a57f1df42b052bd8bba131295dc04501414ae63d883df10714ade035848aa56b06541ce87f925614ace02c80a0a5571e5c95543d987b21ffc41940a9927222e2030c06101514ac640b88150bc6196c3668702a55f1f9c3418468a55b4aa424552ab8e16208a954c5950fd14a9e24d863ca54b459c24d84bea5471354950c5cf10454a7e1338388a53b15f48cf8468a53716cc307529988d60d061a085608da31fbc3cb883f1049138e36884e309494a5e22584e8a52b3eac949d22b10294a4624e84c0a51f110426b528d808a10da0b0c16702c145ee8bd8560a51720242f152898eee0694216917ea50f106c2b184b1125b24b44a252858ac61a6c4af860281cf17a420d80e70ac5254e4a989ca927713543a3893b13414a0e40681ac8677119419d84b08637110418d528182be00a293fc587232526d64da848aa4fb02e4014527b8cc210e293cc0cf024149de24c84e6a4eb16f43045273832a0e740d3527181da06ea937c18f03490db61b6895092df1fcc41a4957909225ba442c88512ad49b63f78824a4d703c4276526990aa49a28afc6570871270e1088320937f457c3e2457192d626fc4e184190efa15c28c3c04b230d49a63d891838fe620ca8afc57708c9270e34488490f9926fe492896b0d12212423285770f9526f63f988309377124c26a49b58b2a1f9a4d9c93309a926b60248438933f1264274499584220c624c9c70b09a9260e225848493030104022856c92ff059c4b8c05f0b3505860b08028925312c426a8933125110be2a9842e92db16e48af488b8b5e222a175c85905d504960f4812492cf17d48c148f78bea23da0f9c65103e521fe320887e860f077418349278452249a36bc1db0dad081e0ee820684170774105420f83ba083a12ec1df04b909660ef825884c3077c1304423881e108a212c40f084910862078420884f103c21341f183b607c226bc5ed09ad15962a885648ac315442b046038bd6180a412c5ef104906de2f881b6904f17bc41348238bde208a415c5ef1055136e2f684da89ab17b426a44d98bda13620fac1db03e9254e4b389529297259c4a54893935a224a4aac9bd12a921ee4de887a922f26f448b48c5937a2312363c99f0d8d24b64cf892c929b26d44a6496b936a26ca4acc9bf12b1253e4df894e925726fc49548e7937e239a4a8c9c312a1241e483899492b7241c4bf491f920e247a460c95b118122a64ad88a8912b256c44a48f9932623e2456c993115918764dd861c90ef26ec43b48a39376228a363c9830d8d25664c086c68c3b25ac30e495792e218724aac96d0c3917464ab85d092a725642e8495192a617424a7c9550ba115f64a7857c929b25342be494b92a215f2440c94b0af90036440800ca42319b4106c1dd041925962f589648f9f16d43e751f7831e05640de48298bde20a2189c5f7062523c62f988f0a3eb17149084fb18fe63ec2173c34d05cd07de2a981f692f317dc4bc498b8be6262a8e5c03d23e90ba60ef82e887db17e41f651938bf2464a8bbc1e9239545c62fb91709edf17d48bb4435882610d221dc41308751dee2ab877a86fb079c1be420183c6080210dc1e5043518362f9860c8c1317cc30445718aa615c22b6c5530ad9129620b84a4886f104c21b4439882610e2274c5f509d1183e2f9860e88ab105422a426b83ce09aa275c5f509d5) (ReplayFast.packedGroup 6 0x1b9a9dbc6690c8e4edc9f1c03722994f6e23c91e0a78f247c44b52058b7e23c2876c44109f6135a875c39d07752bc65798af1005143a63cb883d10453a8e7518e9f09f63ae2860c50d2181439627b84fd1d39430628085131d353a8e27a85071d4542fe27384ef0236153a0bac05b02ea3f7a850c5b70f1e1dd284dc41b0a1244ea839c47d0cae011421d49b58b8226d2496c5a1125941c6329865b0fc129562d384fb0c0504a609480b100510f1e0b283c703811dce280870b0ee6208c2ba85770c064b6c26a47739392272c49c86ed09aa15cc30146d58e16264c3d092cc8c2316e4046814503050e060a181a486cf169c28989c08597011432b847d0871049642b87f3073e205c16592050c66189442b87f3106a04943a88703058618441659205073e215c1e4840b0b0a104c7c0877306ba0b660a1856c824b1fcc42b85f70596481420b86110b16178c31288350e02049436a838127b5049638082cb240a005c31288830e021fcc42b839f072a0b2c9028611102a18cc31282d90f5e0f241b381251f8d0e164ce896286cf0b2c90286110fe60e7c42b88150c6618943d783c914ca049416592051f0229a416c839f0c22161442b838514aa262c5308849218243a41b390ec85970b641cf88570fe620d40f481e303ce0b2c7e38721056e41ca165c26d073e18443d788571f020b0c16593e120e141ce5318f8114ce0b641cf86110f5e215c9f08d0d0d1641ca838c39f05b2079c0f4838503c6428484d906f20e24f8a850c2b11a19426e83981e703ca07a4111909b2142427c1b393c6a0e7079c0f4838503c641cc87290eb217e09bc1b393e38562294a901c65d0cc2206a85ecd210d12345a82ec45d1d3d3fce37d88169167343490188b31b553f7e02080a49f8f3f1c7f990bd04f63f7a7f9c26f04e23fca7e3d05d20de09d47e35065a0ca42041389000a0cb09d41378fd09fd343347f4827b20c94f7609582f2a0d306d43b24fed9fda41a47f182731f9541a613c93dc9fdb4014842827121a13f567ea827504f641a27eacfed04de3f52838d07106ce41720f8c22303e10d962d4850d06c9231e3a7803a8dab079c36a88c704d54f7e1cf93d98fe6205a9e8cb0f0d122b9a689c65f27a2080257fcaad15fe2ba42868ae095ff144c2838af8955b2c2c57384fd15fd231e01189a886cb21249a442d990ae0e7c7c0877305b218442c283c906ca48141588a4a86cb104c2b6814327ae102a16cc2bd0c22215c3f98835073e231c13682d927b6205c2c28f810ee62abc68993e306ca4f7c9f390d721920e549ec83c9155a48140f2909d05fa262c5544aad8c22215c3f98835073e231c13682d927b6205c2c28f810ee62abc68993e306ca4f7c9f390d7072a4f641e493e913162ab29f4d0c905fa0a7484e53e790ae1fcc41a839f102e1b240f3826b004648121b2c36506d24f9c13d82971fc94f9e14b9062a7cb147c3074b99a01609c486b48c78fe6215c308839f05b24f6c2c28f810ee6231c9c2814313162c8e5cc8b2303a6072459f53e38d9209b43908702a7c34cdc35a53df84da0dbc7fe827904e24414689907ca7bb09fc83053db873e215c3f98835052e0e129eccf81152a2a5c90253d7856e0d72689c6c90cbe4f444414aaf8f22344c3ba4aad955621245574aa9955a212455442dd85ba1f2a9eac24323854f4e32f81fea7a3005400b89a8a79f16cc904526d8f2e49b29e6c5e70c054f2e2f3850d0c054f2665d879919510c060ee81e106014f1e0f481e7070a29ca45bc8b9127222dc2f880d3088225342e584d6a78b16cc4c553c38b9e13529e0c1c10bbe165c27753bf939224e44c953bda2ca205a8c5c4a1005115f60a381ac832f25ac3e540e1832e03820b1c4d7127215f2070c0e1032e07040df816323154eee4d48836811f038c07480288107064c0c8808f010600a29dcc8bb147f20cc51f8834a76f1a549dac95b11994ece3f789c0a76307145c45341a68220529d7c5870b2e122a9d6c45301d613a29d5ccb109ea32ca591cbdf039a2c8a9d4c6310f254dfe04d937ea74f21ac1ca4197832e057c0de5325a64a108a9d2c18f034d4e8e3808816a7431a5403c939f912a25f29cec4e10a954e6e24984d8a7332f3441e8bd08def1bdc40b528182c64a024c9c509092611044c9539781da06fa9cac52d0c19233e2d185ad18b5218643092090b0a161c4675319a6321f2a9c9c5bb0a7e183a94ec5ed08824a729c8c5390c194e3e07f81bea71b205c40a865b0f264e2e3188702a713064425285e2a70f21b430640a9815206da1ccc1950732069a9c2c39f035924b62f4841b12594e0e0e28c28a70346f444e537f8d5e15042445255801e49529bec04726f7198c4415379802200840a44773a6561fcc30888170ee64ca29b1d3631c254dde3fa8816a6eb4dac40b5373809247b272dc83d1cb54dc62f4856488e311fc238859aa6df19d4339859aa6db20549b5c5e103510aae15584e8a6d314241bb42ab8556139a9b3c6630f254d6e63b935b1a014d9665281c918294d8e61581c919754cde32a9336a6c307340e48b20a6ab4d545c4535f829206440d4535d8f4227064e086029733334462081c517314d6e0e28bcca6b34d64424883f1c314d66708883d1c294d5e5c48cb726ab07146134b918f2e1e645c85353825605229a3cc2b268e)) (q (ReplayFast.packedGroup 6 0x155c178831ea9d3178440281a8a373160c8dc54e7889e01a2a4cc3af075232aaa3ac099293251d2662c3a719895396246848729c7195c8f654e195222a3c1c854df8fe61c844298830a9bb170c0c18185013a0d62a6cd4d929b7072c0eb8cb6a9b32e240e78b3a9f5f170c16c814308f2060a4d9c5110a1a13dc5e047cd8aa217a44a747c78e160d043a585731366265a1a0c7971f5d01fe1a0846480fb01f4000807e8aeb1f1c2ba87cca9af14243448376a9ab1c8c98654d38772528aa68c79725071c2c41489a52735184616c83010c2249ea7b7c15d012e0d240c449c387ba1ec40ae8349138533a607b8f6e92b3056c04481828e0f072c5e5466b82864a0c18044119792072c67d437199d2072c5d64301828621c202bc7970b461f243bf830106060bfc3cb85ef0aa2168c2f4894b0f961f24208866b00ae190c3f785ef0d16082c46889550dba1c1c24a895906e2253a4dbc509136d4ea631093a8a99f03c494bc529252d53363cb87ef0e164b120d9c5f1092611042328921126625240d984d6936f17a420d85b112e61a244d889b70d36467c2b1816b08d5532ea5083a111dd53262dd85250c11531e2c38608a98b160c30454c381e21cbc27654c18e1613dc3a454bf963e072c5ed54bd89261c2c41489c7139225ac4708939133a13543a587490af215cc22384490d161a1c36e82ff06061f248ddc7712376082aa5dc38f07f552e62f783b91292173441254b78a5a18242c1858709d2177c0dd54b58bd24d3aa59c68b0d122fda662c3a507523312a56d4ad0396073c59754ad97d6075c58d53e784fe4f9a9b4c5a126d1255e2d3895686ef16841bb40e78b42039aa28c6cf28a1509608f9424a80b0eb4a024ea3a1823a8a872c50121c907c632381f0a9472104a5654458bee528aa21c5e528894f563309442918f19c446352cf80864f52467c5b1119d07ce0b292ce83b7076c0f943c182b20f02a58c5b30ad952be2df898a9f3716d47cd54ad8fde0ea441254ab8e164f0c41348258f2e20928c5c4ed09d6114c8c554a992ca144c4b1899d0e991be62a986f8a94f13ec22084d489c7178c05984e29253124c4944aef833617e457754a5892643b2a51c555082a17143d2859a8ee71fbc3b954a1874206a29cbc18f272d527e1cf843d293b4dac512549b8b56169458054998c5a189435c94770d69525e04b86b6a467104c20b9232a92b16cc3ba5493882e1054296949181e213a2a47c413082a18b431285bb0a7e1214243809b0d69523629a9462a9171a248205481943a28343f79480a913104c20b84c4a90f17d4a35547f813a51d2a39c797276551c629a84c0a6d74dac4369470a6d70e7ca39841326d60b64a3f548584860802a3fc6370c4a1e4c9b6536b873e4daca3f5483a79e1e4aa40ca1b142e28645068a13143a21242d485e70a1a1e5c1da89c0a8ff51fca40939114120724548547f873e51fca4088170c6618941648702a9030e7ca3980170c6e009c312947d279e1e4c0a49340a8fb51f44f881c5142d410638580d3208151fe1cf82d528fa06b400b802702924f3c548547d839207344e8547b8bc2205aa3cca1b0d1228421b2c5e706c94f469e88b0aa8ef1504a315475882610542e1848aa0cb4ebc8be4fe9a0ca3fa2a39c37f28e32a4415e81cd13c151be29d933ca8db07ac7f6827d1fa9515e3d89456a8d7105c2aa9469832a2bbe3fc85e295c713c499d933d15de13d42838ae295df2bbc27d8ae0a67b104c20b933c85b316e416c54678fe617dca32c4170aaa063c2f154638826105404c85c3090d5186a30884d108e2c62a30cadb107e2b7aa2fc413082e1bd4262545b882e1054998533b8826105499d544fa89e213c31e8a7d0c7a210c1cf944d28b606a2a2ec1cd1479516e0c78a3d057a07344fd54598b8a155420a87a928af05742cd54558392286aa29c1cd13d151461438702a89f2a4431e544d879a0492a25cafd15da106c583544981ca1284274544790b24b92a22c59f0c05260e2938982a88715a421d46a78d421a9aa20c5bf12f150fe5c78de3039632f2a1ecc1116e707145b9543b876e0ed46b84b25839a2c92a1cc211063d507ea0f8a2aa86f07345b54f1384e23bea77fc1b519cd3bd67898efb1dea09f477f543583d2079c1c554338db218f2493c1dd124d3c667758f1104423c62a18c7dd10e950be0f3826b0c6600a2a0bc3af074e311a79cc6590496010c100423f847e505a789cf1304fe09ec79c542d80f250ae44a88caa8531adca13c6290e053c4e78882811e255096128876905ad508e3af82d68eb719dc3ad803aa84322bc174540ba816221aa0fc1c9141d507666f841b19b1506e7238ce6a8330ed470e54178cee017410d54158d860972768c83f1da1504e36086e6a8230104051540f820a014403a521ba4364fe21b6c36b06d91e0e32787710f0550361d783ad075232faa05d381018550268eb80c2a80f0ed469c4c9187523242a02c3b70766331aa01c1b501a9500602993f49c8f0ec472353ff80a608329fec4630d294fee362825ca7f301549fa4d2b875e34aa9fbc17100e94fd6337820aa7e70154336820aa7e3082c9f7c69517b3256c46c4b1d963a322c5ec81d3166d2c769f781c9039a2c729f7cbfd038a2d7a9f6c5c50fd14fae01c842323a603129f4c03122994f9e32593e3237e) (q (ReplayFast.packedGroup 6 0x397a896c3a7076a3a4a87ec1c7188142ee0b095549c3f3774161c1c7184d015e16194af00ad37367078de91b9a16b4ab44c318346086a617d09521fa087c85d4bad8c5a18dc3da9514972b189c31786b292ff189431686b28943105c250839090d7008c2f1877b09461aa218ec1930bb60574a77951512fe0e4202bd0eb05864e140a1831d07ca0afc3c0944d1c2a0adc02b8d1e863b0b0c18e8345073e0f14205431da1d6215c161831d069e0c941f2886b0f02347c3459385028638546e795690b4638225a9c6270c5e1ad218ed0eb10ae0b0c5979385063a0adc201886b073e387c5a9936b175a2e5202bc0571c112e560a084a70f6e45f40ad94fb12012d4e1f28781057a129c7aa854f2a8244b4704841b1bd50c7620182c3270a050409e839f02ba43ac3e281e5056e0c748be805d2a322d4a18ed0eb027a05743e28b95063a16140c4805d057a50425cad0eb027a05743e2839f05e218dc10b8b94975b0224a8c94e0972b07a4197d5190721015e6de8dcf065e015a5a9d36b00512cbe2dc866a965b057419047c586420c643d682f08587129c3db955f165e2d4c3998b95073e262c43685850b3a16ec306956b09e22cb41e4932b0fe61df440b88310db6196c36487050e060b0ca5986bb0e8e266c4b585750f8a30c43cc9201185d2cb6253839f10da262c2dd956b0afe1ccc2f987b7057a0adca5986bb014e55247d98b2d164e042c821829f056244d495a83b518712cb69008bfb00e22cb230ac41b0a121a242d185f1031a1fbc41289c5138e27244e587cd124a2674170849108ca10fc2bc8615036d2e565a984a70f6e4e341cf898b10da16ecab58bad064a0adc9a580a72ace07143db87330d7616c4a06913f26a22e5cab4841b17294d46ab9956f17692eb6399898b0b7621b43db82b7014e1aec9a881c528192e5e5d68b970d1255a2a79c68b06814b8602592e0a71b2d4c39984a70f6e0b241cf886d27194d4687f81711f654d363459568a4031a249004f559eaa10da0b6c16d02e2535a5a9c4a70f6e2d4c1cf898b10da16ecab5934d18e2317415b94f2a69b0e7c436860d0ec64dd25a9c4a7073e262c43685bb2ad60adcab680a716a607145e48bb12ae22d825a9c4a72ad618342d893450ec6206c40b877d0bc21fcc3fc81a7269a04c43cb8b53067207149a8953eaadb21b4253839f0f6e0b54164938d835217849c64c3f883630faa79cbff0d7653caa9fcb972ada2eb25a9c14d2a7e07142a885f116ae2d6c5a98493088206343f787cd11014d36ab9934d2ae207145da5573838a2d92ab8c41b00e63e9aab7c68f00e63eca2e8c94d0ba1395e72b8ea92adb1a3cab4556ba40610d209ac7ef076a20944e289c70d3604d2ab4c7970fde0ed490a53e186264f82ab3c3c927ad4ec631086290d694bee02391ee965f4ec459790eb18812cbe9d8944d18f60f9497d87ef076a20944e4899d056e0af41588bfd165e304434585112acb1b843a653b1857a4ec202bc3b50fde20944e388e112d6272c4e2815500ad558e24086baaac3011ca9d555fa78a4d52aaec12b05e14d5615e9354aab71ecc3d691649c6b38d440d55598c4e18d438155578fee09aa4c0c19304d510e623c89810871555622786f8a717188c9c55553816e178aaa8c6cf04d538d6a7488189c3f387c1da83b11c69387e72f83b71c3d41267b390489a4f215c9ec4c3198620ce41988d269a7b1a2c69e49ab935625caaa7c7330d1642f28afc47722bd55363329152aa97137c2f14c3197f60cbc618554998ea3004a798c60aa8f016404f554598ea106c6304f6782da05c47b355418a125502aa1c7b1106d16062c085e2aa8314445d75049a09205ac7c6553f838a2d72753c5a30b5a3a9aa9ec4f5279954ee32f8882a5f71e04a9d82d526c1039607292faaa77309c3c082d5276154e633191eeaa6f114c277553581fa00a2a99c1d3167549b61da926ca9ab033c94b4913864a244a293c52729a91e063c088ed1bbd54c607791928f031e046ef552f8862473a96ac48b25aa1222a96c65d26e551262259448892f1e5c24b517b8a0e106c8bd8602910b13ac277844b0a9d1e0665c8e11039a0af45c544978a0e270224ac507176111162dc83008887059c04280e8885f16d421741358ac604d409987cd129a158424a8497088a110c3c0877f110954ae1da93b2aa53050ca82898103050e6e0ca839b0351549e4ce890eaa4b0cdc60f55238d124c3aa06c6890d162d5a711c3ab074e388a662d40d198a335a8fcd1f90f95548609f814700511b7e36f86dd12a926862d883370f9524be1ee9268896b144406086e1096a1d3449789a0aa3f21548c1551d8926533622094ccaa371e643cb8e2aa05340d4810826f205154660c981a8aa2f31340e28cdcaa2b10542aa859aa71300842ac9388aa27338c0e28ba2aa231b843a4550f99ce3154a86c1c5174d542e01d8653284d542651181cf151d541e14e82991071541616c85b924f60c02933c58724cd03a6074821729cd540e14982910641540658081cf146145762c285990f624572a7fc57f0b1a061291fc585247d53f60ad8068a9f7189c317937329f5473e2e18099239e4c1aa7dc6b5275d53e665794f7839e37aaa7ad3d303fe198c40954f388361a3c89f54f18326128405c54ef83d2079418f54ed8bc220140d354eb8b16) (ReplayFast.packedGroup 6 0x124c4a990eb16f94dce0d7943ea3f3116c8e7c1cb171d468622d85a3017e054c2df860909e205748e7853f0a5a3dbc2a191a12a9e360c3cb83af2ad21f2c4d783b910521c2c8758dca9b0716fc304853f0b4613c46f88a9b153e360a8d0c5a31bda38647018d2108361e5c220868f08ca46843e551cf88b6168c05f81530b7e182427891cf03962e3c8fc928397021a24ab79569026249cc5be51f98b7e1824278843129922d44a798b84a39f3e9c8aec1cb17153e9e05f815310d246ca777c4412631360eab781311ddd116e0a99441017d0c062f4841b0d12116a0a9c3010396054a2b0c5a30bd2158253dc3491a3d25164ce957b0e95243e1ee883286030c045c4474f8cba10d222dc5ad12890c0694180bf00ae129c3db81530602170c04c82b928ea47e48e7813102822a3c68f8e092b1e0cd42a885a30bd2380422d8dbd06b21e641d581551eca360c2cc815b0efa45fc3a794a121d638446b4915d1b9d116e05f87b7094e015c18082b9239e02648fc85c30282563c70081531a3e0cd4547813d0bee05743d88fa71ad2116cac6958888b738242f485a30262129c485890f0d3626742b2877d0e9e116c708474f8fe6214c53d88310e9e204a8fcc143239d45760c684f70be252ec484890f116a25244ce81b709a654421cdc5c3028607dc4ac839a94f71fcc53d4fa787425284a8c85db244a166a22dc68b09ee55921cdc2d908260e6a180c1530fe602fc180813102863a9c6f58e09083617a42b1869b1362116c68f83350d1e1f2c2bb91f901cd116e05f8301028638242f48ea7026237ac20d85630d3626c44a08551094e050421b81530be2025c4e18dbd0f320cac0aa87cb12e62524708845b10a63e9a557c3a10ded0c060a980bf2b0e1edc2538057017e0c04753927322d6054c3f98deb22ba35a46e78e0908362abc2598d1f0d1e5634486896b124a1f2c2bb846523f314242798e111c02214c9074aaf9b7a537c3cc8e110d1214248fc4301a2ba0b64a828413002a0c0253dc54110a612249b987eb0de6204a180c7f30b720c043358aaf0f1629eaac8cf6502ba36f2ac6c3a729754a0e0a9928317114d3e19a9584a50702fc02b84a725064d3c2e180992b1a050470a8e090aa217a4ac78e010926254cac4558f889614a4a72558da2d649cc8968e15260e0c946b48dcf2b17528cac2c25f29754d3e05f92831d4e3854ac281311c1237ac2f4934f12820ee4a519589a1d6373aac2c0bf2b0a561e192833525d6347aac2c0bf24e64a0c70a8ea71bd6373cab4868929f30b047085283835e0b642dc81430602104c939877d151e38541c08dcf0f2e06440c994a31afa271c0c1818112d6499c19287c903ee16b4a7c4e1f871a0fea259c34925d50e6e8bf838082a7015c6ee415182ba54a205fc0571c3e0e6c0e59282817b21a4295929a801b17a42d1855109f2124c2f8844108364a3c49a893712561a6c4a684b3269e05440a980bf017a0032ac0c491129d18561da8614aaff43ac61b439b80ae387c1cd957ea57f46ac44e439b826a0e6c95f8b2092a717c40c68952a57f04d48ce92632b021fcc42a8979279e18342c2859d09e220c43828c1f257e1a2461184930882135449b892508ca106c61252bf98da31c424984410bd2106c26a8929126a1b6c34d92bf1025560609a958126a1560e1ce916cab0304d487595810a12308c60d951d18590e6e09a839b16414b26098934e87e721a49a2439b826a5604931852d233a1edc964839d07360fcca9286890a124444a48c2b90d750e6e9398131073604d4ac0939510aa4674aaf88cf29221a24284956f18ea303c3cb91f98dc247e2a48c13526a3467460f52c9826a306c09a9581233a5244a92852d0c12160c9ca8855233a557c46780f109da13a438285df26a2265c4cc83b9294631d4aa285e9259152460c681352b0214b43048583272a21548ce955f0be252449ca8855233a557c46786892ad230b2a48cc5b18c215442f4895309225242ac0d263185155fe02b8e1f250704d460e45258b76149430749bf8a22034c94149458ac2251434d919f136226faabec92508c955ee3829566a51f142c249928eaaf316cc4385225882a4892abbc3311b6555d62dd8978aadf17a4344934f01ce1a6c2bb89b112e504d687581c7026947c691591f094f7184c4184a778cba194c2424135826a37120cbc797233a498c71c86091c8614b44b98e3d135e24cc4c94135832e0cc46d9892f14f629dc6f187ef076a07144128b7f1392467493189391baa377c4c981351bb2557c6ed4197aade55cc3f988550b62467409b9395241218342c284f110621c146ef95751bb2124c0cb86891ba955d636d86e1102e0e846b0556faade55ce0e28b7eaae3226c448556fa33a37549318ddf0b621a24ab6d5691bc5559e3d883dd10714cfe3d883dd267d04d620d85e90aa206340a685b10be21e5c09a555582c21ec4aaa555f8a5a0822456c049263d04de42f898c801b00344568136aa931e6419587c8aa83194c359553f89261f32a7dc92700a607b2a70c89500f14e360e38ddca70b14a48b953518d1214243a54e1f80ae387a37bc7f310a61bda4a9c7ef12a6528a900c3dd1f6147c640b88150f1645924cdc1930bc524ee04d848c832f1d1c49d899b0aee065a89ac939128915d62ba91f10e8d44b68968e41075e))))) (q (q (q (ReplayFast.packedGroup 6 0x36f46b4920d111a563253dc2c3039e24eca208dcf14f62fd25fec047238529eea2087f32ace1cbc38282b3066a38046b484fd14f656325fad4411c21116e42987f3066a24ec34784570f6e2fd487f845b06b12fd642987f306261ae4379865510250b0e49d85ad08ae0b0c5fe9263038e30f45ff8c01296643ac5fa8de52ad130f60e3893b17fa0b0c87583350d1e498c2fd85ad282e003461687972ad21f2c6218c3b135e23c429c83b90b0620a4382870b24ee30f25fec2c3127616b40e381cf18f62ff4875868f066a55a462042c392760b0c93188552722215422b87b70d7646848fc8de521fd47e63db8360a343115c344868f150604d45ff5135a2ce20627d7c52325ed30fe61f8c3a9bcb0cd419b8bf292773ebc49d919d240a17ec0068de494f7549c76d493ba1d63ebc53d94f680af1504a6f85991276015a53dc1cf1b9e0e9c0c69135001a02640d795091bee0e6c29a8e090242168c067919f1ad25634484890d116a25ac0db814b0af605547b287cb1b7a29ec34594f8a33f52843809300a32b0a8cab35135864a0cacac84e23875e388a85dc3850e953ebe0e393510585315e0068c569f4f25e42c2951e9ddf093c24642c3839e0b0a76dc68b0e953aa622594c281d3059c0744e57808e54e2707c3a12a3137c642987f31f5923de078872311ed37a68cf89629b9b0c943e546b58cae1ad26e1c44109e6119a6ddcdd51a2a345c6d94db5819e46526c1c00d1ced35362d883310f324c6249dc5950b0a1abc49d499f8a46267a69ec6890d1e34d2696c1c9189534962ef926122fd34862ef81a89a3b46c42624d1b8a1255ba68bc5ad25e1316601881f49797114c8ca4bc9a5ea13025dfc53904112e5e8ec86e69727126429184c28ae3144c2b848878ca2221a2b0c41b0ac22d7627992fc96a3184cab34b2ba87e38549028c2c953b10a416c4a99870216e40a182d90326064421980291afa4c22541ca831d3e1a3c6a34a838d161a2469d4a7f8a3e531493b49598a3e18224a9c5bf0c1107de0fb90bb2a4119ae2d4934888b71c84ab34411849e1aea1b8c3710a0a145c62c4371964e13f45954301887e4b5a0a9c509060102fe19583371831015e1ac8f64801b02fc0a985bf236619ac1b8800d00ae376a1b8c00d017e054c2df860909e246cc7d3944112a619ac1b8852d1c16383c6f4931d1bfd0dc625380bf02a616fc8d98609001a104422d89530cd651047d381af06e1254e05f81530b7e46cc8ce895305b2050c0fb8413259625648bf89bf8396277a4a9c153233a00344a9445b864a0cac6dd82d90286116c30a4707874e0eac6d8461585b254140a180450301116e23c81808823003405f81530b7e129c0ae86152a52116c05f81532882129c2df815d0c2a54a47d3800d035e1c1c7b78371882243ac1b885ad03962e5c5e54707817e054ca2084a70b7e057430a95291f4e00344df870721d637324dfd4411db6353475485ad21d6395a22dc45b1ede254e0e58b868e0f1a2469e4615817e05747d3800d02a616fc30484f1233a53242188faf08b618540e58b5d177e254c5e44615817e054ca20800d0e0d116e19a8d1c832f0edca0c400d801a116c02b81971f4e26fc6ef8de31b6637541db90eb0daa371430a8dd8937f054ca64919d00ae116c7d3800d032e546c53f8b7f1bbe36cc6ec83b7137d065e00680bf02a616fc304805702ba065c1928185031204c40358a830a7e150c54c4a83817e054c0ae85bf032e0c940c4806b030a04c400680571f4e2a0c54ccdd529ae377a541cfa702a6003422d80572992378c6ef90eb1bb22a645bf4197801a168c05f81530b7e1824278805714fe2a0c29f8f6f0a862a740989273032e2d446ef4a8394fe02fc0ae800d0b46054c2df860909e246cc02b886915062a740989273030a0d246ef8dc516a355a434586891a592a762d18ddf2ade3752541c05702a602fc8d9800d14fe21a42d194c9086243ac6ef8a8315322d549a68b9295331e5c4df83b51b892a0e71e934d1a6129fe006845b00ae378a2b0d1350ac1254e249868b0f8d1eee0e58bd4801b116c05f81530b7e18242788953066a0cac53f800d0f7636d4541852d0a8636e498e8dbe9507254c195845b066a29fc3dd8db5017e054c2df8609001a46cc25388690a9236fc30a90eb1b611eee05f81530b7e182422d8953066a0cac53f800d09e21eec2968f6f0a86346c690931d1a2d1eee05f815312a60c942df815d031201ac0c2813108b60cd41958a7f236621a48ae94d703962e02006c32509e216fc0b48d251b8637c454c8a9d1ede05745c78185031204c403594d706ee38643dd852b001a381a53fc153017e46748d494c914fe1e5c1d78a8308622dec6df89bf1b712a0e68d8b51137e348253fcd250862370a4a9c5a3017e054c2df860909e246848fc853f0a5a150c6c1895314fe4c74344956f2ad204c49398dca94ff02fc0a991a10b7e18248fc853f0a5a150c6c18953075e1e5c2788a8314fe36d4a5e8de692a70ebc3cb85e90b4615446f68dbf1c060554249844112a652e46e88941259249ca6c1c0bf02a6116c2df860923f2150c296853f2342168c2a885f11c3237c43448d831b86381c0a587991ddd47e62d180bf02a616fc30484f123664dcc8fc886922ba072c941537388b617a42a8815300ae53249b981cb170a) (ReplayFast.packedGroup 6 0x37a48fd44b388ae14ec37a89a3267a131c24e843b0c4e0e4222cc13501d2020404682c3034a29e453e917e81d304d402b9205058603a46ee430180ae04d416182d9082629e454c40e985720b0407185ad026a0b0c3db85f11a7a03a41ac8181026211646d98d1502aa1e6490683011bb5119628992c888b31edc71240e9826a2ffc161813501c60b0422c84f100ae148c69e85ad01d205040c092ff064a377c6ec8ddb0682510c6f1894512c503a6161805701c60b0469e84650966116429184f10b5a04d453c80e90262377c6ec8ddb0bca510c4af89630d3626742b1874b08321c1438592ef1bc61774ab340e9a3720694074917e89672b3c56c94890bca116a232c11d08b304d416180e30582015c68a84570f6e1aec09089b708ca48148cf814125fe0a6c078919510ea53d422c446588ae2f2420b85df034a04f453c808e88b31a3c22c84fb1bb111667d49091044242e2180c5e50aa226bc4d889b912921a6c376856308b2510a074c21729f9038e0748057060214d409a948d01320b0c3db812108ca050415c80990f6e0d6453c8f6501c6499a232c5c301324c1c8ea91b91ddd03a609a830100ae0b0c53c80990b8605740c18535291a048407480e3072105462ef81a480af04d416185f102a2119402b85ad096639d473985bf2882498c30485511cf639dc278852d0f2e39c4220870b2a464a8a02bc1510586015c8ce800d1ccd11960a8813505861192259c151001911962dc8ddd1bae5104931919d0412378c6ef8dd509e214b498e8dd882a311940a885fb00ae115c2d481350586375c6ed8db30a0e179c94287990c0604c44b0896b1b764bac192897305a6377a232c1510bf6015c09a82c30b52375c6ed85070bce4a1420d860302622584259896b124a345434784650d5211aa0a8c2c31bae054409a85fb00ae115c2d482c30a0e179c301896112d615c4a8d886a8ae316a42f385fb00ae141c3018135058605444b084570b5217ec3db896d0c2a050c2cc832529be15c43c0486b8c2a244c2224151826a16e42fd805708ae054202bc2c300ae45a21b2c70b259a26ea0c5c18b036d015e02b82c30602375c2f387b7026a0d94438892b0586546c2d487810a1a21ac6f1492b8132150416985c306b247540c4859729ca012424348718586375c1b281350132170c0ae81830282563c2f385a90586378c6ec879709ea21ae875952b1b890d96161813514f20e6a180c2c31ba9015e1619169058604d402b80991ba9015e1618dd7026a0b0c02b8db51c9e0d946ea81350b86179c2d487f30bee0b0c2f887810a1a180c4ae895f12c21a6c4b58871026236cc0aa87991bb64dc41808a7914fa1df434190eb028204f43e5830b064a20940c4858d02b6499c8bf886a860315442b18301129121c62d485e70a1a180c4b0896b12be24ac09a82c30f6e4baca6e83251b661e643e58683275e106409a85c30b521e643e5868324b20b0c8b592571ac10d96161813500ae36d47278dd5026a050c09a85b905864bac43883250efa1e041b2879915460e6a727c4311ba938961ac8dcd828606026dac05705861e042d485e70a1a180c4b1899d0586345434595651b070acc6b0405785a604d43db805705ea0d6441294de80af04d416187b72402015c7124bff8f6e26de2dc814323a9123e44f848e904b161496e478b926e24946e146a980d615dc6e68180833b067494f80288d4710640988562872b1fcc4298394813714d404d87cf08521e2c24486a3254a1aa20b6c16d136d04d65ff8d83026a498487582c3029a16c490a919d0a7223c410485831baa17c46f18dc51bb61e5c0c683b50fde154441289c7139625341708441036e36d46ec4135858604d462a8c4b0f2e00342f3850d0b5254acabf41358586468409a8dd69b072ffc72782c31b063a241698c509d1343ac16185f1029a16c490a9263233a14e44788e971c8639ac10485830f2e06341da87ef1d1220942a889c7139625341708441036e36d47404d839b0647e2930c2c31839360e1618d8297ff4b2c5ff9260a42b0b0c90a52cb858647e42fd800d1bad468616191a0a4af375c6ec85e70dc2495a964c4fb1d014a0e32e91eca41f214c3f9920ea4ef0654a1a4e4f9c9e0b0c93587b706c21ccc93085fb233a003493b88551bae23c4875859d1a2a1a2c935956d1b8949de3db86bb27222a0c87f5261858649826c1c5fb24c6360a723c1971c8e38aa727c2c324d6393c941927724c646746288d351d2e39ac2d8868f21d655a472152838586072460e527785863772935cc1d0672345261ed19d1879393e1618e4f24c3307490ac1c91bb947e61618c1d234307248b4c00d1ce9393e16185fb24c621549c88d829a57106c57b4c438a5a49aa189c3132a8245a44094c3386560cdc61942c385720b0a620c5bf1edd30f629c81a90bbe2f22600c04927a92ffe42a939094f7241c46c493b874e34aa22dc6db29510b0e22d82c3039e347c902800d1a31116e8758a7b08b624ec1614bf5883606ca49dc1cf066a24ec34785ad001a2fd43cb83af2ad21f2c4d783b91052373c90285bf1c9e1824385852d1c992fd60e7800d17ea48146fe4bf5839e385253dd0eb24c6116c19a893b0d1e16b40e78a7b2ad2385253dd2631b9d22363cb921488b743ac22d893b039e0b0ca20868f0b5a29ec6e782b3066a)) (q (ReplayFast.packedGroup 6 0x53da033c24100cd53de020824d0232551a33ec64b04fe4f8a07cc18f01e603e433e54f392660ee44dd88738aee208a3bcc873268513769208751137910c60ae87810862021c178862b0aae1de42cd85e309ba115290ac4f10c19138e0c785f312f221542bf85850b0e138c8c94a71a42a29c40de54ef87ba3e02a72c4d912b953760b2915aa9af561490954d182b602248be425f84be484aa62c70107424dd2a61c9a9137952fe32987e2a97b05940de51ffa3fe0c1a41bc7a5106d50ce2aa85570bae1764a1947878c9a1e1aa5bc4a908be108a48dc26d0e051e1e2af921d12361e1aa5ac739099a146aa59c76908e21aea188c5870622019297aced51d0a213476752f19d023b2c4238ed2936f18a435b41ff936e4bc497a8849107a3a4a033c28903fd0196033821b00ca166aa56ce1b1bc6213470a521b8ebe00ea129d21b03e907bea56830f0fa6094c0f75423851a508a5fac55117e952b63e98253061e0d747f6c17b03593f567f68fd5050209dc7e254a98e72504a0d3c17b034d11fe3ef847f0d75468601991a100f1519605782e901b222a447154498416002412e54478b76183aa1fc5c3244a00a40448486a86b21cc9a2538f87964e3aa15c5bb1315506647894178b0e4f9e0769192987b14e461e81a9035a177c02484c0987b2efc61e53d781ea170c1c88314a7ab0ee4499870b09b206d455153c7831e4ba40d24a358d3628d29b9c18f0cf94c4e0c29313030118462dc839b153218429b8c14324dd0e660a18398a6a31d7c35d44e38fe6138c418534da97e07440e38b38a69353646568b7f039a377299ecc271642075c60e4b25a95a2f845928c4ea6633e64230910ea61f17042de854ea5fb00fc462891703b61b8421152f7893e13ba4dbc9b725ee21144278ee2a5ef3b7c4238ee4a5eb4bc474b883f1d1d4bc6420884b109a3b824dbc9b71d210d9627b8364a56313dca68525f895e4f9a8d0d42b03b50b762d482dca2e34f1c2114a718312061402c8041025129be5388a6f25e5080e0218202a17f0f2c8fb50bdaa9e42f43478dec946b497c85c43b1831a05541d881b6925b0144016810500f118be32289270b23108c48b88d085570afc41d839f06a6171497e86db146a42fc3be88070c5e18d431986f10dde1b2436692e5122645c447692b1073e0d4c205829f0b8a244c8b888ed25ca38948d98e09196e2e246fb8d691c2a0304288892d1bd616448d0848108ea0aac700870b01a640f28b8c905035918be85f878d0f1228d41cf883b0b8a46cc8b8862f289d4ac642192f4a2e30e7c41d835308160f3451a883b23664bda85fc39f10764db251ac39f10764db497e8807107646cc51a86290c6a18cc37886ef0d921b348b890bf1c2145c61cf83530b8a244c20591b322e23842489c181031205042c6859302b6244a8b8c09907964bc22c8c39f0b16164491f8825256205048b850bf900e0e7c1a9840b05261e348d9930f2342162c2c88595247e20949589561217e24140c785471d463fa465c81cd16e94c3e15b86b6946b0e7c41d85c5146a18be3d391a10c5e18b40d481ad0bb617540c9839102b64dba984c1cd146d28d697e8807073e20ec8d9930f05c62c2421e8a35057a4c22987d30f263b17e4a32530fa6d628da984c1cd13e54bf61cf883b26e94bde547884315354bd65c781cd19794bc665c81cd17154bbe0a081ac89b324cc1dc84d88f9316c419b87c887fb0d147bb4315a3ee4e941fe83148d4b1e9c3d1863d05c61a92975c71f0fe6511a96ec5bd0c1d4b5e2e287e4a59b015410541bf831e06fa965c1a326354b263f98855102902fe1f280bf22b14aa63d08302a54b1fe41ce8816a547063ca5052a18f42211c4e0529f8fe6204a94cd54518d149861f2884100ad136626d84d90aee4a8292cc0ef296d495e1a28f64a42b05640e0520d805a190425791f988c2108a354c1030d5239a428b8e8ea3430d4c9f64b5182ba1ea45a8519f8e020e8440c4b51869a53ba45dc8bb16a145e62728df0a2e302248bf51698a661aac37a876c87cf218c1f34e23a7ae0d6a662ce2319893a9e2d48ea6a1731684a5a50918b5a4c3a7d4c4f726393bbe282874a86cf210c1b348b789fe22da754c57d12013a262d092989ce713cc8bc477390861dca738c57710551f3e3c787ce9ccf160c9544e4f974a213c5e94e319c62211c4278bd49c632e9c4218ba29c4b050c2b74de9a0e6011421d86610fcd36ee0138017029136d632c91529a7b1a7c3f44bffa6fa558440c4aa3905215dca5549b990b21e948f387e10d5a0d5a4dbce9910863a52228c45109d126c68ba82a302691a9635287e292ef55dc60e496d866e30824afc5291d5119e633c87b4929314a4a2449458e020a3a495c5c324791e162aa8784922745fc2f146a98d522e6c28c8e6a90e3131426384990a9921ae836909904f23f623c0c15d069250e2357c6250c6e1e4a354c5150a262e8a30ac0f10a4613ae24c84ea8ae31c0440c452f8a32140c7184213842653f2293c6af0909148624c8520886710cc2b6451d8932149a259c49922e1119607b953488b316540344301922e25da09ac4990a3a4c32074c3d7147d025e297933080af04d41618057012e48146ee4097860204d40748081011a038c02b82c308b212cc04b8d3d08ae023403585ad1f5e11946ed8dd92886) (q (ReplayFast.packedGroup 6 0x212c426883b236636a499f8da4a4d307145bb505d838a329a1a8c83b13190d0e82e8351265a0d0c1a58d6126ca49a4ac9884129ba329aac9d4dd194953966c984e4a6cb41741a8932d06860d241a58d6126ca49a40e38c16a6cb358442094e4a65b4cb4adb8350a65b388c93283509b27212c4228dae89cb36ac4208dac86a341741a88d6109ca3e046c98da710963ec46d24d9389ca417441d87f310661ec47c083511ac221341ad91f72aed13961a88d611b520d2c1aa84e503aa35a21a8d05d06a204941688a00940b305441f8c16940328046d78da7108636aa500ca0110924cb2500cda5107e36b24dccda50392328a272ca051402358441d8c11109e211c6098c1722f21fcc97387a509ca302c382871f137249342f38c0d0b6e30246c98c0f0882106c49486db1025364e9b284fb1b254d966c384f51b0941769b2837f26ca0d441aa8d691ac2213c423905d28c7075460b505da5ce1c8460981c920b94d96a319365056e35844268d68ab13072465353659b4e56246b0834f07964d92ac4cda71b520f84abbc1cf194936a6abb8daf109a36a2abbc841108e369aa42c1d116ed518e41d82b71ac2518c4209485194a46cca72c1c7182952161ed856b06b5518e1f295b706b60f6c1ee8c17038e329a82ecca307c236b21bac4ab20b90bb61ba82eca34f01548d3943f81aa508e45488d6a7e31b243a88702a7df05bc017807aa78f19a434a897526bb46d449348ab8e7219bc26680d90e22241c45552b9845219b423080330c9218bc49386e127dd487601e921ca55b088c336805527e1250e11d89429233246437152918be617dc43a5207854226f2003c75f000d2f663368bd8a2d309340bd8360a1db010ca424e07808a4c7a348c6430f7a1a426ffc02d095647e26f3c405049e508a6e5c697273e01ea6dcd505086d2a7e2e092ac951b212c02b4a8baaee5042543d5bf21712a160e89373184d2a060f985e1257129ce425800c94df4a042cd49e18f5217148fa92070fc90ede0aa87a1076e564a1e7c44109fe136a1e0d58911da0f046f181d724de2a7c54d92e9171d0f06937813d028205648c991f707820f3c47695cc92835394a2145638fde4d721e7c3cb14f10f061e090ed079e13c42818a810ac60f54a3189e08ac705648c980ed13bd0f56937813d028205649799192879f49bc09e814102b2464c8fb81d7079e49bc0a18a8d15164ba45c343cf908e510c4ae83b907ca0e8c68883d514de0f3c9098a74879f17942cf881d150a4bcc3f78a72878349bcae18a89150e4ba45c295cb0782570c1e78e0724de050c6ff85e50b3e47dc1d193c68783570c1e78e0724de2a2454392e9170a050c6ff85e50b3e43b46f3813123ee0e8c27885190a1e380c6f992910832158c4a083b903ae37641fa83c11b72372c3d087ef242620ac41d883f0e0a45a470243cfab8649bc5448a8725d22e141e791f6a52304f40a09291287d43b693795c323ee43b45448a8725d22e14ae78e07079f0f3cae555cfab8643b49378a89150e4ba45c28515028637fc2f285a723ee0e8c0eb8dd9278f0fd41e08db91b961e843f789c1107e0aac70250eda4de04f40a08159232643b49e38847217e29e4ae6ca7d25e5571e1cf8dc4a78f56249378a9f15364ba45c790bf2b8d43b627d926f028604f40a08159232643b4a218a8d15164bca876d1f702b2464c9378141027a56249e380cf12ba24cc87685c90b9e13ec2d383a307ca34445428a6f25422a7a9e3c0cf12ba24cc87685c90b9e13ec2d383a3079629f454251638f4a458a542cd1125e629bc54d92a114f12a065428a810a064f1c5c055cb83ae376218ac1430b720c52ae4c8471082384aae3c1d71bc557162fc8d1117594dce0ac9193053e47da687c9530b7e343c90c81592326152496180f526e5570e0ac80ff232557062a9856f0f1e4284409804923e64c7aadfc94112662d72adec83b279d4b4e3f087e50d4e0d5a1ecc7a507b11b4e96992e6894b1b4c25255bb8806435aadcd267031156de41d91b2ab6b2a641cd9504ab67170424655b19a421312ad7cb6116ca20f44218d2306fe2d7aad6c83d107e35428fcc64523f156ae08880c2a89319bc3629448ab5346d447591a70c2e0c1aad3c58f0b06165c2c4936f04a211d435b55a5849e1ada5ecc20b17b21a4aad1c8410f2e20a27e7c0331f9d4b0e0ad92c2865b02dc367832d04d556862828340947321b420549f79472072c4fb48af915e0972acfccaf083632d2acec183049a0612acdca2b001a2b22accc15d064206240c2959780ba5042acac49d0721564e45b81b6ab23072c683558d8282069274ac00d1d2956261f091f6ab0f2d040068b9cab0b072c51d51d3a3a6032aabfc46127d5515e2fb94569453063c5158a2922fd55ee745841b1cd955de0ad8970816302c40c781008347086c0bc81a2aadf02ac083940aaadb12bc9f5540b84fe192ca054c598c9e3162aa5c49d0a9106e60dc954aaa9f21a49a15545a95e3582a9ac65d097a151498f843500924f3c4059578aa5354a48b091110e6a444aa94d115223a1d0c8905527a1f2422c10f90b4aa47050c0d6551b8456089482b5509a156087c84053e18fe64f828a7c24523b90ef6095914f077a0bc2744c50b08363a22054c44109fe034c0544301805e190c230855f084a0c0434b54f782f6) (ReplayFast.packedGroup 6 0xcf45b7800d16ed034606894af072e03442339441233a35847c585fb06fe532423481cb26e6324a234c33d16de2dac5bc8b7716e229cc1d492b11672033c96f4467872e119c8d4837f1b55119e1cb8f8b01a246a42fd833d1b2a00349b98a00888f0564938439781a25514068839726e632621cbc3e506fe362c19e82c303962db21bbc3e1272d0c0e07f924881a3358c1bb839708ce3e2c2dd8d61233a53246068b1f0c1213c44ff8a03181617ec19e837f12f2305460b800d0f2e1c2c5ed8303138e27244b588e1127226749cd89bb0e96530476d80cf01a215e42b984470d0e1b748c981bf02ca0e8c602832b2a924aa48dd82fe88cf0e5c7c585bb06ee35842fd919d29921824278837f12f20744005444985460a840df4303867a208c41487ef075a43ac6b88d11192d002e19e8b6f16e22ddc5bc800d0f2e1c2c59c800b0772136441480cf074606fa005cb790f2e358419b833d135e265c4d087c900161fbc8758b6a80171a1c3428b790e160cf476d8b390f2e124c4ed89d721d24b144e389c90af2112447089392736033c8c981bf02ca0e8c5b4830305fe1dc400586df11a2082a005c70b09264b3446888d712aa22a400586c6872f0ddc8d48d61182646740e88b7486ef50ac6b143518bf60cf46058379001a305219ec83b067a0d441bb8469108220f46b094af072e181c7b08b6d18120e7c21e81c514010e5e19e837706a229ac41d860b11810dde5358d6f072e0cf441d91b30c1a119c1a88841107a35841bb84e5268a2dc41cf843d038a3272272c3511082358441e8377072e0cf441d91b30c1a119c5ba839f087a0714651446786a229ac19e8c17181a20f42958c12872f0d44535833d107646cc2338397182e210441e8d61057e304a233c33d107648521cbc35108ce26e46b08469107a0ddc15f8b7486ef20ec19e860d279e46cc22b83510f6e29ac4c69391072e0e7c16788b306ed11a65358d6e88cf071419e883b279e01bc22085ed06a216b43db8a6b1b2624dc492915508d2119c68687b90d1236a46cc839709ca15446b0894d07ea053c6df4d99867a20ec9e7835114d6366420d8da310820b446b04da9867a20ec9e7845706a21edc64f8a6d08364d0c64d4d9388820d445358d93194e210441e8d61057e328a6c9c83b067a48242c383510f6e29ac8ad9193019e135c2498d990796364a6ccc35114d60cf441d93431b32210415f8d609b2753946b049b986a21edc535833d1b262104272926316f10d461a8833d107615ac4dc833d107629ac60a8da91b2636ac4c694849b533584476835193720d421dbc0d3076d0d4619e883b194a0d449e78da086a329ac6d783511b560cf44228d61295e30549348a6b1b5e21143bcc2bd1ac10d461a88b7703960d445bb833d107635848d99209182a181ca1a860d0b3a1de46c58d9d09e2365c0378441251e106c929435186a20cf245bc8b7076129b66518ca50d123262535c33d107648242c292071f4d280665191a9193126e6932833c922747ac965407f8b42106c279844100fd227e0378e88867b26e450085c51ad2227c19e883b1b522dcc6d682ab1ac2211c5368a6b11ea1e34171922b23f2244c046808122fe0694974905ca3f3177c251958d034a0e4404095b88937126c4d14dad940226e46b4889f0556358442381d716f136a65008d691372227c1558d61108e213c6d64a01913e36a46b08d6914024a5416a91f8a52b227c6d48d611ad24a5441f81cd11da329294acd69113e36a46b081cd11da329a739c46f063d30460ad818896e71e9c34e87e8937335a44dc8d61113e211ca3149b9873e0cf441d840b057e2dcc44f8e730796562442189b896e70cf441d840b18220f2c15e8b731941494605595aaa3f32de441f8b769ce7305c4218c1294bf07345b3489f913e35a452f884f1ad5297e3908d6925ce213490f9576921f24dc3de957c913f51346b047278f62243a1ebc03323f10f56a8d8f7486bb106c73943438bb606a219ec35d06860d4c6b0883b07aa4934a208a5f0b8a0d3497387f31f021e941eb872b0e4e4a543f088130ca64944309889f06160cf498152518c6e494294ac78d0f120b8c928d44f14c9297e531884f14bd49363d294de86870d0c1ea835d1f020f741e683569b3f01040a44d6d809210da1eac83b07aa23f41ae43d59ada35846cf8d69108e29b45358c1707aa41760e78ca69f5705ec3f5848a9b3f35b41a181691b3e0d5c6b081c71a2232826d2c1a51802131a0a3c5b721421e3c2b78fab0fc2195c926814724a1367e6b681d51ac136360e48c049adb0d741a98c031ad223b40e48c92879342843c7920325290d761e4834306b235b41ae944d1ad220fc6b74a05980a05545ed435d90760f241a191b306b90dde6868c131b2a01cc1bb490399323274347929c9183363441e8d88872f368c41e8d9e80db343420d910b072e240c460837700da01cc0ec437789e211ec1bb43c99b4a0fd41a283c91ada41742fd8a0503924cb282ecda5068a41746014e898bd23a2282ed05d1b4a0fd41e48d6d0686343441d85b11ac635a46b78c930d1e01cc9e7860d107a1e5c0a68d6709e235ac2a8898d07e6071494e8b70a67f4f4c8e2881aa0bb35b46d283c907ea20ec305932d14020d1416a943d140a20fc82e8b78a65b329c41f8ca09b4b0d0c1b08d6d1ac2)))) (q (q (ReplayFast.packedGroup 6 0x15b20cdc5f903361e12101c24b0405202620982d88f731ea43d9c5f902ca54522e9c5d90ba6166a372c6c10c961b948df93e88ef3084416b471597aa34240698ed28e273f247f082731ff11b7e38986170e291b761d38e628dab35644248d548d8f208439d83f11d2d1ab648388e48d0b1ea43d888748c0f1b0445545f1a2fa170c91a45b78b7a216c3f04573850a43b2123c2472a7115ae145914e8a57110420d84931b86482c26b443f9e72549a1e4c3c9082642821e4c5b707910eae0679192833b06741d543c18e1653ca1cbc00b1ad10676005819d1ad10c0e98e8809291106760ea80d0828f1404385894081a30f04601406d90c6051a005c06d033a002c9318d6b28320dfc1a8839701a24964931852b10da358421f8303075a36ba21fc32b24964e5c1d1843f1add14aea0b9208887f16b419e89730d1226bc446893307721fbc1e88d7e86070cf46d78dab1b3a1b546cb41638d122232005c06d033a058c9b980d110da358442a886906fe0cf4005830303a22ddc5bc8b75075a15cc382870b14fe2dc2181c43101a20cf458f8c15182e304c2d683ad0d125684181400b86fe21b46b0843101a2215443485fb067a002c60a8c171826302c2d683ad0d121b54181c88d181a1fbc07f9249180d002e6b08431067a16bc0e88b7716f22dd45b783ad0d121424446800b0fde0c0c5b5416380da06740b183ab91da35820b1c56b06fe0cf41d58b1f16ee48240a787990b6203449e7860d0b0e2e1c8c98551019e058c5ba8689087e147c5b885ed0882353221fd2090b0e464c306860b01fe15220b1d3cf170e154430684f101a20fcc9a18b7116de17b4220849302c510c6194832b18290eae2b581d118050e5e3d087991b5d0d4642a939109c506760ce8d5c863b1cbc973414d8f1e2052036c14d06fe06742fd833d00da32546bc805710da4e440068d7480db0534931837f01a2067419e831d06a236ac0368c15295e51042df92051ac236bc3048d97075614b436a8d9c80db498c068845706fe17ec0b481c71ac221b41cf93cf0c1a4e447aa8da1059e365c35d88b300d90d46931837f01a217ec19e805710da52bc9ca93cf0c1a4e4427884310f3216b43448351181a303c5fa8c0a86a31a240aa85f1067a0d446c78d91088214aa1a8c33d00190c76931837f01a20cf46528ca30f320c746b0886d295e4f3c9c8839717b50c761bf8ca50f32498c65180d1067a0cac4b989af063a2f6c1a88ca710aa4f3c9c88397993e05b464d4351829e0cf43cc832b12e626bc1dc89330b5a0eb42b983d129721c1464e843f18850c761dc893324c6328c1bf8ca501a251042df8ca70c120f442968c9c829b034422b837f033a0cf40a694af288216fc6b092190c120d440e58ca5192a329c53685ad06560eb444687ef06390d4627885fb067a2ddc59c8b6916f22e445ba832b12e60e5c4d7851f27aa2dc20a6c19d06fe03442fd833d269a35844369209279e18342ce835116ee2ce458f839716d21a145c38799066217c40a6851f0d12154498c844116e10d4643692090b3a18341bf80d10c0e30545ed8c05140a1e641a8851f21d6303460380d3116d181e30684f1241216749e780d108ae01bc0e28ca5193e32543cc8551029e181ca1a89030d0f0adc68646078aa232942788457067a328c536816d253a326c28f8c9c87570eac1d78d7a86271fcc189419d833a24bc68886070d0e3584497833d194e0b0c0e58b788d0f24bc19e886d295e0fd41bc8c17194e0344343942b056e22cc68686bb057a01cc0538fb28c0f0dfc6d743d1888213f438593c321d106760ce833d07a2181c3568d6110da0de41cf9209078a0d44306934301a230542ce840b2722147c6098689064a2c7cad08c0c8d5b067430383d1035e4d341bf92611829181e356837f07a207140e38d6110da4e443038b768d5b0dfc1e885fb038a071c3bc839688630cf4218468786fe06bc399886924c6071434243d19a22324a18ed0eb192d06766888c9301a2115c2df921906fe52bc6b0815d067a0ebc0ce831d07a21a1c0c1801d002a299c02b80a2863b05742df8189063a020416b468781a2115c1bf85bf243222cca578d61075e057419e832507a249cc0c1868700ae16b4ab481cb16d51a1e6b08a691dda072c5bb43d181a2115c459895323661af4278815d0b7e17cc19e813102860b5c02b92051ada36846cb841b01ce3d1c897843f061e166a18ec0d108ae22cc0ae85bf067a3ddc0c28189026201aca088057240a36ac6d093691b2d06760ae85bf0be60d240c28189028204f4043831d0ff251ac1ce83d124ee067218ec5bf02ba0d240c48087030a04f40a0821118824864068837f12a617cc2fd833d29d60c743d986ad0d8e147c343917f14d2003452d4687867a1a1a363c0b1149a45fc5338457103a18d45ca8a6314ba2764398948a8d5b021c06884570b7e48644a984f106fe46cc2f985fb067a06a440287850bc61244356851f093a0e445338a6314ba533452946ad867a1524250868794ce003452c44319b5600346ca431d82ba0d240c2813d03120c7421846858bf62ce41cb934316e9181e2fd833d038a00345b393911ac915e63d486ad06961fa22b9c797066e26acad1452b8aa23532272c34526151366024915e88d342444e34467877224cc38585051545034687580d0872f) (ReplayFast.packedGroup 6 0x280c5164785909a510c4ae83b92946519c576445b860629f41d5852b1d4e2a243c2884d0bca13ec301895d0772528c4f5845b28ce2c5a22dc84d08b527ae53e83ab060614ac3c2884d039e28dc22dc68908b652223c2c303081a0eac4bf8a7d0c6618dc31d862d0c4a4f4458589cf289e519c2fb87f314661e141618aad1512007c4f880b10a9a034c81d49cf8c6e18ec31286330c5a2c2ca278a8916221cc443a89ab8e16452a295c40d15122c4c587884f0a022c1426bd44312ba0ee420f8b1928ce2932234c14f1a990f4e42588051002449c3e083fa86070eac53e852b08d2135c1e9818f081a2a245758b19108a107c4e4893913260c0c57d46e383a2286a1e9c4d7081a25fc544884b263a063c319862525460c0c381800b07a637f457686e10d1253a48a443d39096528c38589c9133a0f4c57084f72a210f4e27e83d289af063c2068a890bda104c5748b13162e11042d6884129461e5c4e389c9139625ac49c830315f2124c27984d7019e34448c98dbf029655244a5877d0aa2525458146b98b7e1b8a234c52b0bf60eac53e840d08d228dc5898b171082003457c81c7143248140e589f488d314ac53e840d151211a45758b191476110427e8845083e1c2c4e4893909b6264c0e380d315f6286c90289f888d318cc1d5862d0a561cc4206897f14fa2a244258469145a28f427e868929461c2ca8e89c9228228bc4ce8539139e274a234ca7d0c660eac316852b0e6210344bf86b9151a071c3448a890046007c0808469143a41044e844698d1213f4220884b0bda104c2df82d9039627ec5c394a30f2e154423446b98bf629cc57081c7142248140e589ea8a5729f4a20852b1422519c0e38a2c8a5729f41d5852b081a18943f9885524124f3c9c88585137a1ae496886af29951ae635788128c37426480d827121c114aea339441003e103454480230202005c00f80a112fe215429589d1143627f450c80d3109651e4821452b838e28ec4e98a3700de212c3448fb2875729f439986b90bf6294c93183ab288214ac4d589d1039627f2295c85f0c350eae43483aa89ff07444fc43ab8e664d0c2068a890a5646cc22085fb13a2284c50d8a1d09fe124c42094a3001a27244fe89392412135c2c383aa8a5717ec29589aa94b72104006452b8b5e10345448d11241218349e7858709e2464c0678a5b15f627e42958b0494b716bc22085ed14b6135c2e5849315fa2a94420894c94b724e44e494a303a227ea52cd46f1425294e35c8a5324c627aa529c40d0d7229f40e581d1145a28442df94410dc70564ae246b994fa103454486b90dc62bac57385a9140628b4a338aed2946272c376953d15c251bc0eb89ea9407073416189ea8dc72a445018a890d72169ca9e895d126652940678a7d081a1b8c52692df148f075450d46e38b4e54f44ae83b9294624cca5280cf0dc64b7ca3381d51439280e5448a910d7229f42068a0328be075c4f64a31839e075c4e94a0389f6104ca378afb14062574a2181d515e60b645094a038772528c6fe9467039e28ba35cca7d081a1ae4501884d1082519c58846b994fa1034529840d14fa28c435c884d05a627c2518ca59109a28160e58a328d7329f42068a89002e008c3168625003e1ae45028a310206028c0808a59109a2b9c5238a330d1e01c40698f6294b32c3c0e68a3a9463281453e840d1462294e5878a4d839e28ea518ca7d109a0b044f84a05881a281453e4a0394062c3a502ca05161e487ca304a05909a210490f8b109407519ca304a01813e121a4ffc18f0605276ea58937d2929275e0e98ad2939f1a247774527882610542dd853d0a4d186e90485850c3527060b281c09377167c8bd48bd951218cc31b863b0c5a1894399944f0e161cc42a59146881b527c2068a7c9173104c20b9470916f51b47ea4881882e15540d085e290bb0734515482790ba20da40fc413214228c2181c30303511e7e45e89cd117224e438583b51ce2136a3cdc1cb13e11036206870d86fe2a42193c32707f5103620686e3839e289220fc3a912051036a338881103e2a24209840d214222dc4e78a1d142a1fbc1d4859f0bca26eca2192a113822574505879f0f360ee43dc8903104e170450c870d1422218c1ed91310836107c509861d0dea2614371913693772a242808ae3143122de20990a1110217e454485c528b20564a8a879523ee464c98e83a30fda03b445b89bb03ae2e1a4ddca890b3e17940eb89fb2542140457189f4916f2acc55389e30b3e179428189c09103519c44048b382b25112440c847103e28740ac919301da075c4fd481f83aa22dc93288c10c6e18ec31288b70c6618b454488b324ca513c585818f0bda15442d29467162226ec573844103a227c4a378af70f1628d440f8881029e26e24ddd33b0a8207444f8478b883616945438b5d02d61e2a459c1c7116526ae0e881c713a628cc9318a36916f071c45b88b386fe22ca45bc8b706fe26ac4e69213137307544dc49ab88264284544837f293622dc1d485ed1222075446092a30aa229844d58ae7088225344dccd11155526ae1c785c10f722aac19483fa929b053c98b92129283484c4818dbe916f22dc1bf81d51621240e3f7870b104d230620990a1160122de0e3946703aa0b7c51948b383aa28ca295c06f0a55066e3fc819a915706541f1485b8b72)) (q (ReplayFast.packedGroup 6 0x4c24a27903f10a21cc481e870b28b913fe06981d714550c5e2fd854b003e008c0808a8908b6140c07186330c6e18ec316862510ce0c5c5138ac101a6513c81f431790ce17ec2a5801f00460404544845b0a060c5c27f80d3146e22f451e44ff8a063c1ca3544db8336038c22d88ed09b5116e07190eb13c90f1e1b583c709fe116c29383c708b64dac4e94527946227a222dc19b08b513fe1b5845b082e15540e681d30a4e2bbc4fe44db83ae2ada22dc3c701c627940eb8ab708b6074c506445b81c6279485f81cd144d0f1ea3790eb01c60f1c45c8ab8878f2a2407190eb1582140431b863b0c4a17ec319862d289e13fc22d8a0d0826513456283c712662574a2190a115790f1e220853b0a0218dc31d86250bf618cc316944f0b56136ca5380cf0b9e172c9638aa1078e4dac513453b8e0a1c2c56283cd104d13fe87580e308b628340ea8ab688b743ac0718a8908b6135e15e8ab688b718dc31d86250bf618cc316946f1582513ca468ab909f6104c16c8abd288625741dc89330882116c55084d7158a22cc0e78a2689af0eb4a55445b8c6e18ec31285fb0c6618b4a378ac1289e523455c84fb08260b6455e944312ba17942e28555082a1ee4a2b845b27aa2b1222dc413082e1714a46893d1ede28b40358a1f0b4e13ec52a84c112c214ec4928a37081b1a348fd43d38826105c29c84c086db073c56d436b81c643ac56143038fde4aaa0a5c14b0d121a3c524414b95d21a2c52040e381c64dac0a542ff8c6e18943c9932a8493074c519417384924bea0a5c14b1449053ead686d4829723b4071c40d14fa0c0c22d836d01c61ecc0a781d1029628cc50b8d110b861ae20a5ca7d029e0744206830308b60db407187b3151216ec3058609107613c40b9814b146e27f451e83a90e16119c4cb8edb0e96135c50f414b881a0c0c305836d02e618cc31687310b761824278883b1f1629f40a781d108b6038c3d98a890bda104c68886b9263a57141d58a0b0b8e284c61a8a190fda052ca4a832b074a528c3858467092628544e289c71212265c3a587cd11c20f4c1b582fe82e755d4181414f881a29f4181845b06da038c3d98a890a7a212c27f85bb291e20244e989e30d720cac1d289d128ce523c4f1814f0b624c743f6860b0b76104c20a89fb128253b444689c702621a0c45892b702e513fe29e884b146627c43c284f728ce2c44a51870b13922674a8884fe8f67072c3d94809a91e34444e947b38a7a29cc3c2948f1f1627b23c2c9f111722bda29ec9f5291e2c2a27fc18f291e528453040e3860629f420684ff01c614f42e186b9146114f60ea878481c7116c2d48a7d109a0db418184571512038c45c85270a7a1ecca9e850115f11ece2d4884d279a0754509453d92ba0ee4a5181d50b8d149e9b98a2489ff29f4181840d03aa073c3d984ff1a2227f21b6c45b060629f4544836d0a4e14f43d9cd1114611e160eb89d08a7b51dc2d4884d03aa073c52c89fd2a7a491c4ae94d31439149e1b682f5060629f429e8527142e071c4dc8a328a7b0db41818a7d235251dc4f881cb1a2228ca1b6c45b060629f4206836d0a7a170c8d4947713e2281435cc5f902b247dc1f08bac8a7b149c5558a1718660e940e889f10a8214f40e38a330b62104c20a8785263a2c449f387ed111a161c91b453d90821e145884527a33a149a1b6c45b060629f42068a890a7a0db40ea8a0a8b8f27f4a338a1c86db0e9419585a9109a0d8c013863705e617b420981d503ae27449bf854114b20d7c24985e709ea54f48718f3512ba25a41b6922e8a7b0c0c53e840d0b8651dc518815923ee0f84ae245278826005c20a801f0b76149c29e8a0089ff170c7b7947489af1a0ca3f445b881a29f422d8b0f15120c0c52384ff160a2c3c26b8b1328ee075c4fc44d7961e18cc31b863b0c5a1894a27850109ad116e2068a7d0606116c50d919d288227e435c9584883f211420f445b94fa103422d830289ff171c58788091436116e8d4948f09fd0eae904880126390c0e53e840d0606116c1d58b0f0b8f202452343ab88b6104c16c840d14fa0eac181897f0b8e4f4450b89cf0f0b071ca338a328b8f2a24206852b0b52171ca9e81d5039e284c4ff89fc8b8f25741dc94a303aa28740e7946713f914ae31986370c7618b4312944f0b8e2c4a22dc303075629f4295845b1096171e4268b0a88b70eac54983030756116c57f854514fa14ac753840d12fe1e143f985c70e0a1ecc5738a0328ce28b23d9c4130d1244e4508882d2796106c4b0896b2ace1ecc553482d802e009c011801f15e2510cab38961154a25ac3d9c7990656255a2e3c40d13562bfc2a28ea712fe2a242098017004e008c00f89eb0d1244e48a0882f105a44cc1d383a5142229345178af1154a510c3d989630b8e26744e18edb148529369e592db16b928466958b0093d72bfc5738ae515c2510c4b1899d1db654444f58a4093572bfc2a2897f22864f44344868b15ca2b84520944312c626744d5951113d70abc52b49aba28618cc3128735228a0abc381478595fe151454484130c6618b43988875228e44f4385944a88b729f41d583030a5610344bf8a890c6618dc31d862d0c4a116c5728b03289e1a243c2873110ea26ac583478594fa0c0c22d94672a01116e53e83ab060614ac544845b15ce2ba442685010f0a) (q (ReplayFast.packedGroup 6 0x3c8c23b8655021606d47928f2f170e2d345a78b4b168e15741a046b58062176c2c6864f1186232c8da88950c7e3c040dd805102162cdc5298b548c9f069c13683f90c9e3c72176cee70062069c13683f91e3a0bb435a864fa29a193c3238f2f14d63ca235acf270bae162446188cb236a225431f8f0109d201440868b5b16c213f403c463f85460a6c79694011e290c16798828d060a0fae0888ef6860b17642aa8b5513aa2d84425884516c62d9436992e5060a204c3388a66851b069c2ed85d90bae16242c5858d04423c5414d9507053a0a647808f2d09de3c8c0e188210e2a1cdc795828d1e3e3bdc1f58105174d10162bf92091dee040c77383f91e3a101408e853f0a723c04055863f045e3ca43ee86ba8c7f00c40d3826d0aa65024465914d03b618fc21a8f24880b15fc30442ed9dce0fe478e85890afe08bc1108f291e2a1f7435d86770d6a121a0d3c1a705da1ef400541a787f23c743f282371e2a093c79488311dce069c3278031080a07d49ae88c28fcb10143f282ec9063101417683f91e3a09343f2cd0d0f7b3bdc13f827b1e56203c78f44058f7a0874176840507f23c742ed85d90bae15542ac858b0fba1d9c35d8b5310ea0b5ca838f1504423b9c0428119012249f23decf29045e3b9c1fc8f1d0f071e0c3df40b98aaa15640f2805d0052176c2eb809f023202e23c1c5530ab21a460bd8d9e89eb05ec05342ed906229b43f28f1f1e6210140d3877d07f23c742ec85d70aae154c2c4858b0afe204c53087330ea23eb43b1875f1e5a3c9c2738f290fc219a43de84f510423c8c1768f1b0f06471c4bd869108ae11743a78f2489eb4bd476384f51dc52986530883114da1f9478f8f31080a069c3be83f91e3a176c2c5858d0afe07fc3f090711bce2a247968a8d023e04747738f0103762a84791882107e23bfa550c1a70c9e0a6478a822104a52a36796840507f23c740d3877d0afe162c7988a6d106207fc3f0824f0bae162479384e70e7e4bc42668f010536046414f8f151dce3c8c11083f10c0234ca544c6c90ce24fc4ad288f30e6120c62ec858b106229d6150883294db15fc904462f88c218ba3f2c1a70efa17641c68814880b069c3be83f91e3a17642048405102914ee2bf853a834f069c1fc8f1d1e5e154c32d85570f261f5c79888111e3e1f9419e41a79e56069c13f8ef694d7155c2a986550fb21e4a0d3cf2f07f23c7419e8f3108121f5c795864b0aae154c3c9880d0caa19840058f29034e3c9401f8f2907f23c7419e8f31081235842c4857f1a1a4534126823711963b9c2458f15112a11840298d8703aa01ea0d3c3f91e3a176c10e822f06c2069c7734a678aae1554329932687f30fe41a147e584f63bda3dfc5db03490fe65338a6b1e563cbc192858b0afe203c1cf8f310fca0fe43df8de094d73bdc13f8a698742002c1cf8d691ac203460ea81cf01a2324a533cef710223cac13f83a1067a20347984a61806e3bda2c0c055040d146e2bf8580870f108c1c3851a94b302dc2614a5791360312303c1090c0d295633793f914f61c42529c1c700e929362668a49a7f2235c45480d8948f0cd464143338666348a520c5150a323a7a51bc5530bc5287e09890b8943b0c3418785d2942b170c04e837a94232844288850d175d28465d485191d3907f6362940103fa0972506c02d022601e2303c0550156181a505c8750faa2062502c8550c19280e0378fa08fff04c4942442588c210923c3c759273900f601e87868623166418840e98ffe03a226ec85309b9280601b940a93ff00dcab7462f806618ba4fdc65125f9238641e88e0903f00fc40f49eb805a503a1e4c86307910c0e41e830293cb20f4955407f8bd201fa109c0870425278e1f28a8c939f517c8bc49bb8c9252da4dcc5e7137522f62ac88bc8b6f08ac62c43058f4a16da176c30505d926ae0358fce934b193490e497fa926038a123c043048d255ea2d80e2928348cc07141b389e606ca1a0c83d06811f1e41e87c6926f20f47d445a38b46346a470c4f72a3922f62c694ea917317a494348b39bca49aa0cbc3af032d208e5c581cd03a632e49b98c28879f208c4d283ce870b0e14a2148b1878a08fa417c7a70cee4fb2416c00d1979209e0b7807a903f194499281da8acf04ac2b380490291202640493810cf9202601b84ad0212031a3e6d2090a991ee62fc85e30b1a06f23d9c4f517851e16310801104d51b560a78d568d73170c04a81828d1f130c2a6842d0989173e06a88a31131171e3f98853106914f6adb805689b7003457b40e3a1d6038a18bd45315a5066e2c289bc81c7066c9b584db1076066c18b805701c62adc0cd81cb13c9136e07185c70a7a066c55f8ab72366136a2e3c0e30a7a2adc0e7819a8a7b4dac0cdc0e314ea066c512453b8ec24cca293c937138e0f4222dc45b145513fe0ea8a2a89b7071c506436b8e162114414431786d60c5c07190eb157d0f1e060901486d70dfc1b54317862e0f1c07184db09fe03b40ea92df141913fe07188ed156d136e0cd83c689af2574a21445b83aa27f21e3c0e3062e43ac51381cf09ad0c5e1e3836b09b60c5c22d80e3151213fc0e68a2710c61d8c95244ff8a064cec0e68413145e289c40f8a2d08363d14a3543179512116c18b84ff0bf6152c00f802302022a2422d85030c6618dc31d862d0c4a) (ReplayFast.packedGroup 6 0x1c2c1e74ab7869a1ea496b4ab38132525a2e6c4ef01c5172e2e685ca955b05741a695029557015c5c347858f0a2fda553caa71556420c1408fd2955709f413f9002954f405c84a827b2235172e2e592c4954b4b142e592c692070ed4481440d8b5e01cc2064aa3a4763daa550cf99211608bc88f4a8d80820482544cd2315122a32459d4ad2b92377441f8de08e2b09e47c647138e2a4314389827120ed0cce4598c2b06663782546cd371a6620fc69c4a89909a21046aa448f891e530a536d53b26f6206a535c0530cda4e82533c415082e139c0714a61aaae205a529c2ed09091f1605a81a88d4b30fc61c43218bda54fa108c5c516e60b8c35292d6825705744ca82110f8a0c84095923e935b210c9e5497b8a1e3522466c0432385222624988b88337066c904474d8a321d3243fc60b0a9120c60a78d22905717849d14827932e1d22404c5df1a391ff63fe8b610a1a2d623fec5190a1e351a3fdc40708791f9669084ee8f7f1efc6ab8d53108604946ad47bf824a053a3dec61f0c524eea3c2cbf908362fea3c1c08d0301062e27384e90e0a033c0c5882a8ef7063c9214747a3121d1a3abc51f0c191af659286bd0eae074c0e28ce08eaf2c940e886bc86fb0df4aa9473784fe2022218c4310e6e418c13c8fcc8e6f09fc1398fe488634034846827121b1061e0c384311af11c56389827904fe417a383d495135a55e235ecb250d7a07540e38b488d7b2e840e48b408d6b1cd4a0946558c9200e4211464f94ae2242321c647045e453231fc053044201e22ecc27104ea3c3a2c5c61f284d157e11484fa8abb02b4110827103f914ee3c4877a89f700b4a7d44bf872206b2243c30d0b35101632c82450d6d0fe62e0848687d7038c9dc873087171fec3fe861327750bbe1778f74868309c46c140138026028a182c15d24ad0c060828f7485f3485c3838caa85df42b411790568387059407681c28513521c071420d886e1e1421a420588f24a320d3cb970199061e19b8431180905be8eb95aa8173502447140678b1a15fc0c4402f834e3c2c2ab855901723b9c0178ef700ce08cc12082c51e2a3c740b782f1117a3c6c17c811116f505be05c8ee7034e3c2c03382331e2a014c1228f29005e087477b802d05163cac14485db0bb2155c2a985590716044417782f52422234446b8917112a483403c8f2508ae4612033c1a71e1600bc14582890bb220640d38f0b005e0a242ed8e57035500be0d38f0b00ce471405c8ee7034e3c2c033937d1e1200bc10e82330482091478a8f1d1e52014c336816f1e4a1184413888f236a083417a82f9040a3c6a0b7c1a7230e3c2a033c0b9034e3c2c2c5857f1e5e019c0b78241048a3c7479487e70f8255347948ee70b1215fc792848b08c237ba0b7c1a717fa3c2a033c1a71e16176c0b78f1d030e3ca432c80670355061e78481a71e1605bc78e824123823c942af80b90b1a15fc0c185890afe02e4341848b1dce3c94230855302d6316a0b7c0b91dce3c2401781a71e16154c2c6857f064a05bc0c38305043a08cc1228f151e52014c33686430f820c04792918508ae372a182c0b91dce05bc0d38f0b03c617642eb85530b12162c8e08f250abe2fec11282311e2a3ca432c829b0cee0a74a8384051e5a13bc63a8c710e1631aa05cc1a71e164b3c0d38f0b048602e472b85d905120a2c40c40b9834e3c2c2ed83411e120c1478e81a71e16010c12185530b1615fc8768f392382198c7948f251e5e1f9c2af87c11a9e089c78a94ff01710c160d38f0b259e069c78583050bb60d0614481aa860b010c2a9855902f60522176c04525050a3632382230cda1a520d3c3f91e3a1e0c2eb85890afe3b9c18283411e4e0fac780810d0a76069c32986571e5612fc79284870952117c5d441a7860a3b9c17682211e2a19dc0f2853b034e1014158828c880b1d7c3aa943285db14ec1a08f271dce0fac780810d00a216242eb84e907f23c74182824f05da00c43278b5b16be232c27d94e086833b9c0188341080a0bb477381a707f23c742ed85d90b161634780855d0802102416481bb1e463cc4419810b036a2d3c4218b488abb3b9c182876907f23c74127853b051a1ad229dc2b3034d10161828769034e0fac1598f011dce0fe478e85db0b1a1014146840103763c8c08581b516950a3677382211e2a0fe478e830505da17642c5828d2a0e50c479844059e020fe478e8305049e3b9c0858b6087d73b9c018834185363c54110864f118646d431f43059e520c141f58ee6860b3b9c018822f0c9e232c44a91d705da069c13683411e4e101479683050eb2115c77b853b094e031c0558f01023a4cd229dcee708c23c9422b85531ada1efa202cee7006208bc32788cb112a23341a08f271112230c8da81a704da14ec202887f1e5514ee03c80510c7e3c021a0c463060b01e402880531e020a6c78a42ed9dce069c1fc8f1d060a0d0415782ec880b154c22b84611e4a12f43a743418afe1024904430580621ccc29d8f2b0c960c14794822f0c9e2334444895b06821d5c3b58f2d1e4e19a49fe4341860a3ca429d8f2b034e09b42bf860f0eb221fc79643058afe1d9c3b4860e85db3b9c1fc8f1d0bb617642eb85530b12162c2c68405060a0bb427886b5045e08847948f150fba079433b829b2a0e0a7414c86bd0eb650cc78081bb09de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e923c0c00d00ae2e720f9cb0d24124f3c30587810b3a55ac887878515da267c19b888d19e607cc67d499f99ea267c67e4aed95da333a446c3a90fde22343448cae97d731d45c3841b16852c369e78c32960f10343528709160e2c340e3840d0d4a1c245f58b0698733a5473b4beb98b631ac02b8e78961b1c245868b06977b312c0068c52961b2c345a8c1cb1632015c6214b19966600345944b0d98b6312a583c7810fe6205c964865b03364f3c30592d12ad60c4c887911f126a1d940e882c515672d0c5a6868916951e069e7860b2ad6327a384c781196e4e3465b912d220e0f8c17a86bd020631dc63d82a105260a7c14c912921ae40dc85a87090e1601540578b1901b11e063c087c99f020a8497347818d7a1e045598beb19c233446828d030752528c19b8797138e27344b589110f9252ec3be94cb19411e0635e87811567015c63c47818fe61c9c6708beb1a060cdc1ad90f88d4b1e041bf8781289a1034352492b9732422a3c6c27120151e1667b8cff083633ba352c60b241216cc7aa910f270e1e3415e892b0d4a071455982b708fe1e14053911f26622ec2559c60b21f205c415b8b068f0b0adc23f80a7223e4cc4a068bb28d4b182c90485b31eaa443c9c385870b0a3cec79e86a5076a441c20090f905320adca5990b50f0a089c88f492ba53207145eb800d17791e369c392090b0e16143058f3b1e7a0adca598c388f0310349aa8cb6868f0f141a3840a88eb0a7485a440da366103468d8f3b1e7a2c342e2892b225a441c1f1815d16a251643d48ab723ea0d342cd87890f1a4dbc171922b102e269c0c991a50f020c7c35b821708ea0e448c0492b961a171479d8f3d19c2334468283a9220e0f8c0ae87a9156e47d4495878d26de2acc49e4b0d991644b467591071dc63afc76f8e5d161a2c3c8ab83e3031a0acc0ae8da70c221b8476b912506420ae4150829f1d9a354ca859385223e1a347574c8b99c233446828d030752528c4e6891129b20acc65094bb066a0ae4645492b99e2340479d8b490a2244642a7892b0a951036a208d490b8a4b9c3d287f3102e20548388789151e10326a4cd1b196e384c675c00d00ae33aa68dcd1b06a652bc158840b056e0a6499f95271a3d346e68d94af1c2634ae0068df69a3752bc65b4ceb9772072c73a4ca78d1a348a64fd10f17d32f945f4841b17c531d65a281d117c931ae35e93cf18d630ce3058f55186531ae62c8c5ba79e182c7aa82df221e0034abd4c59989607145ce4c43a7264f3c9048f550b7a443c62f8c67083631ca61fd1250e9e443a61ad393279e48247aa85bd221e39b473c841b1d1530ce49a910e8dbb30d461986dd1d2d30e63b2911e982b305473d83a71ca530d66718d090752334a619c3af076a390a60bcdfd182a332c1d48cda982b0ebc1da8e3a981f0a74a934c098c822f62603ce4500ae331a4a7c05717c124d6a0e8cda920739147218e3907a238f2439c4930e1613dc43943218fde0c844e2890290e717bc4a78935138a21cc26a4c0584da45b440c9557116d2fee7fa907504e2430a5fccff520ea09fc87a4bf7919a470c023818093c320bc4f04bf58d9a4c325e5ce6b083639da5cfd087200e09c48694b9b974a2e7c5cd85cb17452eb66728cdd19b2172c6714aab9702172c5c24aa595563a2a2d7c4fd0b5e1e84385844115492e5e6ec812f1ba92e5628b83d08b971e5c3858b950882172a5cac7970bde1a24293844121212d761e5938f01fe4f02101c2031f3129ee91694a2921f19bc1058a7b0e1d15862b0890f16b924de664893719951f1e24987c6972313f41e8c68907a1265e24e8bc8926f24dc66647c78d161f1a3a5c5b30826038c4a0877510164f921e8c70b0e96265c49983b907a12ab69258c1a9377299c8c5478787ca0cca39bc7a915591ad632086b4884b1914212471f81561cda32ac11d0f0d0c462c68310833721540cd46438062190a29dc4af0ca90f6e3d1853a83870f6c0e1471d806626ea0a2c5b9028918f638e87190e3e038c31e4b7ba5ce1c6438e92eb01c60b8a3cfc7ef0f3d2de611493c682fb05f47d541b98bea06e25b9c3052a5d2d8e05791a696c3191c95642c387ca0b0a5acc33717b90cae1958ca893b7461c4ed4b539b7e38bc7198e2d1c6e2c947104b3797ae21145e94b25a77e107a26ec4dd0ec6255a51fccf9088233b22e6c415082e17321c5c38b147d1506355854088670f8c6629106828b05142194b19a846083a583c0a71f312c164108ffc960313a40714aff875a0ea4710408f81c6023a57ec6db28f52bde1d483af19a9150604c85412b652bce8889081044642aa578d185098d2bbe0ad808103112bb6664841b1995209eacf8cb08857131c261842b254d119e282870b08ce209a275c0fd17950c9e07f84ea84bf097c1934aeb87b652f2571c65312852b16346846a933f106c67645c7933e171a540c51f235d21663f9883885d726f437889a882af0d3407185c510b21e942fb86ab0fb20bac8b185570616006c0ab931a933f1c7c071491393e207544e8461388e2244a206c72f01c6184a1efc0ef133d0c6e27e840c83e7106c675412f8a2e149c49285b100de0c6a031c3df02ca1ec42fb853103e62a040e085db0bc2018c09786050b352b0e2e180992b1d2af6442854a9573177440a418b831a1fbc1da818a879f) (ReplayFast.packedGroup 6 0x2e4174425d84ba088c14d90b484bb1b140ed88c311d609722aec655053a40dc85a82232b52230c0ed4547850e4ad414b8ce92aa113ee01c91d308450a9e845803908ae2d4429d827f123a247c4c488a1019a032c05680ab21ae40dc153811522310a9e24082a7223e1ad4894437586ea21dc1ba8f99201600e40278457224a1924257853b123a247c4be88a1112e1144136827921ae0a4485a84fb223e08a4336892d0d2a40dc39a82a7225113ee32c8245092b0804238c0470359114608880cc86eb3e648058039009e115c845865106ea4494210845122321d8c0b7827121ae0a54a288291206e194c85a8105223e2a8427d416f884211c488f864302de232a238c763084207cc2fd8f3b1e7a194ca2890d7092a030c44e91bd27d20874110822b216a43e48a8867706221f4c2384495820604142a5903709c20a6c2ae4451822612ac9f54375a1163e6401c84af0a7609fc40f891f0442228485a925104970a6c81b41878236028a099c671049648e206bcbeb0a1a1252027d00b01ae04cc027875f0ec6108488f91191c0e443c21f810301ae402c099804f0ec644645f4875f223e10843a881f3007210fc22e86450212140c21190371d36247c14a86e51142435c84582710195013e099873301ae402c0f985fb224a0dd488c811f0ed21d642a3911f22521b04372908b04fe114488780451b7249ec05392b325760b1c168824d009e358487c9321030d1b9612180430146017c02c87e488a3402c92f822d043a43e4213cfed014d0dd689284f117d20dd408182cd023240dc0558427223e1db414e90b5087e443c8f0908b04461c7a21fc45d08a1109e3aa82cb1e7244a4887908b0072192413f81a686eb2fa48928375223e04545d4845d221e47840228db92116029c13f82c716dd0dd65f48755059644a488780390c9204540d3826d04fe3ce484541a7819a4764a54413381ae402c0f985fb02ea44647518be9026629048928beb084204640d688770082422c98f910f0ca24fac22e911f04a2194c30c95a709d905d608f854e8267035c80581f3095a29045f58119035a40dc0558133223e1d0c1ba910f23c22804845413383e612b45208beb023240dc05582510596443c01c864902ea464c06293eb113a144c8e88d4719e6109c0e781b51796441c1648401116210fa06bd00b01ae04cc89282c1034d1146255864527d5069e7cc87632232044c3af911f08c62ea4255910f23c22a8415d8b5682671ccc7cc813322321da43ac81a72251103632084af2afd069e88f8f99034e443c8f0908b154209fc37241a78d8219042578919241904ce08984ad02662ea416682d31b0a34ec13f82792116435c14890b50452453c88f4133895a044c399802d08c6117c88f910f0eaa4784894908b0d8209fc32581a681af3e6480581f30bf6035c099911f081a44642a7811d020606b481b805108a222b4887445190ee3e64230845090ef06b414584d9a6fa4db2228cf9920163cec79e908b160e4684136827121ae4ad40d485e10659103680580d7084204cc88f8f9908a212ac576840d221d11462318113005a3a7c062873d113a44a48de91d11bfe443c8f0865d21164b441368642884302b4055893521ad04ce7cc802d03e617ec32994511286435c85a80ad00a604cc88c854f0a8a047408184c9206e0364452889b24a209b4138858b080a422a099c65328a2435c7cc81f3022604cc286850709562ec488791e121162c1c1388d41058a3622099cf990226194c4a190b500a6514486b80ad03be00b4062889d113247444498133221e1d3c206c57d263d04ce7cc840f08be108443b842300f201dc099864d160e414c895828b26f9035e7cc900b03e617ec8928c330206103488c8545023a13240d6903708a2035c257910f23c227fc84540d7a23e02ac7cc8051005a07cc062889d1132474444988a307ae035c88781c923c22a844f5445183e63e64619811d206e17ec2a284c908a212bc26c910e88a302ac7cc8051020600b4062889911460362206d125095a103488f874308c63a7a206c1f31d4613c489292a5081a09b413f82792116435c2028295016e1142206c4ad03e630cc081802d019a22748de91d10e3a443c8f086572116250c325840d27c530ce2fd854f2232044c2568beb9776144c5d44be9895a12ac8928e07221d2e76083903696a312b42579119161b11e4887455da252157485a4b079f32422c55082210ca6250c85a45818fa6019210ac2a7206d07c617d858082cf2d6465d404f85ea08740278167042a114c85a806904a2090c88f908b2422234446281f08af315e45f14329984e0ca46de4aed895a12ac61f4a8b97fa06b249ac295206d07ce1dd81f2911b40dc083900a8f0b1c2c3c547818d8a229c45291ab02764fd412e821d0e1309b416b46aba1ca3a842848eb683e710f40f946a58a122ee2219ce750a222e82206c221216907ce0f9840d086515e662b8c5e886710cc8d9898d23524f3c8cb8f55221e15e43c089348af34f3c7aa910f23661e145f581d117d110ce352870908660b0479d8f3d0af21af2219c433111a33822bcc5c50f5247d4173893d0af21aac5454709a49a1a9665b8ceb0582455a206c2bf03e71034352870906fe07ca446c3e31c8e441a0f9c40d0d4a1c2458381f30f021e160e38b508f032ef40e28781186a)) (q (ReplayFast.packedGroup 6 0x402c253811f05460a5c81b90d7015609e4a0a88e323ae47240648039161a0dd2154c0cb224a04cc88f900b053a42d4336829d216a0a8c81b829721ae1b0c13c91fe84b704cc88f825b216a013c805802d094e0aa481b80ab020a031444e91ab124d0aa615180ca84b7032c8928133223e402c303823305520a4481b90d7015e0414206855c82674494065804f0eaa19c4805825b0c0e101409980cb043a0a5c86b86710eaa101422b804f094e00b48e4889d23a214ec2ae4607809e402c89284a7211609fc2b590d7015a181c325456b852e032a12dc04f0196080c85a900b0ce21d54892825b2116101414b90d70ad604ce7cc813308fa131a2b5c04f094e014c016856b113a47222b5c45723a2224c29d8a0d221e11dc88c425b809e032c8059125094e09fc33e88cb23ae192c14b90d68497014c08b93f684070a74065c04f094e44a410180cb054e3e6412d911f049642d4114900b084200b43179401221e234425e889b2232044c062424b84b6447c10180cb054e3e64145804f094e08cc8e0900b221e4cc4210864527d60414125425b840615ac065d08b0196096c81b82951731096e8458655223e190c85a82232252013c25393f911a2226c8058421006e096a321d08b0c86032a32ac0cb211619545cc45918ca200fc110805308be16449fa4655809e080c84580cb0c8642d43af9129094e0a5481b80552016108401b8107018a227444c91ab11464fe406c821d2a4e088426484cd1f32446408f848108fe1f32321c291173118fe02784a70c86195446540cba11644a402784a7019618fa32ad1d70ca9032e101908b2252013c2538295206e0a4485a80552016108401b80cb113a22644518657221e12f488c84cd0212036232bd1bd110d18fe80590d708421b14457864a8407080c31f826d259e195a31fc20304da44a489286950c7e435c13c900a8c7f3e6402784a7052242d48a7911f0452402c0168295206e0414055863e8d2b080c32bd1252116114613f900a840744a4892804f094e080c88f86b5130a261c47591d108a2195c7cc869521ae4fec056900a8d2b090c2b982850cc61994895910f23962ff48294657a252013c25386b51312475c4c291b50cae249c85a4657809e129c14890d7201602b401680ca88a344a402784a70d6a26248eb908b08a2435c32ad00b0c9700dc9104451809e129c35a8987237a422c14890b5044619f48054203a24a1144101900b009e129c016864b048a0a148ee4451a24a013c253908b201600dc228864ba1ae02b40658607913223aca0a4451a116013c894912508a23e64805803704a2129c14890b5052a40dc05586070196446444e811f090246f4053867d2a4e05ec36b905288a3422c32591290062402c22890b505360a4481b90d728424942228c031009e129c11093e91196475c228463fa7f24afc062455da362443a2a3c26d2385061e02c81868267120409944fb82f63f7a256c02d0156193c4964375814601645ce425d8c9255b2099c753026507ce3b4848102e9035e06b81a78a1e29020b7c7b3177502e64fd88d0809f02e488781a70cba05bc12e80b9221e05bc165911f009e11e488c81a70cba115c805908b03e609b413893f121ae44a414a873d206e0a445b090b483e702e4887816f0596447c02784792232011420981f30c8e402c01b842106ea22748de914d044642d40f2805d12010dd6061850f019505be05c910f02de069c10ac28b230d05be05c910f034e013c845900b1f3200b432e845706ea0854089911902de11dc323911e86eb422c7cc826d04e24fc486b91290d9e0a54a288007206e1ccc88f8aa10c8e19a4496939f0d2908568058421211600b4061889d113246f444988eb0c86447c10a9037053618fc85a42158ebe514486b908b201624b4174822106e9069e05c910f009e115c8059125042a11e41658b51034e090c8d8428d815a1b0c82986e7006a476a0d3d11f224a44643a1900b21160a3485a81a704950a36111828d276a19f20d3c27f006e1904084871f034e088c1bac47522510856892804f0172443c805821506ea10fe136918686eb02e4887900b009e08547cc845703e617ec1ba911908ee447c320843f206e1954894873516f242d411991b0887f02e488786650096402c016804f08ae494444e8893125a08748f743758172443c805804f042a19940258f99005a115c08984ad019a227444991ef043a08cc506805321690856845827f1f3200b422b81f30bf6085488c8477223e2a8432188cb23ae494481b865522521cd49db4215a11609fc3258f99005a3cec79e8113095a069c0669129113a46f48a6821d1542088460786570eaa473433890b506221f4c8c740b981720dd410a9125054f197c12ec28b21d9085605c8375009e115c8058b51042a4464240911f04ba09b4967425d8a7624744c4864903e617ec27d86b5015644a432a9036842b085413682791e72435c88f8295206e02ac12e42158a7624744c4864909f652a405680ab2252085486b40b9a016013c1ba82a7224a422c0f985fb1e763cf421080b904da09c486b86cf052a001c81b911f04ba446408f876308e6151c2a5425d821210fa05cd00b009e0dd415391250842422c328803908ae07cc2fd8f3b1e7a13ec2559119023e1d8c23984810a96447c2a390d70aba44a412e9037111a) (q (ReplayFast.packedGroup 6 0x6c436542f583624bc2039c073033e17349ba82d705ea1b9408380e98dfa03a217ad375033e0b5c13680730b9a194c07482f506760d0408483010e7e401a19dc6532b4e1072180c1090c86401c7f1866f099a1b1417486ad0e210bd69ba85cd05ae194c35a80e981d2213c42289ef05d62f42074cbcd13e613d2039c19f00e60bbc4a180e9023e2bcc065c73f019503a62e693750dca041c06fc2d70dfa1482039c07301be041c80340dfa6ea067c039810305ae194c19d873f01be569c20e834081bf0c0406f8221020a3f2a06fd375060219bc02a875507aa09b408182ad1efa199405786c50f02237c47291ab120e083c17a80e909921c5c06f881d035e07fc1f187d911b503a608180e88677040c329833b2b4e0d1420ec1f3090212e448c434589da0d141a0c10720010cee081875506020cec32b8fca86030c047ee433b84da19bc1108f7d0cca1b1447289070e221324074c7010a9501ce9ba8653033e17342908073210e434c1a0900680e74dd40cf85cd0ca614841598699067a0ab48c883451fd250941ea833b0dbe3dac07480731cfe1c2c0d88e9280e711fc159884300e606c63e493e080e7194c56e81ff0fb223fc0d8853522ce205473786750bc21fe450e807307c6111c62a40e9868a3a0426984d101d10cee84e905706823f72074ce8f0bfa17fc2f593750ca61a0c2e686db00aa19bc36f8f0d1f963dac830802d01561b14365881d07c21c3c0748ce31322263c0e48893113601dc062841d06751b2e0ff85d18fb24db20d8c7030d962052074cad715aa3a5c387840d01d20f844c88dbf1c86338c8d6879d02aa1fc40d885d08dbf08847be83411e9d0d1639f83448d33194c30a93852851148616b89e7174213d61758e30833f0ad419e819f0967409c80f82711f75067e16093750ec61d7c39984f50a4213740cf90b1223a421c88a8b610a2a142c37a8d44833f1ccc0cf90ab2102433488880550d8a191c5ec8841121d067e39984cd033e352c2598f851a8a142c69f419f899a211c42685150dbe26440cf91ab0d324fe485644dd93aa2d7c42384dd16c914863998d3316aa14848559081219a444402a864717b220fc88a86c5121d148628785031a5e148469844f585824dd43b1875f15e6250c266871f0caa0bbc3008bc1035a3e1427a4943a16244741119086868b1334740417f80ba05e41a2817f18611d564a18754855301ac35a404baa72012c72b82a8930b1b0448744598b3211624b8c7f32745045e08b91129287250c80081052061250e089810d1f75016e02d89708dab34d43df86d48843014c21046b58d6a3eec0858f4e8f7f0f343df493587aa07cc32a414f829e356c4218d52923313bc2a646e58dca3f72465cec51cee211c75e48b19cf639d441f8e78915b2e945d3883f1741228669a8d33109234da44ecd351a66210c69c488d861a0d5a41bc29d053220da417c82f0fd2170405348879efa3e5413c8f4e90ef074c63f485b966207345f6481f8e761d0489047d3aa1243c23e8d0c321ea09cc83a47598eb23e423e6cb0915aa211c58a47bd8a2e28423d9c1790fa248f21eac7b307aa428a3d9c7b30442546c83a47b39ed6087c7c346c3a162421c1108f968cab195436190f3043e420a3b6d01f0442408a3acd081044242aa3aacf911e9e04247ae46658cca3e5a3a9c7532216118c7c7475388ba117c7c9471f8c861b9408486e7a066088c80f46e59f96088c80146818d02446a093c12702ee0522361c6c30ca91b5e864907d04e64412361c227044641d235ac10702223d7232bc1051ed50bbe32b82ee8d2b40d47dd827f203d1a4e13f8ffc8437103414c87bd04351a068418273219d195e32b822304523daa33ed01f04e6409a332cf7d05d23d7232bd0831f2608848564655a15a415c11690a28c97444c840827f2001190e7ee81092045190633686928abb513c2ae463fa30e56c2303c5f914dd16068fa86bc8ae74a048c9456ba3a226922aecad9162e211c585416182c20c7a23ad46116222b4c4208b0e819b012c26240c98192000c066442398024af204fd255013d10860168078881b0f74aa144058d024cba1bad3e103fd0aa69b3885b06c10a362c184ee84b746cc30580a684970b8c46e87e90b061a02101cbcd17a620fc5ea41db91d65122099c6770fbe1602065c6011d1d013e334866f215900c6065813300620a9c1458f99229e447c027822908e9013e065813300620a2c8a7911f054e3e6402784a720161084016829d216a014c0ed84bd2232044c23180c52ae201e20edc04f094e04cc018828b054e3e648a7911f2016108488793310c8a04449f54031819604cc02784a7211600c410e81db1f320a7485a8223223e186422b847d221e15ac01f86510846435c48f88a1201609c432541dba116088423a4031a11604cc065804f094e00c47cc856b21ae402c01b82710c9622748de914d03b6191c887911f04a211f430c4031a116032c0998751009e129c0188203216a014c12d91190ad6435c80582710c9618fc44e911f1126194c3388a0d08ae092cad290f884b7422c099804f094e12f4887900b0ca215ac86b82710c964e049f44133809e129c8928133223e190480586070552087412d8f9906ea446426387430cca47042b992fb04da0a3486b43758196096c7cc860700860aa410e804f224a) (ReplayFast.packedGroup 6 0x1d54321824d17f60fbc17d852f1c5107a6071854b0a9a12f48b3848b03d209347e38bfb05ee2aa455844339d463ab475e84f31d950fae0c885e286770cec1f588491c9d0fae5d0884b179d0baea26807282f31b240f1865f07d504b6096830a80e700ac15182eb00e610cc01582b705720abc1a284d102f2093435a417988fe0cf41a282a1052e4dd4364806127e205e426c81e3054e134c3aa872d0a9913669ba8061068a1b240588bfb07de1aa47f4854d0e5a134c3e68add10862b42269c55d01bd13462198073056e0ae41a284bf84a21ad2175c43303fe0adc03941f389b206b20f7d3591c2e386c4218e12829f44447c884612211027e86086aa80e700ac1518073057a4dd40f781f300e60bac04f814e82f317044d881790fd110e67be82711ed5092e7ee90031e9e18bc7ff41798f4e1cc204fc65502f20d4c372810705de029c2e0824b013e2bcc8508f9b0f9e10e204fc09f05dd092e3008b8880e707cc219802b26ea0bac125807305de047c3728af305660fc6300833d052e0a8405883f11d1e1d14143d0cf04e2420a125c07305ae0d1414584be83e707bc219937500561b2432986710c320a8c39889b108964fc415882b3068a01cc12587d90d6a07cc55c84e884974dd4015865327e20acc21982b1068a0a2c3648671054624d414387d30496144428c8af501bd07be9ba802b086607fc15e8831118e032c15181ef097f05e408386e4886700ac3a89374883b063c4554287882a105c58041ef854e1ad2015c02b26ea0a1c0f74345868a38c45d0884517a110364588dfd1082211c75f440580324ce2180cb5516ca211c5af403d915a00f4420884d17a1092e465850f081907be3678135835243ac4c0403d97ae211c5e7402b80560adc0f7402b826a4b9c01582b903dd00ae09a803d03de09141208e670fc64dd4145833d054e197c0f181eb14da461c00b8a9f04961bac37786cd0a9e139c5d5802b200244448559115221218bc39d80c106890bae14593d2855b513c2958ad8826b00f409a937505160ae49e9413583de00f41568245056e4dd4153828b0cbe078c0ff896f137a0a7c2c285950f561ebc2e6813522ce4bdc8c3843325aa2eac3aa9111222a1cec19d42ad857607be9ba803d0516067e32f8494826b26a420240cb860207ba01ec03d05720ab414f896f055a0a7c01e82af067a0adc175937503fe11fc5cf80b11042032c7f481350dde0fc456e8e9715be1a9c0cf4135aab2152c2a780fd01fe03dc35886bd28fe12fa065c73f068a3a5c77080cb0a2a140c759813525e10ab620e87c90559120e01785d91df10d167188bcc855b0bac01e82af083a0adc23f833d173e0ab49ba83451fd2120c1dd843d0b020f8a172cabd05ca10ca241c2b70b9a0abc12886530d421ad42198e3113de459a1a2c601068a1cfc5e642e58bba0b9223fc78911fd1076156803d056e0bac0ff83e1137a16142cc87ab083910ce38186cd157910769ba86bd2b3a4db40a19328868b043c1a2433b97462f4c4268bcc85d70aec01e4203a48226f2030c65b297d00f601e82bd00c1067e39d80e9a106400c13890ce816341f486482711ff9018601e806101d202c40a7c8ed05562c72058c3e50f7e053c36a4061807a0af4074803d00c202c44a1865506a61b940cf82030e76420c867827105620cf2101c8ed26b5067e177865506a6029c3008af308f2428404fc1ad0082027a058c0610ba200f4074806101624dd4205819f0fa61804158833d173e1cfc5e6810f0839067e14f833a816317441ea4061807a018417786550802067c156406181d24dd401e93e100c2558c9a882b1067a542c5cf8fe9026a1cfc10180b11d96133420e840105d51076205829f068b04547dd40b18a063b4476940618d860f5420082eb1e3200ec339935105620ab419e950b026a3fa423f81a90bb6018405843018406210c4248bd685d71cfc30082031dc2045458241efa7322f3a074c2bf0079017e37e82ea807b00f41a2834100be03a408c83d506020bba074c29f12de07fc1a0937505ae1c0407481ef126a107417794f722d507be1f8910081d34dd437e87010de213c453380e9019610cc20681ee886721142888ec0881b07fc3e688cb0a163ab434f80df85c64a4a065c84f081900f61a2805f01960d0401e81ee81970acc08e833d173e032c7f4403d853e25bc0ff834126ea0b5c38080df007a10762e88934807b1edc8808759222a1f4c41094f705961f6473d904d0ade442488b8e8d083600f206fc4f114ce037c20e851908651076747840d8a1e232a1a2c05f053e4dd43af8763056a0b0419e83450dea3ec4544840d09ba3fa437a841d148a35141e4850b09f234fc6a5844b2b6617041768982883b211c4bd440d9a662d546978d390a1e44044109114868b4dd43af81ef85de19540cfd4f7035905e6373902280bf4dd4156819f0682017c78290231e06407c3b6821f04463d74815903303de194cad3834526a200ec0ff848326de10340bc835e868b3c0c78287df0b3605e4446434180e61f2417ac8a105ea212c4278d5285eb35444268d5680e72274039884f108a3552039cd51108e356202fc19f00e60bd417786551286047c57984cd0e7e180476581ad270a13b402f84fa85eb01cc159833d033e4dd434c8341023e3fa45cf84cd0e7e0bd21a0c3d50603)))) (q (q (ReplayFast.packedGroup 6 0x28fc67a80e719d90dae8ce83e500ae0ebc1fd8909121624cc1dc869b06d6107c7528ec921723aea1b5ce551ca2264c72542c3998a0dac161832b084b0d5c49b436b86d627144e6869b12220fec19281811c1a37ec50f8dee861f0f94187815d03120fc61a482d6861f0f941c68cc507c60df419283fb061e24241dc83f1242632aa1f8ccbf2946330a1bec181031205040d088810b1a165c0ad85e3016e10c40f191871b6a56e4250848b2a950c3e1fd890907720c3c90981cb16f90c3e6d894a31b8105b60b683e51972015c70b416da2ba32e2070c0e107ca21a441d816d10ca21541878e1706fa0fc4688915887e30e741c683f11cca10941fd83a3074a537471b4425a33a3ad492c8ed5121a249418d82b91ab50fc692c919d28320fc448483fb0746537457f43f1877234441b5cb5315fe1e84909836b1ca90df60e88b8c861f21940e38cba85eb071c683416d81c22194615413f87420e7440785390242131c52c829f230e10c2070c2f50f6e0f94434883b0be62034407880510aa0e741d0800b02da063c98e813f068e0cdc1ae919d07da49641be83f10aa616cc3bd89db146e1c1c05b861f0c4e1c4c22a80e106b60c3c24343f18dc20cdc3db83e50be634440c7835b27ce412479b815f0292178c02383ef816e1c4a1becdfd06ae39245c88e4c86bb0d1c19b839d03a20d745c74347868e0c063db8300868f0e746168357183504fe98e818f07420e743db83e50be630a419b8347233a0fb41be877b13b655e451b8707027e02dc31380290e2603840cc830d06b50df66fc919d031e374470c94a3138a382c51a8dec868f30a40e88b8a82db21a41d0839d10aa2014407880d0f6e0f9441d85f30bf610948ce805716b210e41f783f102da154c4ed87070c420df41a3416d96b232f43cb8357199205b4667443990760f9402b8cb8884b0e7442a883b0bf60fbc19b83f1001a0744206cb4f06ae2cfa1f8c3371bfa0d5c0e38cca87df0fbc0068bf116b20d5c5ef43ef9bfa30ec4b683568793071c0e88b4a878f2fb40068c6486eb144437083c685eb2154434883b101e0e8400582eb05ea30b40e381d1197a50645c74341838e2d3a17ac3a1073a0bd419b81d1068250641aecb7d06af0ea4ac5434185ea07440e383371f16233c3db83e5068214e42638a59230e0d1e389834585720d821a0cb4b167e2d0c1d487ef02c50bd67c5838d05ea0cee3db8c1b0752528c4e6891107f60c0668880be85eb0f941768b2100ae2f8c5f68b9317222f9a176c1cb17b90bae402880d0be616cc3ba95790c1212dc0d08a3685cb17a41ae42bb801a316215acd1106b50aa651a89c4847f07445a7421b99ce003473d4219977a2f820f4c1e91e99080e0e38d0a83d31c547bd41a3a98e456a0cfcc55038a339a0bfd27f0c11053e0a7817583a2072c5f7414f9666037e0e38b4c80e72c6458d403b807609cc138901880c3437c02ecfef04fe41aa01dd09704f23f5a018c031005700ac14d803a807b1d4c0a7403b80560a740f280df0472173402e821b26ea0a9c0398291053207a401d803d03fe1d8c15a86f5067a103406081ff200202c45cf84f90a1e142c410817f1f0a3b3a01dd37501be0a9c0158239053a1734148803b03d207940ba8763056a1bcc37a86eb07920cf403082ed05ea120c0d180a70b82121433f922682eb00ac06f823900e60a742e6803b03d207949ba82d70e021bf4378806111ba05d40cf85c1244e1f8433f878f14a5067e01581e900e6037c11c82d700ba50448b5417583ca0a742e688dd047205d49878abd0a96489c3f085d70f6608620bfceaf1d62210473440df80e600ac14e8291053200ec0f481e526ea037c3b182bb056a1d5419e803d106e0c040bf875501d23fa40d880b1173e08bc2318821203e2ed42668f85178d05fe379849481bf01cc015829d053207a44b786b5068901ce015829d03ca0adc2e6807300ba086c9ba82a705620cf415f8291053200ec0f480e901622e7c39d882117aa3b84205848305ea05fc43b4073a89a0ac419e82b7057e00ac14e8291053200ec0f49375033e06c407480b1173e1cec41082a917a900f601e833b0e421734101406183ca018403988dd105d00ee9ba875f05d64dd4329802b0cee07a40f2803b053a173411f82d70de2037a11fc02b26ea0bac33b803b05ca0d1c11f42e580560a7433b82eb26ea194c35b82b103d207942e6803b08fe459c1729173267e0cf414887551fd22e7c39f82f782de2f32175c23b0055086610c835683d30b040f441a3a3ea068a0f4c1e900560bac14c896e85d70af40f482b900560a6414882b3067a0bac99f8b9f01621b1c07442eb857a07fc01582f703d217340f282eb26e90bde0f482b900560af4159833d05220a6499f8bfb173e02c41f788211bc50bd67888f131e41068e02e85c503450bae33b86530fb24a4a0f4c29d005506c621c8f4e82f300cc212407385c61f8a015c07300561c8403987f302f20bac015937505ee07a416b83410e5e06c43e482a30e02152c19d871f15e507a69ba802b00e60bac0bc87f305ee07a41ba82f50dca0bbc32a811f15e60fc48b4916a85ef1b241458d1314e907a63e48072802b00545e4417980e61fcc175802b26ea1cbc39587c905720a8c14b82a1055e0cec4198179067a16142ca87b10f5602c425f81e91fd2) (ReplayFast.packedGroup 6 0x1ed225ac34510ca49bc0a744a584ca53c2202c04103c6233420280872b2910168c3953b098906160ae834903090d1602e840512a6125408f8344892b20342224345873a10141a2805d107617ec1c688690742002c24a84a5096a072c1ba44b58f6e2cec65a8cb1104e32e48cc85e9096912964a984f10bf60274a6484a5001a0ebc25f83351a3112fe1fd89090772528c6e444a5948e0d5c6668ccb19a61f1c642449590d2203c202895309e216fc1a2883b150214c424a81cb15562e2a24accaf19662e4465c4439823e0822202c86d068a10141ce83a1001620ec02b8b5906ae015c655440da33a017429c930114b2069421c9255049a3f7a202c34505850df60e3840c868b4dcc1ce881d0f6e063c436805d068a203c402835d874234440af835b017e0fba0afc18f27ce06940af8d9e868b20ec1d0835d001500760c7801d003e496a00ec18f24b61014007801d00b215ca190c539098d0aee4328c528437219467241d9975a339a0d1c1bf0236068a070c18d0641017602e839f01c221a46ef405d843646741cf805d064a0384434883b0be617ec406880f100a219442a839d074235841be81d90aa6557c6e695790e0e125415a81a10c3e37646eb918d0dc20d120ecd19d064a076415d852d24b203cc0f48cad0dc2015c7b38def1d1635b484d42bb864a076415a919d0be617ec24a8dd91bae1b847b382bb03424de42f184a5068b0d1438581c3033d12566298c551896312462688e1186d07660ec813f180d0df6070839f10ca203c10d805d064a14e44789205098e4c042c2858702420ad40d2856705360c7a15dc1711de1086e070839f00ba0c9410d81d910ca344415a421b874212541cf805d064a0384434883b0bf6203c402886510aa0e7426c837d04360aea24ac865092912de2f7894c892b0e8424a8f8b073e017419280e110d220ec407880510aa0e7454084b703b2377c25f8b7f172e378a25bc32506fa086c6ef84b7097f31546248c4d06e20f421becd61064a065c15a83e306f912deab98cac892b0e7c0708de0890f2f740068c2087e32fc40068c6886eb2e0c0068b3a868b05c47da42b592ee456210dc5bf261507662df92d880bb215402e40f3929e314a059c1c519c9018624a829509a603cc25b915a80bb03841cf88691bbe219402e403b8076018202ec05d01660e7c9b982b480bb02cc1cf80e110d220ec432839d00ba0764432839f00ba02cc4068445068907666038345027f17ec902813f033f086c74c413fa40a07a44a9852d09e216fc8ce8103175a015c552818d06423a0a02ec83b10d203841cf80b3101e2014432839d0742002c0ec85fb07e2017417580a98432040426c405d83b20fc41b0824116fe01740d2813f0dc2067c1ba84bf1f162a0498084f112061fbc08080a8827f2dfc2fd819f246204fc23382a12a2e29fc15dc21902030714656405d8bf606849bc925502021b84243805d1cf20aec66d405d9f162a042688431033e545c150870b00760172243cc171f162a040cf9517090e071466c812f19c9134605b826b098a188497c41018be604041ba813f0542067c233951714fe12fa1bac4d1182d04061ba80c11eae3bf408585e31f7e137c08044d19f162a040cf8487038a336466e8b9519c907662fd835b06b20f8c0cb81690b7e254c268810311e207a437081d9117e224c7ce821d201a27ac08e903889a30d645bf819707c60904218829509a1137664394071a5113462688f51020e3d7a268c11102163ef21dbcddb1b8a36cc6ea8dd90b4206341db413f9f3a044480640b3873e0384059813f09a2203c402839d07424c74005818f07de2dfc0c781a5088e4f9c9bc8293096d0fbe00585f3146e276c1f744d18166203c1d084d3001512562688494827f0e74059839f07c60e84005880f09a613744a9813e89bb203c1d0800b09a61814985813e83d339e402b8cda827f0e840058865101e0e8c1cf80e1107617ec1498713027e08640f48bfd05721366ac38ba483d307a40b59047209209e47e0413f8742002c1cf80e1027e2dfa269c293053e07a4268c11102163ee2054cbe11892313405480d3079f15ec1e740a9986e2f840c680a8897f316466d44959e9a041c7ad40a997c23124626870b015102ce1ce8495037e456c0c7880f100a0e84005931d0f7202dc05984b7831e069438981e3008e4a020cbc197283638aa24ac39d092912c60e28c1c892b0e84005880f073e03846f1923121f61b8424a813f1bad12567c48b7f02223fda1bec5f30b7e0df44a94425831a1e7c0db4197832e1092243cc37076a2f8223fc5170d1201bc445897288ab16b40b1443995e21c4a212d4051981107e0e38cd4800b145c03780048793074461443c783a230b211fc1c7047d0e9e1e38c7c86d731fc0e38d0885870b0c59d830f83a22f72161c1c703962c820b6c16d07922fb20b6c1c703962cc2073c2a106310386070886910762034407880510ca0e741d0800b26e61114a20838d01ce05b416192051bfa1b8465e944107ca48146fe89530a5a467427880571dba399475a8ed50bd20e9c20d8493096222e449881311222060419283fa858751040738cbd2882039c8e7416d87ca3b9468480570f75039e222895309e251042df85f3071a05b41879205233a14b4161815d1882060c0c48131064a0dac3b2842519fa)) (q (ReplayFast.packedGroup 6 0x17a46f78e171c0a106c38586e100c31104494403b80762e3402ec39f0076009400791b300ba0e741d0800b00c601844c6809d1bc6212c1b5409d908220f46ef4061801e009401d805d073a0e840058063236601845a78b35038e2e9a031d1b300c6015c65e8cad02ce0d5c65540638bf60dd202ec00f2412063c2c381bb01da003c90485bb004a16cc01d839d00ba2e3a030c84116fd01765bf8b83170e063c5be8b810552528a01dc39f001e46cc01d8de10076307400793cf0076378c01d8ddb001e009401d805d107a375c1d0860b1baa01bc6b080c10b620b946ec83f31bbd017601d8025001e01841d093cf0c16376c6ea8d6101820172030c0251bad0176037841b1eb24a34809403b8206003c01d80a9029d00ee1ce8025001e0e340e8803b108230b201dcc2d0bf6121c904858722b60e8c18083fb12120ee4a518c1a804b003c8d9800f27220e7c02e8b7f001e23f402e8b2100ba034c01d80df109600941f7403b81a6017406f805d00c200ec5c3855101a60274007916f004a071c5a18b47156617b42208469125e2cf2030c05d01a601841a0884101bd01861d0800b073a053c19b837c80bb03cc60e837f00c2003c8b780f30e66018c189805d0236212c0ba411b83961ccc8cd816721fe24bc1ad406380c2003c8b780f3013a0dc409780d300c6072c08d8be6825f212c4228c8082372fc41e88bee80c7072c5f1406186fe046c02e802502d9017604e80e30742002c00785f30c1a48240c7817f00c615fc05f8e2300ba018208dc0f302360dfc007812f268631fa097c00f10824d0c63e411b81e6003c1c6839d06fe046c0e5934317d9046e306853718fe0cec63e40f383a2034c08040419242248c499869b00810386737883d1cd9034e00780a9a412161c0c781bd053e06ea020c04109a902760078756812733140cb405d89724a2a01dc00f279d00960079342802b4aec260400f90ca00948ce801500ba21b4049800f00760234a8289530a5a150c278811b288216fc41d85fb03b2015c61c839d027e391201dc865233a3124625883b0bf6086462981a324b20e8c626844110aa4964626883b18aa1e5c1b2886918a1009642a8025092a219402e802512a60054102809310da20ec2fd880f100a21a41d08d61007629e404e84d91bae03046568c39001a1b847368e8b0836404204ed31d1a1d00ee43683a110d2009402e809d05ad0096007809310da00943db82ba804b0054007809310da20ec2fd82f504310056007809310da20ec012920511e214e42de801501e5009642a886510d2003c049886d00ba20ec2f9880f100a0e741d082eb1282009460e85bf12a6256427885311bbe00ec5d28e991cda391474187ef076a034c1e784248077377c278838d01c202a40d08de3080a05ec6b08903031a49b41da89c511f60dcc12b843105ae08e41508087117a00ec2f1870b093a2b2c1c840e19bc60edc5cd40a9830a0b5a020c5c90ac90096049886d10d2003c02e883b004a16fc4a9895909e214c49b981d8804b05fc5f0400f82d201740078025008210e48ce809310da0e846b0839d10aa2194407805d107617ec94680a903d2067c60386e1195a015c7458e6d083603842848e830a5a44ea054c15f00b90106434809310da377a012c09310da2154432800f02d220ec2fd82f50151003e0b4809310da0174097919d11e22efc29c83d3001e16142de8041132e4d4c407839d074249540a48d61014a00942068325056a08e40b0412f90d205a4049886d00ba05fc40788551f162a04a8995730436339c5a08cdd025e33620bfcf8b0039024e432805d10da024c434834502fe0d742fd83470942510490284b4894320ec42a8c8100ae2fc21a3c85500ba0d1408d817f012620ec64083a1068e002a1aec83b0942015c1ae9441023634221aec85518fd05fe43281c7012605fc42a8cbc82ff05a41a2886d00ba063c4078805073a0d7200ac0ed02fd003e0d280150bbe003c5e444a190ca2154772434590aa0d12239d44105850fbe0e38b4a868b024c43685fb068a05a423983ef10ca128425acdfd197a29cc70d44a18bf62caa1f7c47310d2024c1f74473a6e60d121f7cbd5039634221a2c345012608fc616434590ca0bd602e801d2992038c406880508e649ba049c05d01260bd408f895285eb21a41f78093233a0d1402e84a1073a203c43283a100160bd425a955f0a5a4a3425f81c718be319c63985090dc24b8a25fcced19ea267c28486e1227512d625a81c7188a317c6378b2518cd12d666a8ced19f22c9467a42f585ea31f2250c093068a21b44788539177e16142c385bd101e0e741d0800b2602131c20681a50ace0c948ac94390f0d00560d285df002a34921f7c09300ba046c43283ee8237254c08d92de87df0e84049818f068a21b402e880f100a0e74688815f22b20d6c1f74093868a21b402e85f3101e20144348865073a0e8400584b50b7e4dcc16b92cf049a08e41288093010e0b5c57b881d09a60f8c1508293030a22f401d81a1097e178c38584df13ee128226fcbc5039633e2269c43103ce02dc14a82970b9a45fc2f18f411e7e3d0c39a84be86e71fbc1b944bfab222f4a25ac34510ca2014406881d00ba17cc25a8881029e11ce02085f3003a16eca648f8b0c1211e4239877502924de401285592712181c31486311a22) (q (ReplayFast.packedGroup 6 0x1c40e4819d192501c61cb8071025603e207dc5a928e501c607d8d6100e2359c1cb833d0b720b640a1831507fa0e64209811b020607345108c95192e484c4e389cb12d61bb40a48c9b028a2a740aa834f010e0e7c8ef415599320cf468693131a2e0d4c6524149872e0cf42f3850f0c0616a47128ca482372d9c07d8d6100e2359c52582d9082656d41cf857c81f70e5c0ea81cf01f3046c649807126e2359a038c0711ac20e5c0ea80fb01f2046e0ce8bda81f303ec649839700e235840eb818f25be111c4ee89d901f103ee0388d61039e0e5a038c0711ac6052407d830507a2046a0a4c11b072e04ae0e48c02823703ec1fa8c9281f743ac09580fb02360b546df411b872e167c2f285510bd60cf43d0814905aa360490983b313964ecc08d819d194505261cb859f0bca0cf40a4860312ba0ee490982d51b01052603883970bca15442f5833d09e20b546c48d811b36484c22589c502aa052465141558fde1e840c540fb872e0f6c1cb85e50b3e0f7c3d0833d07664ecc09580fb0a0617ac2a892131396046c4768b3882370b840aa818d036e132c4a540fb872e17942cf87a1067a0ecc9d984f1242627143f780710aa217ac07d8b7516e22db4225811b1672062e0aa818d2b02062a07dc397039a074c07d8c9d26e6303207dc3970bca167c3d0833d07664ecc28781d3039a01c41648d630a3a45d45318a651946304c07d93d68593326c9b98c0a82570e5c164812b059201c46b983b1033a32521d8cd710fde0e5c2cf85e50aa217ac19e83d3287606341d886032a5625742bd88b512a24f540db849129aa35da1d8c09914a2293c1cb84f10a1a14040908d75251235da164cd5f0f4201c41cb859f0bca0cf490983b3138a272c9d9869b05c213c428c850d0a020e7c5b3819d0592038c52e8c9d035207241d88191032630340678d7d02410b261cb859f0bca156c1e08d85193607241d88c0b019e4bbc16443c1835a1a8c3bb4071a69601c415e83970bca0cf41e0896512ba0ee41ef921307b72dac47683da87bf0e5c095cb69039a23b464a4071a6960fd415e83c102561a1c59c83970bca0cf44b28963133a258449285130e66115c2cf85fb0d1a01c43a6841908361b6c4388c9a82570f041cb85e5067a25944ae82bd0772144c22b859f07be07340e4926d2a562c7c5bb8795078a17141a9812b2b310f7ea1b839687b7073464b43d39b1a0e5a1e0cd6b05aa0f041e8ca5f072d0f3e0a08bc8878323b464943b78f062bbc6db43a7801610f21c4c3ed1d510df60058c3c86eb5344983894907210dce113864086e337546ef8de31bb2172c6f0436b84523f0a1b3c27720390d961b28fb7050240821b2c27d04f63efa095c3c502550d7614b82950b990d5e7098d2b196d0d1e5118a2500510d163d4815d13c239cc55b408f81e2023a0d3c4130eee038a06bc1a701ae2ebc3528bcc868321fc9c343098e024e8c41581ab257a206c3fa920306110bd617a8e5c842348ac9de40d38b62034a0d3c1a704210cee0ca838884230844756850b1d790bae9ad885b03920baa19cc82d1bf9021e0438c1086271e9c2e08d3c8623160c2cb8188860352044fe42f59cb6397a176c5e70bca37d2175c1d316950b7627882dc85cb0fc464042d78b4a1592109d0bd1a46385c3468dee8027006c00940fd81fa084a164d17515850aee4d88b448427114c109407180e22b120dcc0e312ae06e42e641578b8a2dec3d292eb23ce055c3f042b59086378a154c34d0f520f9a145c9650a261a3485d415f82be210c4248e6484d3144c34482dc84af13dc1e040a989e602a211ec83d06ad086e08284ac826708f4099417f908a05fa0a3c843028d01862798060817f02fc15a409f813e10ca108c1030f7908362ac83ea840b00b492841e9907a2e420ecc593062106f600581ac83771fd41ed41a380164b220abc69d02ad065ea44842a830b18d48fc417f8752097a0bdc22914d504ae1a4812a82eb218c108416d851620220b0c0ff01c64bca0afce63107e39820a4c2c9033900ae41d802a827f214c40886f30dd6123a097c51312ca0d9c4b087950aee2494957411b8e462d72080c15914e103ce0e38cf08077073c01d40ed9fe209fc83640d386723e7a01dc1d517bd009613486d8801f54c42cb83de80170e7c00793cf01da0e84005803b001e009406991b3183a03cc6eb860b16fe37546ed8ddf272a1424370819b1bb21c1403040f389c60402069c0ed00760094271800f2366498c06940ed801e4f3c1d0800b0076003c01280ed01e6046c47e84e3236617ec0978bdd027e46749ca860d033613c438281490dc229cc6398c5f00c231ba0a4cc7d18ba31c41d380a918d904fe5988a73166504be6338be51652278c632411ba366498c59040f381da00ec01284e3001e46cc17640ed83a203b41bf81c7001e009401d84e30742002c079811b062632ec65c8b3b195e209c8cc884b0dc24e542849143227e54d48a4411b89c6071c65840f3807600942719263038e2cea076c00f0c15037e0e88c2a81a702745bf40a988361684220856080c3106c2f4806080c71d3c031409d82023072031d2e1041a10c201dc00f11fa00ea02ecc53025e31f201dc00f004a017401d898d272a4f3c30684f1073a0e841cf800b1c3646746fd80631d163aac76c8ec9164a3962031d19d1bf6) (ReplayFast.packedGroup 6 0x5c07587b707ca05fc1ac8b73027a050404c8a2302ba184465a85e50566320c345833502c232f4047879705ba04820bfc017056601c40758c830d160cd451187b707ca2fdc0b08cbd10ea08f487f8ffb20f632ac35d827101324c1c7b290c70282099c933416182c203ac641833507ca058c0a0808d23aa16e42e18cb5195e17940a6416180e203ac641833507ca05840b1c1d517b9058600b8c830d16288cada8cb50bca053465785c30132257c8ea8cb3027a023c2808121288614d44b18cb1133a55920a6c28b04d21c143ca93c907ba2162075c3e513c6015c4268e1081c7114c07594fc80c711bc43e955c809b005c2e180992b71008e00b8023151e038c2e28025073e0d4c57792ef1201009600b802301c617145478ddd26e6389465b87c91c2a0ebc012927305ce4bb48b58dcf1b7a0f8c68f8071071e05140bf883b1c2205348dc81830a82056c0d292ff0bbe45fca7a89a300c601320a6c0171dd9052600b85c5076d009600b8023151e038c71285c5027a43ac0a4815d1ede0d3449e87a91eca01ac6f489051afa05340ba81850dd61fdc38d8024829b37ac68f834d026238947048e11068a1a344079369262a37da0a4c31521d6008c6ee80e30f92373c70a82b9071e36f468f817f29f105161c7825e81c7008ca7c80231c2602f415e8ddc817b278c9b98cb6812f09ec8334023a4c646cc41d94410b7e0dfca5786090a5a46742788371240a4dcc59781bd0262025c05080bd00461c2c2e58dfb150e383205eccb90a7a385a050c3391c35025e8ce8caf0a7a37ba011cdf31c0a29cc659401f802e002c0db81ad028245fa00bd49f0046005c050801f08260b64a0f4023814223b453e4017802e053454840178142005c519936b15a5005e0508097002e007c3a580232b3502861448097003e038c0508145157e02f43a5814d15822aec5398a26828b025c0a283370b62028400b80e3082e07440e3814928ce4c743f6814d13e22c4443c82c107522b9c0b18b0a829b007c20985b3075652520a4c01f01c628ccaaf89d2828b02841f2801f08260b640718a170b66525405e874b07560672050c01f08260b640ea8a08812f053454b4017829a2a5c41d8017279e007a011d3c5003d005e0a686330c6e18ec3168625289e005c0a28b0b107e513458b4017803e038c20984170c6e155431d84150c4a005c16487f3012e18f42e381b905b2092200bc0e30e46299c15880170c4a0e7c44182ac803f007c0b085fb034e0524050814d01c6008c56d89e9001a07145648a0f004f147c4a94023803e05840a480a1039617ec0a680e313f200344f6851f038e254c4e8401f85aa005c0138023003e0d1a0b0c1a702920b540c581a702920c5c0a482d502c1069e16a949c8293527c0d3828905aa052405080e3002e0bfc561828f23660b8418e82ed05aa0524050814d147628ac5138a3d145e28b475387ef0752125a147c14d051e25fc43a42ff834e0b5405080e306020fcc17f82e08603069c14482d5029202840a6897f06020b8418e84fe85ab063c0d293731b75052616a81490142005c0138023003e519c18281a705c20d1c18ec14d00ae0db2182c7f301c617d42aa84170bc6519c16a8149002e007c0b0831714510bfe17f805708b50bfe0a6945514750b860a68b0f09b628ca16ac14d0d5e068a0cec14d141e28645098a1b14e627f20a4c14d05fd0286050883b01c64d140ce82c928ce02840ce82c901c6483c0b081488593053423a419d857e02860508a930c5a18ec31b86250c66513c071883b033a1d5c0a68afb10962b220cec0e3001618cc31282b10c1a147c381814ba8f606da050c83b029a038c31986370c7618b431284a70296513c00585250d664e548d9819d01420ac43819374833b18b431d86370c4a18cca2780e3107646cc9ca814d10961b8c4fc40a1802e007c050814d08262b6c5678ac7141e27a4344841b1405052e253819d1076038c5858b030a4a2ba420d86250c5a05343598b131076038c2098017003e4e548d989f5014228640378fa102960adc0e88ad8833b20ec0a686330c6e18ec31686250bf6513c0a28b13056220fc38193df162d053607186330c6e18ec316862505920b540ce814d289e2c2c423831d162d053620990a1060a0b841a7814d034e0b246fa8b0315ca169c19e434f829a038c2098417082a14a494b811907f10c1617082d511810b86386855b05c20c14382814d034e0b242f2834f15c22be414582b914850d3e2cf82c9067a2a4a170c14d034e038c00b841705c10cf61828705029a4f2c2868963133a544418ac2b300e106760ce8a7c860b0534533811d0b990b862e092970232563a0cec2c9029a069c319862505621c0c00b82cf04020e7c0ce42d592fe0532164c14d051f105447b80e2829b0a3c0a682c9141e27441bf81d7142d0b261bf828f029a0b2448989e885930a3c0e889d6855b1d8c0ce4249a8fa274c12489fc851f0e7c0a68413214236ec0d6414da93e05320c5c9d3031628aa0dbc00b035105360a6837f269106761ae80d082c305844e9818b83ae28ca0b0ca310f3505561fb802a829b005c013863b02c24b7a0a4c9e910ba2b4a0a2c6330c6e18ec31686250559034614788b700e303446b08071289a35ba095c5f72aa903460688396823715f4ada40f98fe621440a64071872e))))) (q (q (q (ReplayFast.packedGroup 6 0x262076cca9001632dc0b0838d0f420eb41ce8cab24264ecc4e685010a2624446598caf07f60c941ba40b7995a29a465480b7197a0eb41ce8385195502de2698a6906560b4c228839d101a20444d180b701d9134e1ce8cad14d232a465582f9067a32f41c2c14505a6320a19ecdf1065729a41cf8cb1067a32b40058cb70bce0e34012884f0a1a0e1465d85a90656180c4b4891107f60e7417c4385801632dc012850d195a213c37092e7029a1c1465a83850e910cf69268cad19760cac0058cb7109a4f243f98cb10bce058442994df067a075c4098b3b0efa483c9d5866a86771fe41ce833a87b70f6c158415182a213120bdc64508c205ea194c00b06523772268c30503510f263d187a706460bfc40c41498b8a05241a2caef05d90c7e53487a9069a057455b82e7068a11bc24a831e80e3383c038426d84da0f221e0c26d07810bde13682f6894b129403843af875e01c2184c30900e10ac61588070899709b426844c784da2a2a09ac26d026912fe4b88070897309b4374405f80be01c225ad3a300e112b6136858a82db05b403844a1a98a01c2196c26d0659125e1369550892b09b43bc448f84da2ff2243c26d23b9001e136800688eb09b4968446984da4fc2232c26d21d9116e136914e88a309b48e2444784da555a21cc26d17fd10ce8cf807088631bdc038442f84da5582215c26d27151096136955886a30d44038441984da542a20bc26d28491056136942e882709b49e9440d84da4df2202c26d22a50ffe13691c0816f09b405b43fd84da46da17fc2ff00e10fe6378807083f307e403843f784da220a142c28500e109961328070840309b410042cd859a01c2163c2c700e109ae136826a87eb1bfc03841fb83f601c2162c2c500e10abe157807084c7098c03843f38ae201c21f8c70100e10846108807087df002c90187912929039607289ba87db00ac86b43bd873e0ac43fc8195254a49cc8fe833b27160ef21a2c5c502ba0d341738f6f06890faea508070868b3d941a240f181e223cc1ae85231f5e023409043e7928a01c21efc00b2a450e5e1cb87e687b707cc13681ad29d22ffa0f9c26d03e50f4e433875a87a30ac409a43c9aaa229821e0c6bb22de542a1dbc39f059d076e8da81da87670894a0043b180564492095d42d03e9005e00b812a8237005c08d4389802e0e221d7c01723e1084600b821086eb005c1ba43ab802e11921d0c01722690e6600b88ba827f005c09f4101802e040202fc01700bd05d600b8174872f005c46e438b802e0e2a1c8c017244501b600b806c86e3005cadc40e5802e03921b6c0171a1d026e00b809a86bb005c54c4083802e020a0fbc01703ed0d4600b955a869f005ca904347802e1a9a094c01702510d0600b86d2867b005c9204339802e1c92197c01711e90c8e00b922a863b005c1c842e3802e0b8a18bc01713510c1600b917e8603005c8b342ff802e4592014c017005103b630d886b04e603b217bc1ad2ac218fa17ac28921ae3fc413d906c85db005c19742e1850241dc82c82251ee50b7613e82dd1f1a087c7bc42dd8456088485242d985b209f47ab822b1ff10b667a48fc3044a3f220afc15f05e90b5616a909504de437216ac27d04ee419a167c2b11515097e325825f04fa0a047e842c984fa0a047e442b3852e0342156c5c50fcd0a3e9ab93612a662f72146cfdb04f64152134c40307fe0ac41348070851741ac13d8fee84d309a4144c28904de1e32144d08b04ea3f62133c26721163f64140909884cf099c228912484cf09f4133426988060ffc15880711fe241b413d95ba84cf09ec80d425fa12609ec80a424988c2157a0b7c24902de097c27c85031d79097e17b8249936609242808505177109264d98bb70a323ada0b7cecb02de143c75c41b9a4120a341a0419d802e05849694199802e0fb40cc952082c302f40b08a7883072abc038416182c2060c0ce41b382ca54c20d3c15d064506869518070829b21442b780f9034205320cec1cf1445060e0b0937303aa281a0b0ca8f030621540b081a2831720ac0384183817a060c53c41858ec603420c1ca8f15360e9c05e8a2306fe2a544208057137d058631c862706fe520a05ec2bd13be23b451181cd151e0714a578a06804b009465c80bd074e3842012c0bd0306377c0b08c29039600945c5416182c2060e0c281831851061605e94af1c21060e0c18e19017a38441bc8e170f2e16c40e28b8b278a46741be8e0b1bda37e42a8800d083620ec9ca8e03059e084c0d94183817a38440c28cb903062e2ca209382830b060c5c580bd1c2221846ef94410791060e05e8e1103060d4465c4183830a385ca26818300ad061605e82df1c21060e41d80bd1c2246741be93cf272a066c6f68df91c16380c38280a882ff002c9d24161838e377a0a6c5f70fe6154c07c878f253e57044d383a1085d02f60a68ddf017a05346ef9373039e32e20a6c2bd104503ae8b5807081330264426884b1c2102660758099197238449b980bd83aa30a204cc0eb0132347c65b868b017a0ddc70a40bd817a309c3cb89a1135e0ee4a51924b1b9d026604c9373029a07545f9414d8f6e1e1c04c868b06ee16a40ea8c2d0f2e1f2c4d783b929462ab204cc0eb02c6005c0758c83066a288c3db83e502fe0d640ae8611196a179404c8caf04d21e5c0a68cbc8133) (ReplayFast.packedGroup 6 0xaa609c8ddc84af20ec0a4810300e632b49a481cd10de074e0068de0813b052403981c31bba0e9c8d9809c838705240818138828b26340a241498582051603980fd857e2dfa04cc0fd063901ce1f28073013204e62fd8139269102660398099026f2e241f28a852691026603981372a9e053c1d38b8f232e028441d91b3078d01ce00783bb05a6070c0e9810300e605140e782570131051612b81c303a606cc09b8cbd19062f740a79499196e0b340078161028a32a41548cbb069a0522154d34f0da1095e0d9813703aa071c65e814f196d074e007883b131a00ac1c782cc838706cc09b8cab1ba6053c0e78dce8367003c21e4137838604dc92681b3001e0e5421e8356838706cc09b800f005610c48f2838f1b9d04de09b83a708e506ee61381c7196d06ce1f282c1036604e69b985fb02724cf20d9c2c10bf653620d2c161072d05161d2814480970edc025419d84820b3a0ccc83d08a905ee019817a832f13cc444418d94d20f9a071c00b1031020604080e281ef03dc252408d811a02042684165860a178a0b1c4970995053e0b1884110d226348d99197029d058e0b1886923660e9c0b28bdc82eb0c8c40b416583a201ca0b1c1cb00e721a403981c710d226341d38b3a80e726341d391b32a9e17ec8cb8072829f0e9c0a7415783a2308a0a8c1e70c5218c43678196829b11742318f7f04de3db20a3c7d1028e417c13e90c4828f09bc13b9076827f45cc00989ba825f1b140578260825b1ea415640fb80aa2922063c115018d03c61a083e281db117401c864509560e1a069c6e1004902de6968e74813700ec668406d891e104c21f8150801f003c005806d196e0e7c6ee94d9038e02660118c2680db002c007839f1bba4dcc613806d03a22e22036c3770016003c1cf8ddd00da3854422809a80db29a4005800f073e37749b9839d1b9e0ddc9cb8d111c2a0e8c6de832929ad003e1ce839f016e01b40058dc51bc203b404c9373183a04e40788de31166003c04dc2c10049003e3cb9373183a16a40b081471bae003c6ec83030a021c2c4e389c9139625ac49c86ed01a6510c3018d151bb6172404d94a71ba903c603680ed01324dcc60e8377027103be3858dd881db01b405b8de101da212407740ed80da02dc6f081af0016015c9a440b780da03b41cf80b71bb607247128c1c816f0e7c03680b701da1f246f180f11bae03ec077c0ef004903ee2f2859f0aa20ed43f7818d0bd626b442181cd0a1a21cc4ae81c916fe4ecc6ec8951183a1e842488db3299e0b9c3ff8dd481e301b41cf87c91bc603b40b080fb004a07340e48b7f183a04b40788dd8825b210c28093d509ad03ee1cf80ed01df06bc00582c1269103b61cf80ed013202dc0369373183a16ac097802501de375c0a3813e81df01b40778dd5025e009404c87cf01f6210c09f40ef825e0094036809901da02dc0778dd7025a04fe92e8de2825b01b404c800f1bb24dcc60e81610fde210c07d85af034a05946d940ef804a4dcc60e85ab031e04fc6ec80ef2a6216342cb816512ce04b46f181479086067209fc5e7004a124c3b98de325ce0534382878b1bb504be16080ed813201b41cf8146816f571c036c16302c206bc2fc80ed00da06cc07d883b109e0f64012812f0fe64b9c5bd92eb139e204c38c813f27120c2a036d373016e05d407681610f4a01b40a680eda6e6055c42380ec82af4dcc076839d26e606bc05b83e502c2002c0ea8c2b183603ec534856f07524cf40cc816502ae30620d2c18f033206920d9d373016e05d60ea8c2a816f075c0b1817526e602dc0ea8377185905d61ce8174816f4dcc05b417583aa05d49b9816282eb05d4426838d18360ea491686d082eb1edc1f2833702c6063c9b980bf03ae070c5904163839e02620a3d373183a04e60ea817481f702641ce9373027203ec1cf8c1c81f70e7c0b1813926e603ec6ed82c10bca15446e2802506ee378c0ce8dd7001e37640a38773099e12dc6888db2833b1fbc9e5895d0772095c9098dd9036636ca0bac1d316fd058e09c81d3073e2dfa09cc1d5025e4dcc60c8c1b074a04e41bb8c2d062a055e15c814517e504b697388510f4a0584a9887290b0e04b417181bb033904e61f2800b267904be1f293730016493c0ea933c81f7167c2d58c2481db075461640b783aa2c8204cc0b7001632dc0b0839f195a02644278847109a20ec0128cbd197604e40ab8162813302dc0058cb702c232b41ce8cab01da2f7404c8cbd293203ec09782f91976171471282a902ea0cbc65a8caf0efa26e4658849b26910be6656800b05f20cd464182d326910be665694a3139a244470f412f816e0e34192834d14f632ea07dccad073a026465e80ed17ba32ac53480b7004a03ec192834d047a32ea07dc025195a0e746558099197a1fbca4c80b701da2f740ae800b196e4d247bb8f65196a32bc2cf85e50a2603ec65d85c5127a0c7c035880d025d026605b80ed17ba32b4005934929de32ec17c89c301310be690080b681db32b400581d5196d02de0058cb7016e2f741cf81d5195902de05b839f001632dc0b08cad109e211c4268025197a32ec5bd833c816f0e7c654800b196e05846569349016e0d741cd838119620cac65781950bce32f42d3850719560be42b140b7995a002c65b8cb50b3e179405b802501da32f43e48cbb0572)) (q (ReplayFast.packedGroup 6 0x24c16d40e38016038c18d85dd0fea174c27780e70cf10c7e0b082e1010e1c241f88e34837f002c2df8161037a0d141ef92192366202c18f870900e20c740df8325191e56c2192c161037a16fc90c800b068a0c7c3848071037e254c0a08371030e0c7400d8549064a0a5c3f24325863e06f400581412a7246cc40580d0863f05842df8087003d0c6e8b680628037006c22992250a91074e65681d31bad0c2e00780d085f31b2418b42eb903220541c8887485c70eaca9b802885c34bbc26842db8e8e20a2167d3d90d920b8a164c26b06290afe6f081e91bc50aae42a93d8851b270435e42898ff2111a139c76b0ec2097a134cf5704fa3d2212bc2570676024a118c22f04463de20a3c14704620a0413e8fcc84631a4c83e41e5a54a09b20dcc1b917f5069e1ac81a706c10786551822f04463dd20dbd059212a08a47b9414b801e3fd2065c00f27b101ce00781a88057003c015404181960dfc0208073004901060208845107a2e92039c073008301041bc80cb813a2e2442180248083078441d881d013a032c9c38025107a2ccc0a5851f178a1c2c41d80cb0c162ecc9c380250296147c5e28441241213c49e28b870b3a0e7c0db81bd11de04c43be8041056e0c6cad7414b873e00fc0a541e1907620748d982ab013a032a0afc03f0dde0ac40af83d11472078415b82d883c309a4158809705420be20afd44d02be202c01f843d0dde0ac4a8c826b05ba07bc15582308373079413a8324830309bc779417d85c2418c13d82ce82bf01949b6403f873e06041cf8065056206b401f840d26d900fe03282b1057e06a4477865b123600fc1bc93cf275100fe15e82b100ca0b7416482bf035223bc32d891b0d7e11a414581ad077a11bc7e387eb032610f4212815f1a4200fc3008fe90a9e152c22581b9012e1cec175817d037d06e615882bf00ca06a4477865b08d2057c1648d2105ba06b43f583bd08de3f1c48d86bf007e18047f48abd095a0a7c205824f04e500fe158806505ba0a2c1f280250e761cfc04b8fe90a9e2af4240829b051a19bc01f81b9171100fe0f08fc51fce3d2c207803f0ca208840fa88c3119246d430e838327fe0b6c1c941b984f604447b4415f8616019415882891a4206b415e82bf079a0f2c1df83c505420a7c21593dd03723f1c164836902bd0c2e03282b10512102c15f82b7095a06a4477865b04e611a404b82f985161cec01242e1816209d4167c0b11fca09bc7e6428b973e0a2c13a82ce85bb0a24170906d04f60fb2167c26f1fad0b26032803085773dc41378f8284e71f6490d415f82be0aac59141e585f23fd20dfd4d10639051e846900d04f644120a1c7430e7a0c7a05ec46308be403a05ac1ad29d2103440c40658ff621b405a82b7057a0afc204840700ca2c7405e82a7066a0094289851716bd043e3fe80251a8a14445af4065837e02d403282b7057a0afc2018409080e0ac4167886710ae009416a8143028e30bc35d82c9057609cc08781b503ca14345a442d5852a0342139c4f122e60aec08781b504e50b2685b908d043e43ea15dd02d2042087c8124273968e14045a4414782861ce4370814704e6079484382811fad079614b82a304ae0b540f286710d764ec408781b505761cc2139c27304fa087c85882972139051e0a382c9052e09f487b42c9828e0a5c83c41438e86050c14b82c9028d0b3e11880b50812101c4058161054e111427882bd057e035c0d68d21079d0a9e977832e84630af4147418988e2080205ac86d016a0af4476828e83030b7415840b58562102415b80b503020afc20380bd035a0504433880321d606a42ed85d5060a0cb4a6882130d76025a0c0c2a70312060205ac1bf0169089e87a8227215d06fe15b8407059d02d643380b482870c2c83b8223214902d64368231052a0a5c03282b7057a0afc2018409080e0ac4194833d0656079c0df81a9035a0eec58e80b50282050c1978162867b0afc01243359a7e2d5c0e68c88865f5344268432b84be03a41858aa72ac6070a194c86d0462101c14a8297057a0afc158825f1a422af2185c227045a416439a905a8593089c116905884af095c36b41e5a05219f413e81e480cb101c1ed8065052208c620380d083cb0d9c8144067a2363e5411890f480cb019403382b7057e219c109406580ce1a0c16482b7057e102415885c303ca17c48328065097a12b20f2c2c9012a1024a6881e5080e1342033c2c9056e019c1e9840905220adc20382b1012e0ffc153906480cf0b2414882b7057e102420382b115c6019c0c080970313197c023820080cf0a9c04b406580ce062441284e50b260192164c86d057a0a3c14d8403037d09de13b8feb0502437213bc27704ea405a074c2c917f1025e074809704ea0c2a192d05f1fc209ec861431fa032448413d9096861709bc7e942d585aa1a02181c00b11de06da164c2c91ff209ec83b42f99fc209bc7e442e185123fc216cc37f05b21aea16ec6cf0269070e0e183d485b346742dd898b0e11025e04b8fea85a7003c26342cd86ca1a52160c42f055b003c0d6425784ae09dc137908c84af418c13e90d8813b0afc04e41c385b20b741704149885e06b2039d197029201cc6f081c31bba553c6eb82ad195a003441d91b309610276039809d1bae553c03981c31bb9027604e8257055b05240818073074e) (q (ReplayFast.packedGroup 6 0x17414290d1015a444c021805901464fec47191d7006a089c88d847d221a00e425580c6806b003ca7b9051006a045406140d1801e4014007821d00260024076805d050a4344056829b001e004c10e800901da017414290d100b2010c0518479221a120488d8457044e4fec12394f711be448c2b590508027004c00782d4814f0a6c8574063801e134201bc00f00ca03b4892825105a2446c40f80248027003c81a9085200a034407280131f2a003c028810501560a4c148910500c642ba009c00f006e1da40689085001212041288291014e004cab180db01da42bc0b487b7082e0154337826305261cdc88282f321ce0bf410788d511f2088c87a821f067d088e00782510012109a01bc00f01a2421488d8223001e0344148803681db003c004806504b60ec201bc00f210a446c3239005006e03b2116c00f00ca002c1d8421788ae3002076c253215d039600781e7206a401405587050012444c08484cd042e3e54072911b2a5203b48868045049a43d41168237215e08e409fc13f16b509360228009049a04fc04e8bc281cb003c10b8f95206a40148898109099a00dc0558291215e015411b821f01b243d4452889b01ca443425580c481cb11f483980b301c9085e00790352226401408480ab001e444c10b822104cd085e0079035046e099a004c00f0012095c7ca416380a206d4a1f89268013003c08f91130012085c0688163206a4014055810304f242bc11b8297224109e6007821705220342004c00f0012446c10b80d1210a088e1118267852242ba102c45f095645c44964009801e401410b9085006e03440b190350156040c14b82932242441412b8f95023e444c0da84cd0012229444d80c5094e12ac1024257801e058c81a821701a20a4485780550526441414b9121210a4014055810300c708840319400842f003c10b9051008e0c5415c8546846f01545264217801e11ea102c2cb2219080e0078c010359058e14a800f200a04647ca810301a20c5415c829b07fe42bc886824902c6446a0f2d1e125c2038c37c40e5801e4a6c1d840d7a23605ec21f910c813f027c07280d6837f163c1069224837b003c13341ab801e20620d3c35306aa01720aac00f02a9065e007881a8317003c23841878e7a00920bec62b0c460c8c1f94175801e1f7490d80d08273002c00c8103058504de1f28139026d038e2c2931081bb4d7c0d6400b86f20adc0be82b100ca4f3c06e944d001617cc306860b0686061c9d4879302ea201c071801f269618ac06d832d004a147c3988040830f0194181417d8562037400584050359010602082f482eb01949e780dd02c21e4c315817482ef002c0f24175801605d206ec0dd0df600fa06ec00b00ca4dd206dc6230c561ada004c0db001203720b1c6590311057621f848882b7508410241499efe09e47a9412d869a04b2075c24d00b9026e04d8cc681cf324464240e38dea00fa070c1410f0502de3b3824f0e1102ce3b387dd082102c604e80248143064c2518a36810f0344038c40d055e395a037c65b10160e2c18b920680d302dc66d406391ae22a4a01405d813a1c22020c28b0e76025a00ec73303fe018c41d801d2366017200ec73303fe018c00e80691d3239e41be8041074e02ca034c01d0e6607fc03188451bfa0df4037401d8e6607fc0318069003901be0e88b3680d321141d38202803b1ccc0ff806310763a649e7860b1d16038400e8b7f272a1e14741401d90764f3c745841b2412161c253800b0c163d5430681690e66040c0e2806f0a9233940bf801d232604c427093690e763e92031c73310761edc41e884b03fe018c344860b1cdd018e03187330f6e07fc005883b00d212d41f8818b22de06ac211881a80d3018c39987b703fe002c425883d107637f40348b7f07d62bf40384069907a1edc6fe884b010e3a3439981ff107646cc62a860b00d203843be889e810f1ccc3db95bd03fd018e39987b703fe212c41e883b00c637f437091b3074e3154673950d00e31ccc3db81ff0016212c41e883b233a4e549e781ad01c23a147468131032d018e3db884b10761ccc0ff883d00c501a641e884b0e661edc0ff883b23663154005860b26820384098806f26d1018e8d983a706fa543a025d0d504e2402200fd3a90f26246c9bb4019803217ec011401b883a018a00cc0190b7e48641bf8953001617cc025816100d201c41f881a901d6007c2ed814102ee006c2cd8351055e0d62034c5bf24320064025944100161c240a49373069206a41dd8193083a125c031c09300b705f4058404b801638d400c805b02c20dfc1ac804b042e007a025c37f07be16fc90c805b12a61c2400c835902ba012c038800b01d605840a0813d0d220c7403494e700363004ad8404b8b7e486402d870900320dfc005829f05360a541dd808701d6018c0d387ad035203440259228810f016c00c837f06b1016e00c944100160d24120805b074e0abc14f829504ad016e00c8161048208dc126805b055e46e40a0859707be16fc90c8953001606a41dd801f01a2064c00d94e702c5016e00c8161046e0934a7e801e8033058400f800b0b7e48640b081bd068a06fc18f8141288200941bf91b31076254c27885f30bf600640ad808729a2006c1b8870906da1524acb818701c61b6c0d483bb1a42176c277805b0e0a1e541a880a10426) (ReplayFast.packedGroup 6 0xa1a09ac00f02690a1600786b484f3003c25f4275801e3012133c00f2451098e0078aa684b7003c5054259801e0d0a12bc00f2b61094e007951a84a3003c77a424d801e3fca123c00f0af908fe00793368473003c7ee4237801e415a11ac00f1e2108b60078efa844f003c77c4223801e3c5a10fc00f2005084e00790ac841f003c80441fd801e42ca0f9c00f102907c6007910283df003c85341e9801e3ffa0edc00f205d070600790ee8377003c7c741ad801e432a0d4c00f2215069e00790a8833b003c40b418d801e40c20c4c00f22390606007900682eb003c8584173801e41ba0b3c00f2089058e0078f0e82bf003c843415b801e41820acc00f1f95055e007907e827f003c83e4129801e3daa092c00f2095045e0078f20822b003c774410f801e3cca084c00f1dd504060078f0281fb003c7c940fb801e43ca077c00f211103b6007900081cf003c7a740e5801e3e42070c00f209d037e007902281b7003c84f40d7801e428a068c00f1ee903260078f04818f003c81940c3801e407a05bc00f1f7502be0079026814f003c84e40a3801e433a043c00f218501f60078f5c80cb003c7c3403f801e3e62005d0eb001e0ac403281f3001e01949ba82b1007e002c00787c5092d01be24e899a80cf137449d80e6805f003c04983e300b5009e0078d210981008e0078fe8802b003c017848304ea0602002c005002a04dc002801500160aa200ac00f006a00140c68015087a009c01181ba804f003c0e783bb001e10f465e80b12932016c150828b0c2a1c2c6594015801e02c40058035031a378c21e8cad077637141da805b05420a2c30a80ee800b0df400580670a3e00145bf895300de0b0a002c00b00ce26c4275851f093202c4013801500de0b0c6ea8005183901be28f8449064d019e0058067170a376400c815680cf3e2c01a800b01620dfc033807d003201bc5c781e9171901f615f80b080df0f1c05881e901bd019e6ea8b8100b300640e88c1e80ab02c402a884f056901560588ddd108a3852005c00b00871784039400b80860af40054043801e019440b400b801e4e9c0058035031a10f403282dd00e606540af81ef034e0a3a01ac00f006a04941e18d27072a10040af4035806a015402c800f00aa010c3f9816106ba023417082a71a420384412831117920474a8394fc80b30ae43e4835880ab06340b0804f008601540759349001e1fcc1f0815903820a8c42c87ab0f5e4c14180808707410156021804f0fe605849a483e1020205640e08585054620e2021c00f006a010c0c64031801e00c2021c7c90085013e0b0800303461bbc0374043817e0d6c0dc40399092377201bc05702ce32b201ac00f07ba1ec43f99507031a00d415c87c9006e2cb4ab3872b0e4e0e540ba80970072110c109403982c2003c1704037801e0d8419981b8806b1fcc0c6805d07ba465449789c30519004e0079522801301544c24003801e0aaa000c00f006a0aac0018001006a004c0a7800907ca00da009c0010006002407e4001801e000489082a1001e00d4155800f006a000c012910500720024009800b16fd004e00783e5003a004a01cc37f0069004e0099124806f00641d3823f164100d600783b100ca003c1d88001224200d400982a12209004e007800300024484151829d052e40d485790d1036a0154057801301aa229c45291ab02760c1c12c8617074a083a01ac00300122dfa009c00f0002448400482a3206a0a5c86880af053a42bc02a805d043a000c5b180d50cda229c88d91ab016e07c487a4003801e000c81a800105464482001c00f020e4012000c0030002004c00482330069000e00790af00020024001803580ce0172001c00f0002004c01b80351f2a000c889824522c2035a01bc00f006a3e540018116806b00040098705001200dc121805c8003003c0019113200a04540078035014e003c00980391f2a010c01a90050006444c0008009050a090c868954703b62264064809d12a6129c0874039801e00e4857800f00260a1402c90d080730a6c01ac00f200a000c889800100261c1400490350156133408480fb215e00d47ca805128ca031a01ac1e3008608d409f4003801e004c0048035050a000c7ca824301da0172001c22d001e004c01a8291215e014c142800100120174120824521ea446c0b8829505260ecc81a910511ae042c0b18895000601d201ac00f21a2003c01a8f950072003c02780351f2a1b14004806700ba401401680ad115e030a033c3b700250166007800103fa02b4802404f801e004c01a8f95000200241208245046643d402790af02e2014c10588d7112a0164590807500fa37340198457230a443202cc00f007304448024035801e004c1219005001203b402e804303c606b401a903500b204a40d44035801e02b400982e9020e238c8eb80388003003c0098009043a00d481a806701da017480282850156434417488e323ae000488981070073030c0648039094e4f6c886400185d2238c8eb80ab099a0424061800128c9019e007801300ce028c063c28521a1028e0078013006a40d40338f9502b64012033c00f043a002402e80d1031219640334035801e004c01a8f950146196414d90af044a031c87a40d1801e0672063c1730559028e00780351f2a446c11480a6806b0a6c00790050026034410e800901da)))) (q (q (ReplayFast.packedGroup 6 0xafc00240418046118c04b40358fae0952017c09d00ba04dc07280c90aa61974058843f000a0434215891b0d9a269ca34818f234a00d4017832902020a7c18c834b0692007409c828e806b032405880e5017e02743e4813701ca197421f803503620b7423484ad123603b43668abd10aa010423b91a2817f1fcc3e482a3053e465441a880b088a02fc711843f03710396064809d0cba0a54a2884bd0852015c0b1813701ca02c20b1c65d013a514425e8115852a0482064c65d0192461421d84350022012400286cf0585039628b811501c9045e0598030822b03b428b818c8223029c13882388193032425e8358821f044409b410d845a045c138823481db043408280ec821301940a580d70abe03ea080c285026d03261ac835b0192064c0ca84970009032604e8333100610fc25d851b0666129c22b800503ce0a5406491f30b12155c08a8163044e040424683010446086a064c4570b1e04241168327019208d424687dd043608ac08742238cee088a1adc42d0cba0fda1acd52d05590ccea23803081e7122c02b40d381a601a6079806906650d5e25686b686ab4e4c01843538ca61d7429a891a86a31b3c09a434d851206aa1a2c53300ad028e0518461035905ee0f4817b043d0d0e0868113016d0d06063846103b503ce0798c62867f0b3c0e482da85030a0403081c903fd0cf63f981aa81e703cc18d40698bf6075403442238442088a179c1cd05e50ce606881a708c2084a01ec489007a015a199cbe5039e0bd2161d27304d5074e0e28230827317ec09c81d2826f0b0c09b8332858706cc00c82c30665022e0458056866b16ec02b42f988d22fd400342778006068c32d88552a3e0be44b741498b761212075c27708ba118c0a48fa28017002c0754037801600da017c00b005d026e005809a8037002c00d401980160062168c00b05a101a60058068803b002c00e41d38016074a199c00b16fd024e005809280cf002c03340bf801602fa0cfc00b033d08660058218865f002c36e432d8016305212dc00b04b50cae00586848653002c24a432780164a4202ec00b00b90c960058dd6863f002c66d431b801639d218bc00b1cf90c4e0058e848623002c71e430d80163372184c00b1c4d0c1e0058e3e8607002c74342fd80162b3217bc00b190d0bd60058c4a85e7002c62742ef80163912176c00b1b890bae0058e1c85d3002c71d42db801630da167c00b1c810a960058ab48503002c60e427d801621d213cc00b19c909660058ce0847f002c660423d8016337a118c00b198d08460058ce683ff002c65641f380162f820ebc00b06bd06de0058de2835f002c74841a18552130a0c2c26305b6061413e8230830b0b6c13181b705020dac7a44059830a008a02bc0b100ae06cc65740578422073c10880571bd6510416f80591096071c62f405980ae37ac16f9441042201640d781c71bd609e459340598396084202bc057042201640eb81a080b3002c108805703ae016467741d783ae0e9c6f541d78422015c0ea8c6111a6075c5da4059838e01620d0c1f31bd5016600c8c6080af43ac6e3800b04b237ac02c837d003208449318025108a0dfc0ff879700ae528c4e3896b034215e44d082b90ec9068600581ff04b237ac00c805924c6009410881a12a4a08f20ffc2591bd60dfc0ff800b04b237ac1bf8019047d01665c0800b0422096402c8dea84b308440ea8259183e4dcc657427986fa15e211fc23f18bd09660e78210849b053c012423f838e08420ebc1d70423002c6ea414182820ab20ffc1b319d907ce0e78cee81eb4b7c961926f01ea0c7207cc1bb095e039a02ac7dd047d00e6005883b00aa00e40ff82790fe607cc07c800502ab103415640f9801620ec02a81ff00721fcc126819d0dde03e418b89bd054a460a07cc1e303ce0012078c56904ad015601c883b094220ec01c80551f024b9c06582a50582001201cc15500c203e40058de1107601543f981f30196196c030803925ce1e2423a816104220c4c05881a101e101860058ddc807300e403080f9909202c2030c00b02aa01846f04039801600940aa80611d22002c01c40618016055407c80611bad03e600581551ba90186005805501f205546ed800b00aa20ec06586db04b20554973870500c2376212cd2e70fe6032c0f9865b0f12058419c40558016015211fc23f0fb21a7c19181f281ef050409e80f7075654dc18e40f19076032c3f981f30cb605841fc83172306017c42485f70fb60b3c33d80f1061a09642cd40f18fe620ec06583f902c207cc32d8317230643ac005816101e237820bec621136d003e007817c807b003c01e4041801e01020c2c00f0309037600780dc85c3003c44342dd801e12ca145c00f0515078600781e085b7003c1774273801e09ca16ac00f125506e600781b88037003c00d42d1801e0baa025c00f00950b3e00782ce803f003c00f424b801e092a04bc00f012d0b3600782cc8597003c17a4147801e051a074c00f01d1050e00781428363003c0d841c3801e070a05ac00f01690236007808c857f003c17b42bd801e10e215bc00f061109b6007826c856b003c1e442b3801e0aca158c00f05d90abe007951884bf003c12f40f9801e03e208dc00f02350aae00783888553003c69042a7801e0eba108c00f04210a3600783d480b7003c02d4287801e) (q (ReplayFast.packedGroup 6 0x8ac1108287010e044414e8ae30cee45449c281d9026617043ee87a90062184c307401f8012006c016802b05ba000404e8037094e00f40dc817113d6224446285b70096196c4058031279e0dfc00f403d8002027401b84a7095a00ac004801b005a0b740828271002e06b432889ab00a204ac22b80a30ca6569201bc009003600b401582dd020a04dc1388017035a19444d582050046014403e8001013a00dc0438a57112201e422b80a30166194c12780310a720d5a01bc10502e2193c4f5402d8012006c00b802b13560a5414d82a3053e0a2c02d8037023a04dc02e821d007a09c408881ad28021944016403d843a02ec8c889ab02ae056c11b840f0d8a014c337940111a204ec43d826102460d8c1b78173007a25543b782f0807b19348bb80ee806f00ac000829505460a2c14d8009013a006c00b89ab007a008c08981370572031416a803702ae08dc22f803f051a1f740028418807f014c053403784e204440d684ab0b21002600480b70536006c0158159047208840298009016e005c0f4865113560a8c0c0866f041600b646888c503e90026032801b00a204dc00482b90056005c0f48001013a006c016845708c2087c329817d06ae00ce09a8004805b04dc00b81e9005605643288001013a006c4d580570a6a14fc018812b045e08ac10f814b0fba1062004d279026d000600d8017005626ac000830b005a002412f845f00660a541a180ac80670004185803302261c748e8893f08be12a4a5a8297006d002600b802b000200b4185801b1356002403a8103023a0b3402880ab04fe12bc149803f027d01d61858137020a00ce14a82cc801300cc00b802b000200b404e801b135601ec018807508ae0024081811d015b0b340288159061600041488297047200dc11080a783da5002004c1590616000402e821d04760a5c14a8239006e0b3402980090172500203ac02b061602fc00d802b02b200cc04e807b006202cc074822b002e26ac081811d059a01440b88075112223142db820f01431f54a48407b8066027403d853f05720dfc35d407b805602fc1854033802e00ac000802d0616006c131846100ae032400b802b04c6006c000802d08c20c2c04e8031052202ba016c1e904fe055a015c017015a00ac3b1875f007900ae0568017005a00ac060803c805b07ac05686db005a0a0c47489470036028411c805303ba005c0f48033081e197c02e821d048a090410f814b0496249c230866d0c8a129c46888d711b2246c48b889512b61afc0bc807b27de1a5c4aa85e90efe0b5a015c4f103d602b436d802d0506239c4cc801b014208e4029801703d200cc081811d016e030410f817b08c208a402b80790a7e223c01591b527f21d22016c0ad0036028401680a70183091420940a7802e00f4053810f023a0d02053c0cf00ba090402e821d026e030405d80c7034e037c10980d70c8a0a8c14a829f07ae05d405381ef122a247433486c511d625f4130869706c60dbc3e080db07fa07f2063c05d043a014c06880c701f60a8c0c4940111ae22549f7842f01c10346029805d043a04dc06089270c5e235c0e0889527de038a067c103023a076c063824901bd00b600d802d015a028400b80cf020a04dc22d803d01a6036402b853f275e14d4018827d095a10ac40580e502123d94068821303fa1f048c9936281cb197c0f18241091e08041cc86b903ad0346082802d0abe034206cc017003602b4050833901ca034606c80d101f503660288171044a01d444791b527f2081c0c482fb054207c2069c01b020a005c22d80ab00a200b405680a101a6015c19c80e501a203ec0b8822500ea223c8da88a327f2082c06c81890cce132436487c90e610396028846104524fcc46b889500ea05ac071c42f0249034e00d8105026e005c22d803d015a14fc018880b136a03461208412818b20ec01592dd078102be05781e9034e06a406281030abd02be0578103023a034429d891f112e034c06380df04521082069c0ab04b9034610f92b9047102be02e8297052a02bc0c080b7043e08e439a8051001102be14a8137015e041495c80de819314fc05f40c5826e041414a81da815f04dc0828295018d02b61568043081a06aa050c23305a501f605580ad015d006e00d81b105820b82032c0cf0509006e1a8801b01ce000413f80b5025100fe0da85cf0189006e073800104fe04a401f802b0036091432c8201002205da00dc03f0056005c00080f9007a03f43a0801b00ba0c8429f8543150601f200dc001007e1d04073827f02520a4406880170376192410e824100ca1f0c1b98975236a006a03ec8fd1d85006e14a93f300f9005e00b80a1003602fe09b82950509028621f830a80131b0410e800914aa2074264827d0a9a1edc3588c09043d006e04e801a806f060413f815e8037006c02482ac805f1f2441c93b101c5006e00b801b005e00dc97091ed29c619840d595830fe606cc18582630522078414982b900ce051a01bc535034100be8c2843b086e001431081348037005c00d82af040610fc13a401b802e0004214919d02c20aac08d80d2802f197404e80c90aa6039401780bf095a109448d83230d9a10fc08689a702360aac0ca80a1048e4c7c0b28355233a202c646801710a2006c19581f6802f20ec9b1827d006e005c71181b881db1a2404b40bf81ca) (ReplayFast.packedGroup 6 0x82203cc057036601de0e38cd680eb071402b404d90aa0fbc0264067806e428202bc06700ad01962d385fb005a26e420d877d08d61a0c096405785b6019402b802505b609340218c4680af01d416d807718760e9c5ef81cb00ae012e154804a80ef01dc1bf8c4480ef01e462382db0bf6296c03b40798bf60b6c16f83a7009e31145ef8a73187501de1d38bde80eb0b6c036c0630077019c01d4069836607241184067836632ac00c8063039e0bb201dc1b3007501960d9801a80c7018c0d98cd080c7017c0e582ce80bf000402c40538002014a02ec0570412182426184c1066a0fd4024803c80b700bc01b856c807f040c01f4059862a04da02bc539026d0156296813680a70b1409b405180020ada026c001054d003e000800e809701042614045800210ca021c0010305010600083f0807f115c2a6403d88ae10ea01cc47900ad00de2148056806b11b402b40338112015a018c09500ad00be2da8056804f113c02b4023889a015a010c0010569007e000805f0195005e02b919d026d004600083f10679002e29880568013000419182ff0355001e0cb94e90355000600380090016008c00b801f0366047c87580010022008404d801b067d00861c7828080230024005830b000a001c011801f055a016421280132a5a0ac40a0807303220aa4157811f002e00b41658803057200842a2804d0b8606fc008848a8043020414e82e2803f005c004800b000a001c01180590a960174185842500e606cc156819301320a3a00bc0070012002c02c8005002e43ac1bf813700320e9c18584ad0db64d1c012801f00ae5504076401f803217ec2dd860b299225e441d801f001a072c0e282f4803f007c0e882e517ce2f7c1d48466803f0844186831f04621fbc4f291892981005e0048007001601641bf919d05720b6402b8025004e025a005c2ad00860af2004c2a900860d4400b800b0012001c0ce81ab003e0944139825f041a00dc14b829105260a5403984c503ce064c0ca826b0042011423c82e30a990086010827d1072165422c92f70d1e00a2010c7d50069007e0aa81aa802f0ae4005c3510356067402e809d052a0a4c14881b3026a02d400f8147059a06d408f800107d20bdc0e181850fb24ec2004c3a70012017404e837f233a0abc87582d905260a5424b826d016a051c166906904c5002615c8295052604dc0058073055a0d44133840d059a041c085800880170874121800b002d007e003835104bd005e0f38277074e01cc87582ad06a2099c2378031028d00462128055083100261348000800f001c02b8009026e145c058400980220d4400b8009013a0044212800700ae13c401086530cba00bc08c808d012e007c15682a9151a0094052850909fa1a349d68d42805f0004017803308be423c13790da80670aec000402f829a000200fc4f1012e010400f808300e5007e22e8001003e09ec7b64021801200442348017013a0a2c00382b906ae061c04b40178572104c008c009000e015c008830b23c20084243801708ca198c05a819680430914121801781d60002008c01109e20abc14481ab0cc6119408a40118566004404e8007055e005c04e802e8023079c004809d000e13c413a801100420a5c15c809f24ea009435d803c802f00f40124009800e13c400491e3002e0d349808da4802f005c002402f851202840ce40098dde13c40048032800f001c2788009000a054409a4007800e04dc2788039005e116c0ae402f80e6001c09b8039233a06cc04e84f10bbe00fc01782ad0282012401280690912143427b84b9261a3802017c195032617848ce802d036602740de830b05660a4c14882c90572051c017806704b6061201fc191000e04dc01c809d09e2048414a830b084a023a01cc09d01220214157807321d60644182841503c610941854007820613c404e8007258205ba003c10300ba13c42258007007e00e42e18a1514ee0be201fc4f1007e012a01cc03f007202742128053053e03fc19d805b051e09dc197400789e200fc0818039013a014402982a3261a0a2c24f873d000e025a029c425095a10ac225917309d211d425c872f0bba197432d8a7702921704168405189e2012e0818039061500fe14a829722e500e622585f500ba00e4121824503ca161c1bd403d8286098a01cc05d0486091424440378ed6152c14a8297110900c61d18093132a019a016c09d007100ae2e18056804f1a24653401f817a11747a9401b813600ec87e4017802e0afc162401780e601b40b6401583c6062c0314009804e08540d04001803600ac004802d002a030c082813702420054015803702b6077c004801b005a030c08281370156014400b8157081e000404e801f012e09243228461046e015c14e82990a6a14fc145805b085600c43628669036a202c06a80ef114e22948e891ad027626943b8812f02ce05cc1b1955c803f002400d802d005600540618105026e0ae401b80ab00a2000404e8017135600f4145801f037205c401f888f13d601dc129845715c500fe02891b511460ecc06a8237036a0a6402d401f8002194c004801b005a00ac00a80c3020a04dc15c809d003e109420c805506ad00f632986c906a647a201bc3510001005600083510029007e29a8539022d00560048271005a000404e802b00360b7400a810d020a04dc00f821d045e))) (q (ReplayFast.packedGroup 5 0x34003818f25be2bac07f8028802b0064003830305fa0734008823d01ea0c5a008c0030bce124c017400f8bf60dfc01a400d907600dc016400980be06cc0e281fe8007008c0d9800f0072007c001837f0041000e01c800f003e0064008800d066e074400b8007002a002400181a3140a066c36d877d09e21c140184009804e00243f78032807300040e58058801f073c007403791fa0072004c3a90012009a00ec01d01610016002819e806b001410c4033833202c2004c005001100c62ba80b0805f1dcc058402ba1d202c2013c00519ed008e00283248043001467a401f800a33c200dc5110161005634480b0802300145f2400f800a32c2006c84b0161002e0d98259000a00b418d800d035d00261b1832c800f43ac00d40058096010412b82ad0002001c00281610ad2085c02480350072099414a829101ba53f418e40078082001a002c04100020014004800b001e007c066801103f600f4262401180820014007801f1a39003e002800f1cae0ab2007c005001600040fc800f00320372007c0050cc6002c004800103f200f4029804100020b1c2628499007d002e0208007008203c41564009868a00240338051005e00dc3ba800500b6395c033855302c22004193806f069e009c045824501e50026004802b055a495400a800480130ab4002800b068a01c4002804102c2003c0088045032e007c13e8d1d0fee011c000816103f60d1c0048021034a008c09385d2804b00c401240298626484c1844025806600a200fc5dd0355006e00d806300ae0754034401b86fe007c02b81b3083e06cc00f805702d2006c03a803b004a007c02b885f03a2051201dc057003e071c03a804303461df442a801f1096015c01d81b3199607449e7801702a6333a021c06d003d00ee03a803b009e018a01dc03b003f01d4177801f00860134118806900c6003402782e8809b01d4923801e8087010c183883b005a491411887b100ae013c4de82e90e0a4824306833501520c440e28054808720ec9e7802c803f0004034804305de01d4031801f066a4c8c031805705de01741d381d2803f009402b82eb06621e6400f805d08fe0714098817f0461007e0128689054a20ec0d1804f003e1df4174872f0e560c44026807f060d010e021807580ea018c03b806980d2015a03ac07705de01e4012801d00ea0e9c1184075800201d402ec5fb036608c415682a9001a0174174407980ae0e9c4348231038a051203bc05700f200b400e8025074e053c03b407980ae00ec031807903a206cc02b8001083e0ab4154805d0262005c0d9814f004a015c19b8797038e25cc665896b0b46149c6678ccd00aa) (q (ReplayFast.packedGroup 3 0x17c00193730032536a001c05f000606cc18780008007017c0e5800180021f240014001800206da001c003074e000c2fd8001000a3e9c150819a800b0074002400380be002c0d981cd03fd0006004800100be06cc0f982f3000220740068009001d0006009800300be006c40e800d000e0054157801f039a510c4ae8961077224949098161000200440d9823e8023000c49e82e700d604f403280248003000c003881d001a017c00d8015003e510c4ae83b902c200440e680010fde005c186827900561c1403985df01ee0ab200bc003000e2074006805f0036005400f944312ba0ee40088016803f00640304017903a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35807 : (runProg 6 (evenMask 217) (s35807,get4 s35807 0) p35807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h87 h88 h90 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3185 126),(R Z7003 u70 70),(R u1 Z3 1)⟩,⟨Z932,Z4062,Z932,Z932⟩,⟨(R u88 Z1656 88),Z4951,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u16 Z2455 16),(R (R Z5633 u26 26) u90 90),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z172,Z3323,Z7455,Z172⟩,⟨Z1115,(R (R Z4434 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1882,Z5055,Z1882,Z1882⟩,⟨Z2626,Z5770,Z2626,Z2626⟩⟩,⟨⟨Z348,Z3602,Z7770,Z348⟩,⟨Z1384,Z4676,Z1384,Z1384⟩,⟨Z2057,Z5303,Z2057,Z2057⟩,⟨(R u126 Z2780 126),Z6118,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z612 u80 80),Z3803,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1509,(R (R Z4829 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u107 Z2227 107),Z5460,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2960,Z6812,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3220,Z7078,(R u65 Z28 65)⟩,⟨Z992,Z4194,Z992,Z992⟩,⟨Z1753,(R (R Z4983 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z5660,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3380,Z7514,Z189⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4472,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 Z1931 109),Z5217,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,Z5797,Z2663,Z2663⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3652,Z7791,(R (R Z401 u70 70) u80 80)⟩,⟨Z1411,(R (R Z4738 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2078,(R (R Z5348 u26 26) u90 90),Z2078,Z2078⟩,⟨(R u87 Z2822 87),Z6416,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z703 78),Z3831,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z4863,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u43 Z2244 43),Z5496,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),Z6864,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3271,Z7164,(R u65 Z63 65)⟩,⟨(R u88 Z1026 88),Z4280,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u43 Z1789 43),Z5007,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z5712,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,Z3473,Z7587,Z263⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4540,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5248,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u49 Z2682 49),Z5831,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3707,Z7834,(R u78 Z496 78)⟩,⟨(R Z1439 u26 26),Z4774,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2094,Z5386,Z2094,Z2094⟩,⟨Z2851,Z6614,Z2851,Z2851⟩⟩,⟨⟨(R Z775 u80 80),Z3880,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,Z4884,Z1601,Z1601⟩,⟨(R u107 Z2276 107),(R (R Z5595 u26 26) u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,(R Z6907 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3300,Z7414,(R u65 Z125 65)⟩,⟨(R Z1068 u23 23),Z4352,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1853,Z5028,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z5747,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3522,Z7629,Z328⟩,⟨(R Z1278 u26 26),Z4592,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2032,Z5272,Z2032,Z2032⟩,⟨Z2750,Z5865,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z554 107),Z3760,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1465 u90 90),Z4795,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2176,(R (R Z5433 u26 26) u90 90),Z2176,Z2176⟩,⟨(R u88 Z2881 88),Z6742,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4000 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1618 87),Z4927,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),(R (R Z5614 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3099,(R Z6961 u70 70),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3193 126),(R Z7007 u70 70),(R u1 Z8 1)⟩,⟨(R Z958 u23 23),(R (R Z4072 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u88 Z1669 88),Z4957,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z5638 u26 26) u90 90),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z176,Z3328,Z7459,Z176⟩,⟨(R u88 Z1132 88),(R (R Z4444 u26 26) u90 90),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1886,Z5199,Z1886,Z1886⟩,⟨Z2645,Z5775,Z2645,Z2645⟩⟩,⟨⟨Z357,Z3614,Z7776,Z357⟩,⟨Z1389,Z4694,Z1389,Z1389⟩,⟨Z2061,Z5309,Z2061,Z2061⟩,⟨Z2792,Z6182,Z2792,Z2792⟩⟩,⟨⟨(R Z616 u80 80),Z3816,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1516,(R (R Z4833 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2232 107),Z5477,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2973 126),Z6840,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3236,Z7103,(R u65 Z34 65)⟩,⟨Z999,Z4214,Z999,Z999⟩,⟨Z1768,(R (R Z4987 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z5667,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3388,Z7532,Z193⟩,⟨(R u87 Z1193 87),Z4494,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1955,(R (R Z5235 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2670,Z5803,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z437 65),Z3671,Z7795,(R u65 Z437 65)⟩,⟨Z1419,Z4743,Z1419,Z1419⟩,⟨Z2082,Z5363,Z2082,Z2082⟩,⟨Z2830,Z6430,Z2830,Z2830⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z3847,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1576,Z4868,Z1576,Z1576⟩,⟨(R u43 Z2248 43),Z5502,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3035 107),Z6869,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3281,Z7253,(R u65 Z70 65)⟩,⟨Z1030,Z4300,Z1030,Z1030⟩,⟨(R u43 Z1802 43),Z5012,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),Z5717,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3493,Z7597,(R Z271 u14 14)⟩,⟨(R u88 Z1241 88),Z4560,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1996,Z5259,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z5840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3716,Z7845,(R Z509 u90 90)⟩,⟨Z1447,Z4779,Z1447,Z1447⟩,⟨Z2098,Z5396,Z2098,Z2098⟩,⟨(R Z2864 u24 24),(R Z6716 u70 70),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z784 16),Z3884,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1605,Z4890,Z1605,Z1605⟩,⟨(R u45 Z2299 45),(R (R Z5600 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3075,(R Z6936 u70 70),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z139,(R u126 Z3304 126),Z7419,Z139⟩,⟨(R u87 Z1084 87),Z4360,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1862,Z5035,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z5756,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3533,Z7704,(R u87 Z332 87)⟩,⟨Z1296,Z4608,Z1296,Z1296⟩,⟨Z2044,Z5279,Z2044,Z2044⟩,⟨(R Z2759 u62 62),Z5994,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z565,Z3764,Z565,Z565⟩,⟨Z1471,Z4801,Z1471,Z1471⟩,⟨Z2201,(R (R Z5438 u26 26) u90 90),Z2201,Z2201⟩,⟨(R u88 Z2885 88),Z6780,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1628 16),Z4931,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2334 45),(R (R Z5619 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3103,(R Z6965 u70 70),Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3202 126),(R Z7018 u70 70),(R u65 Z20 65)⟩,⟨(R u87 Z967 87),Z4088,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4961,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5643 u26 26) u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3352,Z7474,Z180⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z4452 u26 26) u90 90),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1890,Z5207,Z1890,Z1890⟩,⟨Z2649,Z5780,Z2649,Z2649⟩⟩,⟨⟨(R u16 Z364 16),Z3619,Z7782,(R u16 Z364 16)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨Z2065,Z5317,Z2065,Z2065⟩,⟨(R Z2810 u23 23),Z6316,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3821,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4848,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2236 107),Z5482,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z2989 126),Z6850,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3258,Z7139,(R u1 Z38 1)⟩,⟨Z1009,Z4232,Z1009,Z1009⟩,⟨Z1772,Z4996,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z5689,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3434,Z7536,(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4502,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1964,(R (R Z5239 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2674,Z5810,Z2674,Z2674⟩⟩,⟨⟨Z459,Z3679,Z7802,Z459⟩,⟨Z1423,Z4747,Z1423,Z1423⟩,⟨Z2086,Z5375,Z2086,Z2086⟩,⟨Z2834,Z6446,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z726 16),Z3859,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1584,Z4872,Z1584,Z1584⟩,⟨(R u43 Z2252 43),(R (R Z5587 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3044 107),Z6873,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3291 126),Z7261,(R u1 Z89 1)⟩,⟨(R u88 Z1034 88),Z4324,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z1827 107),Z5017,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z5729,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z307,Z3500,Z7601,Z307⟩,⟨(R u88 Z1245 88),Z4570,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2012,Z5263,Z2012,Z2012⟩,⟨(R u113 Z2718 113),Z5847,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3722,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1457,(R (R Z4786 u26 26) u90 90),Z1457,Z1457⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5408,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2870 88),(R Z6723 u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z794 16),Z3976,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u87 Z1609 87),Z4897,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2312 45),(R (R Z5604 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3082,(R Z6940 u70 70),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z160,Z3309,Z7436,Z160⟩,⟨Z1101,(R (R Z4424 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1869,Z5043,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z5761,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3559,Z7735,(R u87 Z336 87)⟩,⟨(R Z1305 u90 90),Z4626,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2049,Z5287,Z2049,Z2049⟩,⟨(R u126 Z2769 126),Z6014,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u16 Z582 16),Z3773,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1483,Z4806,Z1483,Z1483⟩,⟨(R Z2206 u110 110),Z5443,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u49 Z2902 49),Z6788,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z905 u26 26),Z4032,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u16 Z1635 16),Z4936,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3124 45),(R Z6970 u70 70),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 (R Z3209 u110 110) 126),(R Z7031 u70 70),(R u65 Z24 65)⟩,⟨(R u87 Z980 87),Z4108,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1731,(R (R Z4979 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u49 Z2496 49),(R (R Z5649 u26 26) u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z185,Z3372,Z7485,Z185⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4465 u26 26) u90 90),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 Z1918 109),Z5213,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2653,Z5787,Z2653,Z2653⟩⟩,⟨⟨(R u88 Z385 88),Z3635,Z7786,(R u88 Z385 88)⟩,⟨Z1407,Z4728,Z1407,Z1407⟩,⟨Z2069,(R (R Z5344 u26 26) u90 90),Z2069,Z2069⟩,⟨Z2815,Z6368,Z2815,Z2815⟩⟩,⟨⟨(R u109 Z659 109),Z3827,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1548 78),Z4854,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2240 107),Z5487,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z6855,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3263,Z7148,(R u1 Z42 1)⟩,⟨(R u88 Z1021 88),Z4242,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1780,Z5003,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z5708,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3464,Z7552,(R Z244 u70 70)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4520,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z1972,(R (R Z5243 u26 26) u90 90),Z1972,Z1972⟩,⟨Z2678,Z5819,Z2678,Z2678⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3684,Z7818,(R (R Z484 u14 14) u26 26)⟩,⟨Z1433,Z4769,Z1433,Z1433⟩,⟨Z2090,Z5381,Z2090,Z2090⟩,⟨Z2843,Z6588,Z2843,Z2843⟩⟩,⟨⟨Z764,Z3863,Z764,Z764⟩,⟨(R Z1593 u23 23),Z4878,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2272 107),(R (R Z5591 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3057,(R Z6891 u70 70),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3295,Z7407,(R u65 Z115 65)⟩,⟨(R Z1063 u23 23),Z4338,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1838,Z5022,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z5740,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3506,Z7608,(R Z323 u23 23)⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨Z2020,Z5268,Z2020,Z2020⟩,⟨Z2731,Z5857,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z545 107),Z3739,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1461 u90 90),Z4791,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5414,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2876 88),(R Z6730 u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z3990,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1614,Z4921,Z1614,Z1614⟩,⟨(R u109 Z2323 109),(R (R Z5610 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R Z6945 u70 70),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z164,Z3318,Z7450,Z164⟩,⟨Z1105,(R (R Z4430 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1876,Z5048,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z5765,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3585,Z7740,(R u87 Z343 87)⟩,⟨Z1362,Z4636,Z1362,Z1362⟩,⟨Z2053,Z5295,Z2053,Z2053⟩,⟨Z2776,(R Z6066 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z599,Z3795,Z599,Z599⟩,⟨Z1498,Z4812,Z1498,Z1498⟩,⟨(R u43 Z2223 43),Z5451,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z6802,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z921,Z4040,Z921,Z921⟩,⟨(R u16 Z1644 16),Z4944,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5628 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6997 u70 70),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3186 126),(R Z7004 u70 70),(R u1 Z4 1)⟩,⟨(R Z933 u90 90),Z4063,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u88 Z1660 88),(R (R Z4953 u26 26) u90 90),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2456,(R (R Z5634 u26 26) u90 90),Z2456,Z2456⟩⟩,⟨⟨Z173,Z3324,Z7456,Z173⟩,⟨(R Z1121 u24 24),(R (R Z4435 u26 26) u90 90),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1883,(R (R Z5195 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2628,Z5771,Z2628,Z2628⟩⟩,⟨⟨Z353,Z3603,Z7771,Z353⟩,⟨Z1385,Z4680,Z1385,Z1385⟩,⟨Z2058,Z5304,Z2058,Z2058⟩,⟨Z2783,Z6134,Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),Z3806,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1510,(R (R Z4830 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u107 Z2228 107),Z5461,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6813,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3232,Z7086,(R u65 Z30 65)⟩,⟨Z993,(R (R Z4202 u26 26) u90 90),Z993,Z993⟩,⟨Z1754,(R (R Z4984 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z5662,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3382,Z7522,Z190⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4474,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 Z1936 109),Z5218,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,Z5798,Z2664,Z2664⟩⟩,⟨⟨Z406,Z3653,Z7792,Z406⟩,⟨Z1412,Z4740,Z1412,Z1412⟩,⟨Z2079,(R (R Z5349 u26 26) u90 90),Z2079,Z2079⟩,⟨(R u87 Z2823 87),Z6418,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z3842,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1572,Z4864,Z1572,Z1572⟩,⟨(R u43 Z2245 43),Z5498,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3028 107),Z6865,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3272,Z7166,(R u65 Z64 65)⟩,⟨(R u88 Z1027 88),Z4284,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u43 Z1792 43),Z5008,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),Z5713,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3488,Z7588,(R Z268 u14 14)⟩,⟨(R u88 Z1238 88),Z4544,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5255,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u49 Z2688 49),Z5832,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3708,Z7836,(R u78 Z498 78)⟩,⟨Z1444,Z4775,Z1444,Z1444⟩,⟨Z2095,Z5390,Z2095,Z2095⟩,⟨Z2852,Z6618,Z2852,Z2852⟩⟩,⟨⟨Z776,Z3881,Z776,Z776⟩,⟨Z1602,Z4885,Z1602,Z1602⟩,⟨(R u107 Z2277 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3070,(R Z6932 u70 70),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 Z3301 126),Z7415,(R u65 Z127 65)⟩,⟨(R u87 Z1070 87),Z4354,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1856,Z5031,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z5749,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3524,Z7691,(R u87 Z329 87)⟩,⟨(R Z1279 u26 26),Z4596,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2038,Z5273,Z2038,Z2038⟩,⟨(R Z2755 u62 62),Z5867,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z3761,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z4796,Z1466,Z1466⟩,⟨Z2177,(R (R Z5434 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u88 Z2882 88),Z6743,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4004,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1621,Z4928,Z1621,Z1621⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z5616 u26 26) u90 90),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3100,(R Z6962 u70 70),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3195 126),(R Z7008 u70 70),(R u1 Z16 1)⟩,⟨(R Z959 u23 23),Z4076,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1674 u80 80),Z4958,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z5639 u26 26) u90 90),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z177,Z3335,Z7460,Z177⟩,⟨(R u88 Z1134 88),(R (R Z4446 u26 26) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1887,Z5203,Z1887,Z1887⟩,⟨Z2646,Z5776,Z2646,Z2646⟩⟩,⟨⟨(R u16 Z358 16),Z3615,Z7777,(R u16 Z358 16)⟩,⟨Z1390,Z4696,Z1390,Z1390⟩,⟨Z2062,Z5311,Z2062,Z2062⟩,⟨Z2795,Z6298,Z2795,Z2795⟩⟩,⟨⟨(R Z617 u80 80),Z3817,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1517,(R (R Z4834 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2233 107),Z5478,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2978 126),Z6842,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z35,Z3237,Z7128,Z35⟩,⟨Z1003,Z4216,Z1003,Z1003⟩,⟨Z1769,(R (R Z4988 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z5671,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3390,Z7533,(R u1 Z195 1)⟩,⟨(R u87 Z1194 87),Z4496,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1956,(R (R Z5236 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2671,Z5804,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z440 65),Z3672,Z7796,(R u65 Z440 65)⟩,⟨Z1420,Z4744,Z1420,Z1420⟩,⟨Z2083,Z5372,Z2083,Z2083⟩,⟨(R u87 Z2831 87),Z6434,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3848,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1578,Z4869,Z1578,Z1578⟩,⟨(R u43 Z2249 43),Z5503,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),Z6870,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3282,Z7258,(R u65 Z71 65)⟩,⟨Z1031,(R (R Z4318 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u107 Z1815 107),Z5013,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z5722,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3495,Z7598,(R Z272 u14 14)⟩,⟨(R u88 Z1242 88),Z4562,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2003,Z5260,Z2003,Z2003⟩,⟨(R u113 Z2712 113),Z5843,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,Z3718,Z7847,Z512⟩,⟨Z1448,Z4780,Z1448,Z1448⟩,⟨Z2099,Z5398,Z2099,Z2099⟩,⟨(R Z2865 u24 24),(R Z6718 u70 70),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z785 16),Z3885,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u87 Z1606 87),Z4893,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2306 45),(R (R Z5601 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3077,(R Z6937 u70 70),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z3305 126),Z7420,Z141⟩,⟨Z1093,Z4366,Z1093,Z1093⟩,⟨Z1863,Z5036,Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z5757,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z333,Z3553,Z7707,Z333⟩,⟨(R Z1301 u90 90),Z4612,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2046,Z5281,Z2046,Z2046⟩,⟨(R u126 Z2762 126),Z5996,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z576 16),Z3765,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1472,Z4802,Z1472,Z1472⟩,⟨(R Z2202 u110 110),(R (R Z5439 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u88 Z2886 88),Z6784,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z883,Z4016,Z883,Z883⟩,⟨Z1629,Z4932,Z1629,Z1629⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5620 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3104,(R Z6966 u70 70),Z3104,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R Z3205 u110 110) 126),(R Z7021 u70 70),(R u65 Z21 65)⟩,⟨(R u87 Z968 87),Z4092,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4962,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5644 u26 26) u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z181,Z3353,Z7475,Z181⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4456 u26 26) u90 90),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u45 Z1892 45),(R (R Z5209 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,Z5782,Z2650,Z2650⟩⟩,⟨⟨Z366,Z3620,Z7783,Z366⟩,⟨Z1397,Z4712,Z1397,Z1397⟩,⟨Z2066,Z5324,Z2066,Z2066⟩,⟨(R Z2811 u23 23),Z6336,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3823,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z4849,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2237 107),Z5483,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2996 u90 90),Z6851,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3260,Z7140,(R u1 Z39 1)⟩,⟨(R u88 Z1016 88),Z4236,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1775,Z4997,Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z5690,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3437,Z7537,(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4512,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1965,(R (R Z5240 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2675,Z5813,Z2675,Z2675⟩⟩,⟨⟨Z463,Z3680,Z7803,Z463⟩,⟨Z1430,Z4748,Z1430,Z1430⟩,⟨Z2087,Z5377,Z2087,Z2087⟩,⟨Z2840,Z6536,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z729 16),Z3860,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1585,Z4873,Z1585,Z1585⟩,⟨(R u107 Z2269 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),Z6877,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3292 126),Z7264,(R u1 Z91 1)⟩,⟨Z1035,Z4326,Z1035,Z1035⟩,⟨(R u107 Z1828 107),Z5018,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z5731,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3501,Z7602,Z309⟩,⟨(R u88 Z1246 88),Z4572,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2015,Z5264,Z2015,Z2015⟩,⟨(R u113 Z2719 113),Z5849,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3733,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1458,Z4788,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5409,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z6724 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z795 16),Z3984,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1611,Z4898,Z1611,Z1611⟩,⟨(R u109 Z2320 109),(R (R Z5607 u26 26) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,(R Z6941 u70 70),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z161,Z3310,Z7439,Z161⟩,⟨Z1102,(R (R Z4426 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1870,Z5044,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z5762,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3575,Z7736,(R u87 Z340 87)⟩,⟨Z1306,Z4628,Z1306,Z1306⟩,⟨Z2050,Z5288,Z2050,Z2050⟩,⟨(R u126 Z2771 126),(R Z6042 u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z589,Z3774,Z589,Z589⟩,⟨Z1490,Z4808,Z1490,Z1490⟩,⟨(R u43 Z2212 43),Z5445,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z6789,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z906,Z4034,Z906,Z906⟩,⟨(R u16 Z1637 16),(R (R Z4939 u26 26) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5625 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6983 u70 70),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R Z3210 u110 110) 126),(R Z7033 u70 70),(R u65 Z25 65)⟩,⟨Z986,Z4112,Z986,Z986⟩,⟨Z1742,(R (R Z4980 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2499 49),(R (R Z5651 u26 26) u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z186,Z3373,Z7490,Z186⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4466 u26 26) u90 90),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u109 Z1924 109),Z5214,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2654,Z5789,Z2654,Z2654⟩⟩,⟨⟨Z386,Z3637,Z7787,Z386⟩,⟨Z1408,Z4734,Z1408,Z1408⟩,⟨Z2072,(R (R Z5345 u26 26) u90 90),Z2072,Z2072⟩,⟨(R u87 Z2817 87),Z6406,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z660 109),Z3828,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1553 78),Z4859,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2241 107),Z5490,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3011 43),Z6857,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,Z7158,(R u1 Z43 1)⟩,⟨(R u88 Z1022 88),Z4244,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1781,Z5004,Z1781,Z1781⟩,⟨(R u113 Z2520 113),Z5709,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z250,Z3465,Z7557,Z250⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4524,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1975,(R (R Z5244 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2679,Z5820,Z2679,Z2679⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3686,Z7819,(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1434 u26 26),(R (R Z4771 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2091,Z5382,Z2091,Z2091⟩,⟨Z2845,Z6598,Z2845,Z2845⟩⟩,⟨⟨(R Z772 u80 80),Z3866,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1594 u23 23),Z4879,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2273 107),(R (R Z5592 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3061,(R Z6892 u70 70),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3296,Z7408,(R u65 Z116 65)⟩,⟨(R Z1064 u23 23),Z4340,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1847,Z5023,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z5743,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3517,Z7613,(R Z324 u23 23)⟩,⟨Z1267,Z4580,Z1267,Z1267⟩,⟨Z2021,Z5269,Z2021,Z2021⟩,⟨Z2734,Z5859,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z547 107),Z3756,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1462 u90 90),Z4792,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2155,Z5416,Z2155,Z2155⟩,⟨Z2877,Z6738,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3991,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1615 87),Z4922,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2324 109),(R (R Z5611 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,(R Z6946 u70 70),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z165,Z3319,Z7452,Z165⟩,⟨Z1112,(R (R Z4431 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1877,Z5050,Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z5767,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3591,Z7744,Z344⟩,⟨Z1365,Z4640,Z1365,Z1365⟩,⟨Z2054,Z5299,Z2054,Z2054⟩,⟨(R u126 Z2777 126),(R Z6068 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z605,Z3797,Z605,Z605⟩,⟨Z1499,(R (R Z4826 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u43 Z2224 43),Z5453,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,Z6808,Z2942,Z2942⟩⟩,⟨⟨Z922,Z4048,Z922,Z922⟩,⟨(R Z1647 u24 24),Z4946,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨Z2435,(R (R Z5629 u26 26) u90 90),Z2435,Z2435⟩,⟨(R u109 Z3143 109),(R Z7000 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3188 126),(R Z7005 u70 70),(R u1 Z5 1)⟩,⟨(R Z934 u90 90),Z4064,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u88 Z1662 88),Z4954,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨Z2478,(R (R Z5635 u26 26) u90 90),Z2478,Z2478⟩⟩,⟨⟨Z174,Z3325,Z7457,Z174⟩,⟨(R u88 Z1122 88),(R (R Z4436 u26 26) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1884,Z5197,Z1884,Z1884⟩,⟨Z2633,Z5773,Z2633,Z2633⟩⟩,⟨⟨Z354,Z3608,Z7772,Z354⟩,⟨Z1387,Z4684,Z1387,Z1387⟩,⟨Z2059,Z5306,Z2059,Z2059⟩,⟨Z2787,Z6136,Z2787,Z2787⟩⟩,⟨⟨(R Z614 u80 80),Z3810,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1513,(R (R Z4831 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u107 Z2229 107),Z5473,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2970 u26 26),Z6833,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3234,Z7091,(R u65 Z31 65)⟩,⟨Z997,(R (R Z4204 u26 26) u90 90),Z997,Z997⟩,⟨Z1755,(R (R Z4985 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z5663,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z3384,Z7527,Z191⟩,⟨(R u87 Z1189 87),Z4484,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1939,Z5219,Z1939,Z1939⟩,⟨Z2665,Z5799,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z414 1),Z3654,Z7793,(R u1 Z414 1)⟩,⟨Z1413,Z4741,Z1413,Z1413⟩,⟨Z2080,(R (R Z5351 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2827,Z6422,Z2827,Z2827⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z3843,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1573,Z4865,Z1573,Z1573⟩,⟨(R u43 Z2246 43),Z5499,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3031 107),Z6866,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3273,Z7193,(R u65 Z65 65)⟩,⟨(R u88 Z1028 88),Z4294,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u43 Z1793 43),Z5009,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2525 49),Z5714,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3489,Z7593,(R Z269 u14 14)⟩,⟨(R u88 Z1239 88),Z4552,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5257,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u49 Z2694 49),Z5834,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,Z3712,Z7839,Z500⟩,⟨Z1445,Z4776,Z1445,Z1445⟩,⟨Z2096,Z5392,Z2096,Z2096⟩,⟨Z2857,Z6632,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z782 16),Z3882,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u87 Z1603 87),Z4886,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2278 107),(R (R Z5598 u26 26) u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3073,(R Z6933 u70 70),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z3302 126),Z7417,(R u65 Z128 65)⟩,⟨(R u87 Z1071 87),Z4356,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1858,Z5032,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z5751,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,Z3525,Z7700,Z330⟩,⟨Z1292,Z4600,Z1292,Z1292⟩,⟨Z2041,Z5274,Z2041,Z2041⟩,⟨(R Z2756 u62 62),Z5870,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z3762,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,Z4798,Z1467,Z1467⟩,⟨Z2178,(R (R Z5435 u26 26) u90 90),Z2178,Z2178⟩,⟨Z2883,Z6758,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4008,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,Z4929,Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R (R Z5617 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3101,(R Z6963 u70 70),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3197 126),(R Z7012 u70 70),(R u1 Z18 1)⟩,⟨Z960,Z4080,Z960,Z960⟩,⟨Z1678,Z4959,Z1678,Z1678⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z5640 u26 26) u90 90),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z178,Z3337,Z7464,Z178⟩,⟨(R u88 Z1136 88),(R (R Z4448 u26 26) u90 90),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1888,Z5204,Z1888,Z1888⟩,⟨Z2647,Z5778,Z2647,Z2647⟩⟩,⟨⟨Z360,Z3616,Z7778,Z360⟩,⟨Z1392,Z4698,Z1392,Z1392⟩,⟨Z2063,(R (R Z5314 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2801,Z6313,Z2801,Z2801⟩⟩,⟨⟨(R u45 Z634 45),Z3818,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1519,(R (R Z4835 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z5480,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2983 126),Z6844,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3242,Z7133,(R u1 Z36 1)⟩,⟨Z1004,Z4220,Z1004,Z1004⟩,⟨Z1770,(R (R Z4990 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z5677,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3417,Z7534,(R u1 Z200 1)⟩,⟨(R u87 Z1200 87),Z4498,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1959,(R (R Z5237 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2672,Z5807,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z446 65),Z3675,Z7797,(R u65 Z446 65)⟩,⟨Z1421,Z4745,Z1421,Z1421⟩,⟨Z2084,Z5373,Z2084,Z2084⟩,⟨(R u87 Z2832 87),Z6438,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z3854,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1579,Z4870,Z1579,Z1579⟩,⟨(R u43 Z2250 43),Z5505,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),Z6871,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3283,Z7259,(R Z87 u70 70)⟩,⟨(R u88 Z1032 88),(R (R Z4320 u26 26) u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u107 Z1818 107),Z5014,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z5725,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3496,Z7599,(R Z273 u14 14)⟩,⟨(R u88 Z1243 88),Z4566,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2006,Z5261,Z2006,Z2006⟩,⟨(R u113 Z2713 113),Z5844,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3719,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1449,Z4781,Z1449,Z1449⟩,⟨Z2100,Z5404,Z2100,Z2100⟩,⟨(R Z2866 u24 24),(R Z6721 u70 70),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z786 16),Z3886,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u87 Z1607 87),Z4894,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2307 45),(R (R Z5602 u26 26) u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3078,(R Z6938 u70 70),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z158,(R u126 Z3306 126),Z7422,Z158⟩,⟨Z1095,Z4368,Z1095,Z1095⟩,⟨Z1864,Z5038,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z5758,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3555,Z7711,(R u87 Z334 87)⟩,⟨(R Z1302 u90 90),Z4620,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2047,Z5282,Z2047,Z2047⟩,⟨Z2764,Z6006,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z577 16),Z3767,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1473,Z4804,Z1473,Z1473⟩,⟨(R Z2203 u110 110),(R (R Z5440 u26 26) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2887,Z6786,Z2887,Z2887⟩⟩,⟨⟨Z899,Z4020,Z899,Z899⟩,⟨(R u16 Z1631 16),Z4933,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5621 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R Z6967 u70 70),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R Z3207 u110 110) 126),(R Z7023 u70 70),(R u65 Z22 65)⟩,⟨Z970,Z4100,Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4963,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5646 u26 26) u90 90),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z182,Z3357,Z7479,Z182⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4458 u26 26) u90 90),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u45 Z1898 45),Z5210,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2651,Z5783,Z2651,Z2651⟩⟩,⟨⟨(R u16 Z368 16),Z3632,Z7784,(R u16 Z368 16)⟩,⟨Z1400,Z4718,Z1400,Z1400⟩,⟨Z2067,(R (R Z5342 u26 26) u90 90),Z2067,Z2067⟩,⟨(R Z2812 u23 23),Z6350,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3825,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z4850,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2238 107),Z5484,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z6852,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3261,Z7141,(R u1 Z40 1)⟩,⟨Z1018,Z4238,Z1018,Z1018⟩,⟨Z1778,Z5001,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z5701,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,Z7538,(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4514,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1969,(R (R Z5241 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2676,Z5815,Z2676,Z2676⟩⟩,⟨⟨Z474,Z3682,Z7811,Z474⟩,⟨Z1431,Z4750,Z1431,Z1431⟩,⟨Z2088,Z5378,Z2088,Z2088⟩,⟨Z2841,Z6545,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z732 16),Z3861,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1588,Z4875,Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3047,Z6878,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z3293 126),Z7398,(R u1 Z100 1)⟩,⟨Z1039,Z4328,Z1039,Z1039⟩,⟨Z1833,Z5020,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z5735,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3503,Z7603,(R Z321 u23 23)⟩,⟨(R u88 Z1247 88),Z4574,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2017,Z5265,Z2017,Z2017⟩,⟨(R u113 Z2720 113),Z5851,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3735,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1459,Z4789,Z1459,Z1459⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5411,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2873 88),(R Z6725 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z796 16),Z3986,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u87 Z1612 87),Z4900,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2321 109),(R (R Z5608 u26 26) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R Z6942 u70 70),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z162,Z3315,Z7444,Z162⟩,⟨Z1103,(R (R Z4428 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1873,Z5046,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z5763,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3581,Z7737,Z341⟩,⟨Z1360,Z4630,Z1360,Z1360⟩,⟨Z2051,Z5289,Z2051,Z2051⟩,⟨(R u126 Z2774 126),(R Z6044 u70 70),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z593,Z3793,Z593,Z593⟩,⟨Z1493,Z4809,Z1493,Z1493⟩,⟨(R u43 Z2213 43),Z5446,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z6797,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z907 u26 26),Z4036,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1638,Z4941,Z1638,Z1638⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5626 u26 26) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6992 u70 70),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,Z7069,(R u65 Z26 65)⟩,⟨Z989,Z4120,Z989,Z989⟩,⟨Z1743,(R (R Z4981 u26 26) u90 90),Z1743,Z1743⟩,⟨(R u49 Z2505 49),Z5653,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3375,Z7492,Z187⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z4467 u26 26) u90 90),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u109 Z1925 109),Z5215,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2659,Z5791,Z2659,Z2659⟩⟩,⟨⟨(R u88 Z389 88),Z3639,Z7788,(R u88 Z389 88)⟩,⟨Z1409,Z4735,Z1409,Z1409⟩,⟨Z2076,(R (R Z5346 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2818,Z6410,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z663 109),Z3829,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z4860,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨Z2242,Z5491,Z2242,Z2242⟩,⟨(R u43 Z3015 43),Z6859,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3269,Z7160,(R u1 Z44 1)⟩,⟨Z1024,Z4252,Z1024,Z1024⟩,⟨Z1782,Z5005,Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z5710,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z251,Z3467,Z7579,Z251⟩,⟨(R u88 (R u87 Z1235 87) 88),Z4532,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z1981,(R (R Z5246 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2680,Z5828,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z486 78),Z3690,Z7822,(R u78 Z486 78)⟩,⟨(R Z1435 u26 26),Z4772,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2092,Z5384,Z2092,Z2092⟩,⟨Z2846,Z6600,Z2846,Z2846⟩⟩,⟨⟨(R Z773 u80 80),Z3868,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1599,Z4882,Z1599,Z1599⟩,⟨(R u107 Z2274 107),(R (R Z5593 u26 26) u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3063,(R Z6893 u70 70),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3297,Z7412,(R u65 Z117 65)⟩,⟨(R Z1065 u23 23),Z4342,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,Z5025,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z5744,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3519,Z7623,(R Z325 u23 23)⟩,⟨(R Z1275 u26 26),Z4586,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2023,Z5270,Z2023,Z2023⟩,⟨Z2737,Z5861,Z2737,Z2737⟩⟩,⟨⟨(R u107 Z548 107),Z3758,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1463 u90 90),Z4793,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2169,(R (R Z5431 u26 26) u90 90),Z2169,Z2169⟩,⟨Z2878,Z6739,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1616 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2325 109),(R (R Z5612 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,(R Z6950 u70 70),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z166,Z3320,Z7453,Z166⟩,⟨Z1113,(R (R Z4432 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1879,Z5051,Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z5768,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3598,Z7759,(R u87 Z345 87)⟩,⟨Z1371,Z4648,Z1371,Z1371⟩,⟨Z2055,Z5300,Z2055,Z2055⟩,⟨(R u126 Z2778 126),(R Z6086 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z607,Z3799,Z607,Z607⟩,⟨Z1500,(R (R Z4827 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u43 Z2225 43),Z5454,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,Z6809,Z2946,Z2946⟩⟩,⟨⟨(R Z930 u90 90),Z4056,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1652,Z4947,Z1652,Z1652⟩,⟨(R u16 Z2451 16),(R (R Z5631 u26 26) u90 90),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u109 Z3145 109),(R Z7001 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3189 126),(R Z7006 u70 70),(R u1 Z7 1)⟩,⟨(R Z957 u23 23),(R (R Z4070 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u88 Z1666 88),Z4955,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R Z2482 u110 110),(R (R Z5637 u26 26) u90 90),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z175,Z3326,Z7458,Z175⟩,⟨(R u88 Z1125 88),(R (R Z4442 u26 26) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1885,Z5198,Z1885,Z1885⟩,⟨Z2639,Z5774,Z2639,Z2639⟩⟩,⟨⟨(R u16 Z355 16),Z3613,Z7775,(R u16 Z355 16)⟩,⟨Z1388,Z4692,Z1388,Z1388⟩,⟨Z2060,Z5307,Z2060,Z2060⟩,⟨Z2789,Z6148,Z2789,Z2789⟩⟩,⟨⟨Z615,Z3813,Z615,Z615⟩,⟨Z1514,(R (R Z4832 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2230 107),Z5476,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6839,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3235,Z7098,(R u65 Z32 65)⟩,⟨Z998,Z4212,Z998,Z998⟩,⟨Z1756,(R (R Z4986 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z5665,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z3385,Z7531,Z192⟩,⟨(R u87 Z1190 87),Z4492,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1943,Z5221,Z1943,Z1943⟩,⟨Z2669,Z5802,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z434 65),Z3656,Z7794,(R u65 Z434 65)⟩,⟨Z1418,Z4742,Z1418,Z1418⟩,⟨Z2081,Z5357,Z2081,Z2081⟩,⟨(R u87 Z2828 87),Z6426,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z3845,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1575,Z4867,Z1575,Z1575⟩,⟨(R u43 Z2247 43),Z5500,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),Z6868,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3274,Z7217,(R u65 Z69 65)⟩,⟨Z1029,Z4296,Z1029,Z1029⟩,⟨(R u43 Z1801 43),Z5011,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),Z5716,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z270,Z3491,Z7596,Z270⟩,⟨(R u88 Z1240 88),Z4556,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5258,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2705,Z5836,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z503 78),Z3713,Z7841,(R u78 Z503 78)⟩,⟨Z1446,Z4777,Z1446,Z1446⟩,⟨Z2097,Z5393,Z2097,Z2097⟩,⟨Z2861,Z6634,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z783 16),Z3883,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1604,Z4888,Z1604,Z1604⟩,⟨Z2294,(R (R Z5599 u26 26) u90 90),Z2294,Z2294⟩,⟨Z3074,(R Z6935 u70 70),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 Z3303 126),Z7418,(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),Z4358,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1859,Z5033,Z1859,Z1859⟩,⟨Z2575,Z5753,Z2575,Z2575⟩⟩,⟨⟨Z331,Z3528,Z7701,Z331⟩,⟨Z1293,Z4604,Z1293,Z1293⟩,⟨Z2043,Z5276,Z2043,Z2043⟩,⟨Z2757,Z5978,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z558 107),Z3763,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,(R (R Z4800 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2196,(R (R Z5437 u26 26) u90 90),Z2196,Z2196⟩,⟨(R u88 Z2884 88),Z6760,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4010,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,Z4930,Z1626,Z1626⟩,⟨(R u45 Z2331 45),(R (R Z5618 u26 26) u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,(R Z6964 u70 70),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z3199 126),(R Z7017 u70 70),(R u65 Z19 65)⟩,⟨(R Z962 u23 23),Z4084,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4960,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u80 80),(R (R Z5642 u26 26) u90 90),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z179,Z3351,Z7469,Z179⟩,⟨(R Z1146 u70 70),(R (R Z4450 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1889,Z5205,Z1889,Z1889⟩,⟨Z2648,Z5779,Z2648,Z2648⟩⟩,⟨⟨(R u16 Z362 16),Z3617,Z7781,(R u16 Z362 16)⟩,⟨Z1393,Z4700,Z1393,Z1393⟩,⟨Z2064,Z5316,Z2064,Z2064⟩,⟨(R Z2809 u23 23),Z6314,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3820,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1521,(R (R Z4837 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2235 107),Z5481,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2984 126),Z6849,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3246,Z7138,(R u1 Z37 1)⟩,⟨Z1005,Z4224,Z1005,Z1005⟩,⟨Z1771,Z4993,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z5684,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,Z7535,(R u1 Z206 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4500,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1962,(R (R Z5238 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2673,Z5808,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z449 65),Z3677,Z7798,(R u65 Z449 65)⟩,⟨Z1422,Z4746,Z1422,Z1422⟩,⟨Z2085,Z5374,Z2085,Z2085⟩,⟨(R u87 Z2833 87),Z6442,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z724,Z3858,Z724,Z724⟩,⟨Z1582,Z4871,Z1582,Z1582⟩,⟨(R u43 Z2251 43),Z5507,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),Z6872,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z88,Z3284,Z7260,Z88⟩,⟨(R u88 Z1033 88),Z4322,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u107 Z1819 107),Z5016,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z5728,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3498,Z7600,Z300⟩,⟨(R u88 Z1244 88),Z4568,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2009,Z5262,Z2009,Z2009⟩,⟨(R u113 Z2714 113),Z5846,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3721,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1456,Z4783,Z1456,Z1456⟩,⟨Z2101,Z5405,Z2101,Z2101⟩,⟨Z2867,(R Z6722 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z787 16),Z3898,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1608,Z4895,Z1608,Z1608⟩,⟨(R u45 Z2309 45),(R (R Z5603 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,(R Z6939 u70 70),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z159,Z3307,Z7435,Z159⟩,⟨Z1100,(R (R Z4422 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1866,Z5039,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z5760,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z335,Z3557,Z7734,Z335⟩,⟨(R Z1304 u90 90),Z4624,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2048,Z5284,Z2048,Z2048⟩,⟨(R u126 Z2768 126),Z6008,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z579,Z3769,Z579,Z579⟩,⟨Z1477,Z4805,Z1477,Z1477⟩,⟨(R Z2204 u110 110),(R (R Z5442 u26 26) u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2893,Z6787,Z2893,Z2893⟩⟩,⟨⟨(R Z904 u26 26),Z4030,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1632,Z4934,Z1632,Z1632⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5622 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3121 45),(R Z6968 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 (R Z3208 u110 110) 126),(R Z7027 u70 70),(R u65 Z23 65)⟩,⟨(R u87 Z979 87),Z4104,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4965,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5647 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z184,Z3359,Z7483,Z184⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4460 u26 26) u90 90),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u45 Z1899 45),Z5211,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2652,Z5785,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z371 16),Z3633,Z7785,(R u16 Z371 16)⟩,⟨Z1401,Z4720,Z1401,Z1401⟩,⟨Z2068,(R (R Z5343 u26 26) u90 90),Z2068,Z2068⟩,⟨(R Z2813 u23 23),Z6366,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 Z657 109),Z3826,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z4853,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2239 107),Z5485,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3005 43),Z6853,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3262,Z7144,(R u1 Z41 1)⟩,⟨(R u88 Z1020 88),Z4240,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1779,Z5002,Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z5706,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3463,Z7542,(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4516,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1970,(R (R Z5242 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2677,Z5818,Z2677,Z2677⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3683,Z7814,(R (R Z480 u14 14) u26 26)⟩,⟨Z1432,Z4768,Z1432,Z1432⟩,⟨Z2089,Z5379,Z2089,Z2089⟩,⟨Z2842,Z6554,Z2842,Z2842⟩⟩,⟨⟨Z750,Z3862,Z750,Z750⟩,⟨Z1591,Z4876,Z1591,Z1591⟩,⟨(R u107 Z2271 107),(R (R Z5590 u26 26) u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3052,(R Z6886 u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z3294 126),Z7402,(R u1 Z104 1)⟩,⟨Z1042,Z4336,Z1042,Z1042⟩,⟨Z1837,Z5021,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z5739,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z322,Z3505,Z7604,Z322⟩,⟨(R u88 Z1253 88),Z4575,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2018,Z5267,Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z5854,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3737,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1460 u90 90),Z4790,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5412,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2875 88),(R Z6727 u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z797 16),Z3989,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1613 87),Z4902,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),(R (R Z5609 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3091,(R Z6943 u70 70),Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z163,Z3317,Z7449,Z163⟩,⟨Z1104,(R (R Z4429 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1875,Z5047,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z5764,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3582,Z7738,(R u87 Z342 87)⟩,⟨Z1361,Z4632,Z1361,Z1361⟩,⟨Z2052,Z5291,Z2052,Z2052⟩,⟨(R u126 Z2775 126),(R Z6050 u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z594,Z3794,Z594,Z594⟩,⟨Z1497,Z4810,Z1497,Z1497⟩,⟨(R u43 Z2222 43),Z5447,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),Z6800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z908 u26 26),Z4038,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1641 16),Z4943,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5627 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6993 u70 70),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3216,Z7073,(R u65 Z27 65)⟩,⟨Z991,Z4192,Z991,Z991⟩,⟨Z1745,(R (R Z4982 u26 26) u90 90),Z1745,Z1745⟩,⟨(R u113 Z2506 113),Z5658,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3378,Z7513,Z188⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z4468 u26 26) u90 90),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 Z1930 109),Z5216,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,Z5792,Z2662,Z2662⟩⟩,⟨⟨(R u88 Z398 88),Z3641,Z7790,(R u88 Z398 88)⟩,⟨Z1410,Z4736,Z1410,Z1410⟩,⟨Z2077,(R (R Z5347 u26 26) u90 90),Z2077,Z2077⟩,⟨Z2821,Z6414,Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),Z3830,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z4861,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u43 Z2243 43),Z5495,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3016 43),Z6863,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3270,Z7162,(R u1 Z45 1)⟩,⟨Z1025,(R (R Z4263 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1784,Z5006,Z1784,Z1784⟩,⟨Z2522,Z5711,Z2522,Z2522⟩⟩,⟨⟨Z260,Z3471,Z7583,Z260⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4536,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R Z1990 u110 110),Z5247,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2681,Z5829,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z492 78),Z3691,Z7826,(R u78 Z492 78)⟩,⟨(R Z1437 u26 26),Z4773,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2093,Z5385,Z2093,Z2093⟩,⟨Z2848,Z6610,Z2848,Z2848⟩⟩,⟨⟨(R Z774 u80 80),Z3875,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1600 87),Z4883,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2275 107),(R (R Z5594 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3065,(R Z6897 u70 70),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3298,Z7413,(R u65 Z118 65)⟩,⟨Z1067,Z4350,Z1067,Z1067⟩,⟨Z1850,Z5026,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z5746,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3521,Z7627,(R Z326 u23 23)⟩,⟨(R Z1276 u26 26),Z4588,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2026,Z5271,Z2026,Z2026⟩,⟨Z2746,Z5863,Z2746,Z2746⟩⟩,⟨⟨(R u107 Z551 107),Z3759,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1464,Z4794,Z1464,Z1464⟩,⟨Z2175,(R (R Z5432 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u88 Z2879 88),Z6740,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3998 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,Z4926,Z1617,Z1617⟩,⟨(R u109 Z2326 109),(R (R Z5613 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3098,(R Z6960 u70 70),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z167,Z3322,Z7454,Z167⟩,⟨Z1114,(R (R Z4433 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1880,Z5053,Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z5769,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3601,Z7762,(R u87 Z346 87)⟩,⟨Z1383,Z4656,Z1383,Z1383⟩,⟨Z2056,Z5302,Z2056,Z2056⟩,⟨Z2779,(R Z6088 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z611,Z3800,Z611,Z611⟩,⟨Z1503,(R (R Z4828 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z5457,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2949,Z6811,Z2949,Z2949⟩⟩,⟨⟨(R Z931 u90 90),Z4061,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u88 Z1653 88),Z4948,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u16 Z2454 16),(R (R Z5632 u26 26) u90 90),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u109 Z3147 109),(R Z7002 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35807 ok35807)
