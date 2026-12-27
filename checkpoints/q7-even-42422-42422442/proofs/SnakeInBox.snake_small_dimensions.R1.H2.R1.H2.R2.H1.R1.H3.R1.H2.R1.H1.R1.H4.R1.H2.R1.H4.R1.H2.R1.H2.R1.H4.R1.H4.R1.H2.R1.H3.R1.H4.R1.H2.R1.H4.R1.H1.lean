import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s33044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 1098975073886666794) (lf 57349)) (node (lf 35737416605713) (lf 8264979093723850162192) (lf 35737416605713) (lf 35737416605713)) (node (lf 110514274869385) (lf 1080980470076440616) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538449985582) (lf 1153037513016737812) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 44533509398537) (lf 95667712540696) (lf 855787287454646322) (lf 44533509398537)) (node (lf 34638307680295) (lf 7379472332187444281368) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092016033906830) (lf 864786790262145070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775456441) (lf 1152996279987781640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228112399) (lf 13825065012) (lf 4228112399) (lf 4228112399)) (node (lf 1126004373065261210) (lf 1080980469002698776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2023641) (lf 131954817695796) (lf 2023641) (lf 2023641)) (node (lf 17249018081) (lf 855765297221894164) (lf 17249018081) (lf 17249018081))) (node (node (lf 127555698294953) (lf 9150269686876188377104) (lf 127555698294953) (lf 127555698294953)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 7600959383852160712768) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162419) (lf 134148203626532) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 1044938474622779434) (lf 22541666230281)) (node (lf 132503030833321) (lf 9150485859658302554128) (lf 132503030833321) (lf 132503030833321)) (node (lf 8560262142083443769480) (lf 837764092583641132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192074449) (lf 116010288283690) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 102265185058846) (lf 8707709980683172020280) (lf 1220629)) (node (lf 35737953558581) (lf 9371729699350954491928) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912858316945) (lf 1080966176827719726) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056379) (lf 8560117987306438590472) (lf 2056379) (lf 2056379))) (node (node (lf 6509764625) (lf 105565599039546) (lf 6509764625) (lf 6509764625)) (node (lf 1548461) (lf 9371702681051725103134) (lf 1548461) (lf 1548461)) (node (lf 6510288969) (lf 1117009263874179124) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 936830091722637332) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964965) (lf 9371657637358869921808) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691421873) (lf 1080980469405351966) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258149) (lf 9371900858127027437632) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 1153024867290284068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109962438246537) (lf 3506553) (lf 846773490995839024) (lf 109962438246537)) (node (lf 63225878470707) (lf 1144046256412147728) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249124504285601153092) (lf 1080966176693501996) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9445818464107209818288) (lf 1004406082808283184) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282175639) (lf 136350717116456) (lf 8781587031169715273788) (lf 12282175639)) (node (lf 35737953443865) (lf 9371765728147973521432) (lf 35737953443865) (lf 35737953443865)) (node (lf 8855446076609906966728) (lf 1080977171944161326) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140753864851644) (lf 9445669789237164769288) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10773348927599370608644) (lf 136352327729216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 69823216705583) (lf 7084333437505344225310) (lf 69823216705583) (lf 69823216705583)) (node (lf 778333) (lf 1080969475899523126) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 103358119854116) (lf 3359007) (lf 3359007))) (node (node (lf 61026184060967) (lf 7600833256674315042832) (lf 61026184060967) (lf 61026184060967)) (node (lf 1613893) (lf 900812289283096616) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1080977173957427276) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211591) (lf 1044931877552914470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113811198713999) (lf 94567664025616) (lf 8707709976285125509168) (lf 113811198713999)) (node (lf 33538930286613) (lf 9371657641756916432920) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929465414) (lf 8265069181109560524844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114800375) (lf 6936615357632695353352) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822186296669536392) (lf 100067235512366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1116998273120780456) (lf 9150449835259330035736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 134704470204565) (lf 864793387331960884) (lf 134704470204565) (lf 134704470204565)) (node (lf 9408965512754617893054) (lf 6936768483318561112078) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174537) (lf 139653010145376) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309487) (lf 7527091324072197799966) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056347) (lf 8265006138411358617658) (lf 2056347) (lf 2056347)) (node (lf 3227943) (lf 828759092217905188) (lf 3227943) (lf 3227943))) (node (node (lf 131404458762415) (lf 900799095143563280) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893181639) (lf 7822284270745919422504) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 1117024664016584800) (lf 7449960491) (lf 7449960491)) (node (lf 3375445) (lf 1044938474622779430) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 104457765797930) (lf 155655)) (node (lf 11215908654132681310224) (lf 7379562399781945344016) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 128107132035269) (lf 1117024660258488360) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507191861423) (lf 116010288283684) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 11879456911) (lf 105563317338136) (lf 1098981670956531762) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 8264916047727113371672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535523155985) (lf 1008901980485484590) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641238713) (lf 936823494652805128) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999886538786652302) (lf 1966132) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026805) (lf 9150593950447406153752) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728663) (lf 954875276826345524) (lf 1728663) (lf 1728663)) (node (lf 17248821441) (lf 1153002877057531924) (lf 17248821441) (lf 17248821441))) (node (node (lf 32438747504683) (lf 6420178585559972954128) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592313) (lf 1080969474288910366) (lf 4362592313) (lf 4362592313)) (node (lf 140752589668560) (lf 7822338327135587500096) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 936849882931986468) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 1153024867290284074) (lf 79790579942186610048679940)) (node (lf 106114751733905) (lf 9150503874056812068880) (lf 106114751733905) (lf 106114751733905)) (node (lf 7181279307) (lf 954857684640104492) (lf 7181279307) (lf 7181279307)) (node (lf 141303419347177) (lf 116011093688362) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801155093) (lf 123155906297886) (lf 9445831945212029468728) (lf 46732801155093)) (node (lf 35737953558569) (lf 900803493190074392) (lf 35737953558569) (lf 35737953558569)) (node (lf 132506252353743) (lf 7822284274044454305838) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249034429) (lf 8560136001704948105224) (lf 17249034429) (lf 17249034429))) (node (node (lf 1297089471254298640) (lf 116560715481146) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 35738356244511) (lf 6862963501421172195358) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 1144037459110920244) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 7010591491709087449108) (lf 3227913) (lf 3227913))) (node (node (lf 59927477755949) (lf 7379454313390888255504) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197744817) (lf 9150593953745941037086) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 1117024661869101120) (lf 7852564517) (lf 7852564517)) (node (lf 3195197) (lf 1099008059235991588) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1417361) (lf 3416479) (lf 1098975073886683184) (lf 1417361)) (node (lf 11289920815357093109778) (lf 6420178589958019465240) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130305886871749) (lf 7822320301741961707564) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 1153037514895786032) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 100067101294636) (lf 9445777904215524180028) (lf 1677893641)) (node (lf 94298575369917379513745432) (lf 7600896311467144855576) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8855446076609906933904) (lf 9371900848231422787630) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 115457138711704186634616894) (lf 78068144439310) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10847144912193109426215) (lf 116561923440716) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 69823216672799) (lf 9150368773764572102686) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 1080973873946099766) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 140746078601252) (lf 3490079) (lf 3490079))) (node (node (lf 61026049810471) (lf 9371720687753653223440) (lf 61026049810471) (lf 61026049810471)) (node (lf 97926681115943859833552900) (lf 1116985074618105896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757233557544) (lf 9371954907919625748556) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424585) (lf 104457765797926) (lf 3424585) (lf 3424585)))) (node (node (node (lf 113261375783055) (lf 100065222246416) (lf 7674728336952530599984) (lf 113261375783055)) (node (lf 64325255864341) (lf 7379454317788934766616) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 8265096202707324796972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2039929) (lf 74769609555976) (lf 2039929) (lf 2039929))) (node (node (lf 3959676955) (lf 112161863598126) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 7822320290746845429784) (lf 1531963) (lf 1531963)) (node (lf 1098995421161226388) (lf 1144016568389681204) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70927023611969) (lf 7010609502809062080526) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 26940786647049) (lf 5829855753602429288464) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866543) (lf 9150404802561591132190) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241820749) (lf 1080973874214535226) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 936845484885409828) (lf 3195179) (lf 3195179))) (node (node (lf 130854635831471) (lf 131951059435536) (lf 130854635831471) (lf 130854635831471)) (node (lf 40136939708425) (lf 9371810772940340330536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639370194860933164) (lf 14160748586) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3539285) (lf 1153025966801928230) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 2483200005) (lf 3342691) (lf 130849266090026) (lf 2483200005)) (node (lf 132503030849709) (lf 8265006115321614434320) (lf 132503030849709) (lf 132503030849709)) (node (lf 128106595131529) (lf 6862972516317008347180) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957436039342) (lf 122608163455012) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 114910844559503) (lf 16107372568) (lf 1098982770468175922) (lf 114910844559503)) (node (lf 105015777091735) (lf 783709901536215064) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750395977) (lf 6863008546213539004462) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360920) (lf 7674638242969750470664) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140077751713934) (lf 105565330604086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423172670715281452) (lf 6420223629252828135454) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1630359) (lf 1144026463994478644) (lf 1630359) (lf 1630359)) (node (lf 141303419248833) (lf 846758097832984596) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10994736881380318609451) (lf 7084261372214724771856) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 4362575929) (lf 8265042151815214858270) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 9371864829330008408128) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 1153022668266995748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014209030) (lf 3482023) (lf 1153029265336860714) (lf 79791760605869320014209030)) (node (lf 7084346957107568115856) (lf 9150512881256066826256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 13826097355) (lf 1144008871808237612) (lf 13826097355) (lf 13826097355)) (node (lf 141303419347121) (lf 116012436029482) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14228324501) (lf 94569274638376) (lf 8781505966376422457404) (lf 14228324501)) (node (lf 66524279136297) (lf 131951596306456) (lf 66524279136297) (lf 66524279136297)) (node (lf 132505178579145) (lf 9371810776238875213870) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248985325) (lf 7674701293364533772296) (lf 17248985325) (lf 17248985325))) (node (node (lf 24741763391493) (lf 139650460008506) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823350956087) (lf 7822194193255813709854) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885013) (lf 7084387493895012302902) (lf 16711885013) (lf 16711885013)) (node (lf 3457297) (lf 7010609506107596963860) (lf 3457297) (lf 3457297))) (node (node (lf 15906250925) (lf 1080956279209656336) (lf 15906250925) (lf 15906250925)) (node (lf 869299194305118384) (lf 9372062969021915398174) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 1080977173688991816) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 3355787302) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171471) (lf 3441023) (lf 8560118009296671146032) (lf 1171471)) (node (lf 64325255864371) (lf 7084261376612771282968) (lf 64325255864371) (lf 64325255864371)) (node (lf 15906513101) (lf 9371846803936382615596) (lf 15906513101) (lf 15906513101)) (node (lf 13724918087124272316468) (lf 140751649374258) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101715094462613) (lf 112161729380396) (lf 9445831947411052724284) (lf 101715094462613)) (node (lf 101717107875993) (lf 9150422813661565763608) (lf 101717107875993) (lf 101717107875993)) (node (lf 1745107) (lf 1117024660661141550) (lf 1745107) (lf 1745107)) (node (lf 141304358887615) (lf 78068144455694) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1384489) (lf 123159127523406) (lf 1384489) (lf 1384489)) (node (lf 106115691405471) (lf 900806791724957726) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 1080980471015964726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178789) (lf 103358119886884) (lf 3178789) (lf 3178789))) (node (node (lf 34637770711055) (lf 7379481334988652527632) (lf 34637770711055) (lf 34637770711055)) (node (lf 13691846853) (lf 8264961092519480180776) (lf 13691846853) (lf 13691846853)) (node (lf 136904835670185) (lf 1080987069696442446) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440973) (lf 140746078699558) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1140973577) (lf 113259361976336) (lf 9003074054247129382960) (lf 1140973577)) (node (lf 64324987297813) (lf 8264898033328603856920) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967695) (lf 1080987067414741036) (lf 131405666967695) (lf 131405666967695)) (node (lf 113643749955258445950943320) (lf 1044909887320260616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550660251) (lf 16107552814) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 9371846792941266337816) (lf 34638576115755) (lf 34638576115755)) (node (lf 729111) (lf 954868679756480564) (lf 729111) (lf 729111)) (node (lf 17249067233) (lf 8707709957593427836942) (lf 17249067233) (lf 17249067233))) (node (node (lf 57727112224777) (lf 6862873421732043227152) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551833759) (lf 7527109338470707314718) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 1080977172749467706) (lf 778271) (lf 778271)) (node (lf 3359023) (lf 1098975073886666788) (lf 3359023) (lf 3359023))) (node (node (lf 26941189365801) (lf 8264961079325340647440) (lf 26941189365801) (lf 26941189365801)) (node (lf 57729259970569) (lf 1080973873006575656) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177933) (lf 950362884998135822) (lf 16175177933) (lf 16175177933)) (node (lf 3473751) (lf 828759092217905194) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 2617319431) (lf 3260777) (lf 1062950674377408554) (lf 2617319431)) (node (lf 106114751783057) (lf 7600959357463881646096) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560262142083443769540) (lf 7822203208151649861676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363565) (lf 116010288283686) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114910844559497) (lf 94568603549726) (lf 1153049056546455602) (lf 114910844559497)) (node (lf 135252279746710) (lf 7527055291976643887128) (lf 135252279746710) (lf 135252279746710)) (node (lf 12396644407632502259728) (lf 9371765740242601426990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445854496202495295672) (lf 936823494652870664) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4362330129) (lf 123157516910646) (lf 4362330129) (lf 4362330129)) (node (lf 1548475) (lf 7822176178857304195102) (lf 1548475) (lf 1548475)) (node (lf 6510288981) (lf 1117005965339246644) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 8707655917696434176020) (lf 3252619) (lf 3252619))) (node (node (lf 26941055131685) (lf 7822131135164449013776) (lf 26941055131685) (lf 26941055131685)) (node (lf 8657575993) (lf 1080976071358775326) (lf 8657575993) (lf 8657575993)) (node (lf 13060808272824844976194) (lf 9371873836529263165504) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3506487) (lf 1044938474622779428) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 1153051255569743914) (lf 110512261177481)) (node (lf 8855301943827497287824) (lf 1080987065535692816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 100344827939109294114947140) (lf 7379535393577343860780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789224625) (lf 134154579509290) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691175955) (lf 102265856147496) (lf 8781532987974186729532) (lf 3691175955)) (node (lf 66524816023605) (lf 7822239225953552613400) (lf 66524816023605) (lf 66524816023605)) (node (lf 132506252353737) (lf 8265060175009817395246) (lf 132506252353737) (lf 132506252353737)) (node (lf 140754267570412) (lf 8560226073697495678984) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10773132750418941878276) (lf 116561118134336) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 34638576148527) (lf 9371720695450234617886) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272217) (lf 7379562420672666271798) (lf 15101272217) (lf 15101272217)) (node (lf 3424537) (lf 2818883620) (lf 3424537) (lf 3424537))) (node (node (lf 26941189349391) (lf 6715389541134645952528) (lf 26941189349391) (lf 26941189349391)) (node (lf 1153027620231119024) (lf 8264925063722461151272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 9150593976835685220424) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 96760379080742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 43433863667727) (lf 15033172035) (lf 7010609521500759752752) (lf 43433863667727)) (node (lf 29140480991253) (lf 7822131139562495524888) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523139655) (lf 1080976072298299436) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 1153037515701092412) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 16107536428) (lf 119309428007049) (lf 119309428007049)) (node (lf 136902151184553) (lf 7600923333064909127704) (lf 136902151184553) (lf 136902151184553)) (node (lf 102762089264516544363790356) (lf 1008906378532012084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445881521099734106334) (lf 828740400520183822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241189) (lf 16107864148) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117047) (lf 1116979577059967006) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 1144046258962284598) (lf 2056403) (lf 2056403)) (node (lf 3309861) (lf 130849266024484) (lf 3309861) (lf 3309861))) (node (node (lf 91277957943850287122169870) (lf 9150368766067990708240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302198343) (lf 9371783751342576058408) (lf 5302198343) (lf 5302198343)) (node (lf 136355079848104) (lf 9150593983432754987092) (lf 136355079848104) (lf 136355079848104)) (node (lf 3440975) (lf 1153022668266995750) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5435957263) (lf 136349106503696) (lf 936849882931986482) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 6420241640352802766872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125297862) (lf 1144046258291195948) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955258445145505848) (lf 828737101985267720) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1548437) (lf 12482723892) (lf 1548437) (lf 1548437)) (node (lf 94905178124558541550600218) (lf 9371864807339775852568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 1144019866924613684) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304358904033) (lf 792714901499183124) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 128105521225897) (lf 7600743184681767469072) (lf 128105521225897) (lf 128105521225897)) (node (lf 9371810785588751548574) (lf 1080966175753977886) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 9150593969139103825978) (lf 1826975) (lf 1826975)) (node (lf 3506479) (lf 104457765797924) (lf 3506479) (lf 3506479))) (node (node (lf 26941189333009) (lf 7084387473004291375120) (lf 26941189333009) (lf 26941189333009)) (node (lf 99135754527527676485877768) (lf 9371864816135868874792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 950356288330924052) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 936845484885409834) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 1153018270220419114) (lf 90117)) (node (lf 35737416572945) (lf 1080966174814453776) (lf 35737416572945) (lf 35737416572945)) (node (lf 128107132035271) (lf 1080987067146305576) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538181550126) (lf 14160281636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 10200973336) (lf 1044938474622779442) (lf 5436219409)) (node (lf 30239992635415) (lf 7527046284777389129752) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 900815587817979950) (lf 1712209) (lf 1712209)) (node (lf 141303956283625) (lf 792708304429465608) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86441664369572064459407374) (lf 14227767348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 137451571470490) (lf 9150539907251877609496) (lf 137451571470490) (lf 137451571470490)) (node (lf 1777815) (lf 1117002666804314164) (lf 1777815) (lf 1777815)) (node (lf 17249018049) (lf 936830091722522644) (lf 17249018049) (lf 17249018049))) (node (node (lf 127555161366664) (lf 9371630615761105649680) (lf 127555161366664) (lf 127555161366664)) (node (lf 35738356260913) (lf 7600923336363444011038) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564909264) (lf 8265042170506912530496) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227955) (lf 140746078699556) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 1062952873400696874) (lf 40133852274697)) (node (lf 106114751766673) (lf 9371846788543219826704) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443753096) (lf 900814488306352172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192074417) (lf 122607358050346) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46730922074131) (lf 105563719991326) (lf 9002857885863061717048) (lf 46730922074131)) (node (lf 31339772813353) (lf 819738698689445912) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709085573321) (lf 9150422825756193669166) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114816699) (lf 9445561702846107680776) (lf 17114816699) (lf 17114816699))) (node (node (lf 6510092313) (lf 109963645616186) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 1144030862041055284) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 1098959680723894292) (lf 3482023) (lf 3482023))) (node (node (lf 59927477723179) (lf 6715371526736136437776) (lf 59927477723179) (lf 59927477723179)) (node (lf 141300197744829) (lf 9150539910550412492830) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693637) (lf 1080987068756918336) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 1062953972912341028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109962438312073) (lf 3539321) (lf 855780690384797744) (lf 109962438312073)) (node (lf 11289668611578937106450) (lf 9372062961325334003728) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 12249124504285802504260) (lf 9150422824656682041388) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9445818464106941382832) (lf 950363986791481392) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282224791) (lf 139649252048936) (lf 9445669817824467091516) (lf 12282224791)) (node (lf 66524816023593) (lf 7084387477402337886232) (lf 66524816023593) (lf 66524816023593)) (node (lf 8265082710607389065360) (lf 9371873826633658515502) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089087) (lf 9445777875628221857800) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 139650862661696) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 7379481342685233922078) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 9150449851752004452406) (lf 761939) (lf 761939)) (node (lf 3408159) (lf 114354578309156) (lf 3408159) (lf 3408159))) (node (node (lf 61026184060943) (lf 8264916043329066860560) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734412161093) (lf 918826688061014056) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 8265096220299510841420) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227975) (lf 1153018270220419110) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113811198828687) (lf 774698305241579536) (lf 8781496952580097933360) (lf 113811198828687)) (node (lf 64325524332597) (lf 6420223625954293252120) (lf 64325524332597) (lf 64325524332597)) (node (lf 100948774286038799349235726) (lf 1080977171809943596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712130743) (lf 7674485120582419595272) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684850667656) (lf 102266258800686) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1116998273120780440) (lf 9371810764144247308312) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1098997070630109380) (lf 927843783054671924) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105473) (lf 828740400520249358) (lf 2105473) (lf 2105473))) (node (node (lf 57728185999399) (lf 16644964472) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309471) (lf 7822239229252087496734) (lf 105015911309471) (lf 105015911309471)) (node (lf 1126021966727823514) (lf 1080969476167958586) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3260711) (lf 846773490995822628) (lf 3260711) (lf 3260711))) (node (node (lf 131403519221903) (lf 918813493921480720) (lf 131403519221903) (lf 131403519221903)) (node (lf 13826064583) (lf 8265006128515753967656) (lf 13826064583) (lf 13826064583)) (node (lf 7181262891) (lf 1144046261780856928) (lf 7181262891) (lf 7181262891)) (node (lf 3391829) (lf 1062952873400696870) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195235) (lf 114354578407466) (lf 9518817189505810874372)) (node (lf 11215908654132547092496) (lf 7527136352371890192400) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912455598217) (lf 1144046258022760488) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773255855) (lf 122607358050340) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14026940559) (lf 109961363914776) (lf 1153024867290284082) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 1080958478769815576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750412361) (lf 131953072701486) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641107641) (lf 1152996279987814408) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999903581552459926) (lf 16643981364) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026797) (lf 9371954879332323426328) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827015) (lf 1008918473160097844) (lf 1827015) (lf 1827015)) (node (lf 141303956250849) (lf 81367216209940) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 32438613270539) (lf 711647909451644944) (lf 32438613270539) (lf 32438613270539)) (node (lf 70922862583865) (lf 9150449838557864919070) (lf 70922862583865) (lf 70922862583865)) (node (lf 1153045214564909264) (lf 8265060184905422045248) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424565) (lf 1044936275599491108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 1044939574134423594) (lf 79791760533807327459983364)) (node (lf 132504104607913) (lf 9371864802941729341456) (lf 132504104607913) (lf 132504104607913)) (node (lf 5167996939) (lf 1008900880973856812) (lf 5167996939) (lf 5167996939)) (node (lf 132507057856721) (lf 122608163455018) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981059645083369476) (lf 16107421726) (lf 7674701321951836094524) (lf 10182981059645083369476)) (node (lf 35737953558553) (lf 918817891967991832) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085573265) (lf 8265006131814288850990) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332141) (lf 8707709954294892953608) (lf 16846332141) (lf 16846332141))) (node (node (lf 1297089473536049176) (lf 123157785346106) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 69823350956091) (lf 7379472335485979164702) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901657) (lf 136355548954676) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 7674674278363839266836) (lf 3293449) (lf 3293449))) (node (node (lf 59927477723173) (lf 7600815242275805528080) (lf 59927477723173) (lf 59927477723173)) (node (lf 106115557171377) (lf 9371954882630858309662) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 1144046259633373248) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1153051255569743908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1679505) (lf 3359103) (lf 1153018270220435504) (lf 1679505)) (node (lf 33538930286643) (lf 711652307498156056) (lf 33538930286643) (lf 33538930286643)) (node (lf 13758980293) (lf 8265042159511796252716) (lf 13758980293) (lf 13758980293)) (node (lf 66528306159701) (lf 1153044111965552688) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3825410069) (lf 102266124582956) (lf 8781713131959281877052) (lf 3825410069)) (node (lf 106115288719529) (lf 7822257240352062128152) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855446076609772716176) (lf 1080987067548958766) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 115457138711704186097745982) (lf 792711602964299790) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10847144907794660253702) (lf 123158993305676) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 69823216607263) (lf 9371729702649489375262) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007699) (lf 8265060179407863906358) (lf 1007699) (lf 1007699)) (node (lf 3178785) (lf 96760244813860) (lf 3178785) (lf 3178785))) (node (node (lf 34637770743823) (lf 783705503489703952) (lf 34637770743823) (lf 34637770743823)) (node (lf 117111747322053) (lf 1144006672784982056) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 1117024662674407500) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457353) (lf 114354578407462) (lf 3457353) (lf 3457353)))) (node (node (node (lf 927837191354318991) (lf 102264245534736) (lf 8707746005082144538672) (lf 927837191354318991)) (node (lf 33538661720085) (lf 7527028270378879615000) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967755) (lf 1080980470344876076) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926621139049) (lf 792708304429416456) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 3959644171) (lf 113261375242286) (lf 3959644171) (lf 3959644171)) (node (lf 34638710399027) (lf 8265042148516679974936) (lf 34638710399027) (lf 34638710399027)) (node (lf 778329) (lf 900825483422728244) (lf 778329) (lf 778329)) (node (lf 70926620958785) (lf 7231970431693979353102) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 57727649128485) (lf 6198790635077291409424) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866527) (lf 9371765731446508404766) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 8265060181606887161914) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 1044931877552914468) (lf 3244331) (lf 3244331))) (node (node (lf 130853696299150) (lf 1116971880478572560) (lf 130853696299150) (lf 130853696299150)) (node (lf 57729259986953) (lf 7527172394363048755240) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 116007603879944) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359063) (lf 1044949469739221030) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4630683653) (lf 3178857) (lf 134148203626538) (lf 4630683653)) (node (lf 106114751783081) (lf 1080969473349386256) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107668971721) (lf 7379481350381815316524) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144046262788145326) (lf 134154579509284) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 11879456905) (lf 136349643374616) (lf 1153025966801928242) (lf 11879456905)) (node (lf 135802505339063) (lf 6715398552731947221016) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535388905489) (lf 7084369475098456277038) (lf 44535388905489) (lf 44535388905489)) (node (lf 9445854497302812360888) (lf 8560081958509419560968) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080579601) (lf 109963377180726) (lf 2080579601) (lf 2080579601)) (node (lf 12953559227) (lf 756691602306826270) (lf 12953559227) (lf 12953559227)) (node (lf 2023575) (lf 954876376337989684) (lf 2023575) (lf 2023575)) (node (lf 9482770504547611443392) (lf 1062930883167993876) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10994736874783114616842) (lf 7379409277394614468624) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 4362575921) (lf 1080973872335487006) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 7822347334334842257472) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 855787287454646308) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014209028) (lf 3277173) (lf 1098992666072973354) (lf 79791760605869320014209028)) (node (lf 8855301943827497320616) (lf 9371873810140984098832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1679437) (lf 6863008545114027376684) (lf 1679437) (lf 1679437)) (node (lf 132507057660081) (lf 127557509644330) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 95668786282536) (lf 9445588753031174275132) (lf 1237015)) (node (lf 66524279136281) (lf 1116976278525083672) (lf 66524279136281) (lf 66524279136281)) (node (lf 132506252353741) (lf 8265042160611307880494) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248985277) (lf 7674728314962298044424) (lf 17248985277) (lf 17248985277))) (node (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356146207) (lf 8264916051025648255006) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368537) (lf 8264979114614571089974) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 9002857866071852417044) (lf 3277077) (lf 3277077))) (node (node (lf 129754989985965) (lf 9371702673355143708688) (lf 129754989985965) (lf 129754989985965)) (node (lf 9445602264933595545776) (lf 6715398561528040243240) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 8265096218100487585864) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 101158828195878) (lf 3506497) (lf 3506497)))) (node (node (node (lf 25840603766799) (lf 3473791) (lf 8707691961886615994416) (lf 25840603766799)) (node (lf 33538661834789) (lf 7379409281792660979736) (lf 33538661834789) (lf 33538661834789)) (node (lf 15906480325) (lf 7600977387255553949740) (lf 15906480325) (lf 15906480325)) (node (lf 13724904574675183108148) (lf 950373883201585212) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462601) (lf 113261241024556) (lf 9445777908613570691140) (lf 101715094462601)) (node (lf 136901614297257) (lf 9371783742546483036184) (lf 136901614297257) (lf 136901614297257)) (node (lf 1744981) (lf 1144046258425413678) (lf 1744981) (lf 1744981)) (node (lf 140204578889919) (lf 792711602964316174) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26940786663461) (lf 16107814990) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117051) (lf 918821190502875166) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056415) (lf 1080987068085829686) (lf 2056415) (lf 2056415)) (node (lf 3195173) (lf 114354578341924) (lf 3195173) (lf 3195173))) (node (node (lf 61027123585063) (lf 7527055287578597376016) (lf 61027123585063) (lf 61027123585063)) (node (lf 14228717765) (lf 9371765736944066543656) (lf 14228717765) (lf 14228717765)) (node (lf 136355549880520) (lf 1117024662808625230) (lf 136355549880520) (lf 136355549880520)) (node (lf 3457357) (lf 846777889042399270) (lf 3457357) (lf 3457357)))) (node (node (node (lf 26939175854089) (lf 116557896908816) (lf 9445831940813982957616) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 1080956279746527256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 113813078204559) (lf 9150593961442522431532) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950943288) (lf 1152996279987765256) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269909) (lf 136351119769646) (lf 1269909) (lf 1269909)) (node (lf 94902964506261946789871642) (lf 8265060162915189489688) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974919) (lf 1008911876090232884) (lf 974919) (lf 974919)) (node (lf 17249067201) (lf 8781496933888400261134) (lf 17249067201) (lf 17249067201))) (node (node (lf 57728186064937) (lf 7084234350616960499728) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200551768223) (lf 7600896314765679738910) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843423) (lf 8265096210403906191418) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 1153018270220419108) (lf 3408175) (lf 3408175))) (node (node (lf 35737416622125) (lf 1080963975791165456) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177901) (lf 1004406080526581774) (lf 16175177901) (lf 16175177901)) (node (lf 3490135) (lf 846773490995822634) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 2617368583) (lf 3309929) (lf 855787287454646314) (lf 2617368583)) (node (lf 132504104607919) (lf 7822320286348798918672) (lf 132504104607919) (lf 132504104607919)) (node (lf 7969930299079227113608) (lf 8264925065921484406828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192107217) (lf 116011093688358) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936845489248256136) (lf 95668115193886) (lf 1153055653616320562) (lf 936845489248256136)) (node (lf 1107989974287310998) (lf 8264925054926368129048) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 114912858317001) (lf 7084387489496965791790) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056315) (lf 1044909887320375304) (lf 2056315) (lf 2056315))) (node (node (lf 6509813777) (lf 16107618358) (lf 6509813777) (lf 6509813777)) (node (lf 12953559213) (lf 8264898036627138740254) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 1144027563506122804) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 828743699055132692) (lf 3293443) (lf 3293443))) (node (node (lf 33538393350187) (lf 8264852992934283558928) (lf 33538393350187) (lf 33538393350187)) (node (lf 8657575985) (lf 8265069173412979130398) (lf 8657575985) (lf 8657575985)) (node (lf 7315726437) (lf 8265096213702441074752) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 1062952873400696868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 1153052355081388074) (lf 110512261243017)) (node (lf 8855301943827363070096) (lf 9150593946049359642640) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12249052440094493458500) (lf 7527109346167288709164) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 141303419117745) (lf 140751649374250) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691241495) (lf 105564391079976) (lf 9445615774628938547260) (lf 3691241495)) (node (lf 31339638497305) (lf 8264961083723387158552) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709085524113) (lf 1080976072432517166) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754267570364) (lf 8707800026287440527368) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 10773348927599370633253) (lf 123158187999296) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 34638576148511) (lf 783713200071098398) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885001) (lf 7527136373262611120182) (lf 16711885001) (lf 16711885001)) (node (lf 3473689) (lf 96760244781092) (lf 3473689) (lf 3473689))) (node (node (lf 61026184060971) (lf 6862963493724590800912) (lf 61026184060971) (lf 61026184060971)) (node (lf 1153027620096901296) (lf 1080959579355201576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500754985) (lf 9371954905720602493000) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227973) (lf 828759092217905190) (lf 3227973) (lf 3227973)))) (node (node (node (lf 81605370723237347941498886) (lf 83572547584016) (lf 7231970450385677025328) (lf 81605370723237347941498886)) (node (lf 64324987412517) (lf 8264852997332330070040) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806791) (lf 9150503889449974857772) (lf 61028331806791) (lf 61028331806791)) (node (lf 8523817079) (lf 1153024867290570812) (lf 8523817079) (lf 8523817079))) (node (node (lf 828746454143238280) (lf 136350985551916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 7822284261949826400280) (lf 136902151184537) (lf 136902151184537)) (node (lf 102762974726248130400632852) (lf 131953609588788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445881521099733975230) (lf 846754799298101262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31339370061863) (lf 139652204838996) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691307167) (lf 1144001175226843166) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728667) (lf 9372062982216054931510) (lf 1728667) (lf 1728667)) (node (lf 3326245) (lf 134148203560996) (lf 3326245) (lf 3326245))) (node (node (lf 91277957943850287122137102) (lf 9371729694952907980816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6912811079) (lf 7379562412976084877352) (lf 6912811079) (lf 6912811079)) (node (lf 1117024664621220008) (lf 9371954912317672259668) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457359) (lf 855787287454646310) (lf 3457359) (lf 3457359)))) (node (node (node (lf 44533509398543) (lf 139647641436176) (lf 1062950674377408562) (lf 44533509398543)) (node (lf 1499191) (lf 774702702281457688) (lf 1499191) (lf 1499191)) (node (lf 8191291231262545068174) (lf 9372062976718496792620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955257345633878072) (lf 846751500763185160) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12617728148) (lf 12885426228) (lf 12617728148) (lf 12617728148)) (node (lf 104466222637210) (lf 8265069170114444247064) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777875) (lf 918844280247222324) (lf 1777875) (lf 1777875)) (node (lf 141304358904001) (lf 81367216193556) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 128104984289417) (lf 7822104113566684741648) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371810785588751483038) (lf 9150422816960100646942) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 9371954898024021098554) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 114354578407460) (lf 3178801) (lf 3178801))) (node (node (lf 35737416622097) (lf 7379535378184181071888) (lf 35737416622097) (lf 35737416622097)) (node (lf 99135754527527676485861384) (lf 8265069178910537269288) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438094895) (lf 116008409251860) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 1044931877552914474) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 101158828261418) (lf 548869)) (node (lf 91880723694654925561987088) (lf 9150422809263519252496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912455614601) (lf 9150593959243499175976) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735759) (lf 14160314404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389090457605750792) (lf 100065759117336) (lf 1062952873400696882) (lf 10035389090457605750792)) (node (lf 65424633258023) (lf 7600833261072361553944) (lf 65424633258023) (lf 65424633258023)) (node (lf 44535523156041) (lf 918829986595897390) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303956283577) (lf 74770146476040) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 105014032031887) (lf 15033172020) (lf 105014032031887) (lf 105014032031887)) (node (lf 137451705688218) (lf 9371900836136794882072) (lf 137451705688218) (lf 137451705688218)) (node (lf 1728711) (lf 1144024264971190324) (lf 1728711) (lf 1728711)) (node (lf 17248952545) (lf 1062930883167944724) (lf 17248952545) (lf 17248952545))) (node (node (lf 127555698237576) (lf 6198817656675055681552) (lf 127555698237576) (lf 127555698237576)) (node (lf 4362592317) (lf 7822284265248361283614) (lf 4362592317) (lf 4362592317)) (node (lf 123709958062288) (lf 1080973874617188416) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277107) (lf 846777889042399268) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 1071960072789655594) (lf 40134926016521)) (node (lf 132504104607917) (lf 8265060158517142978576) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663051) (lf 918828887084269612) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 14160379946) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801122323) (lf 109961766567966) (lf 9445579743632896262200) (lf 46732801122323)) (node (lf 31339772813337) (lf 837753097467363352) (lf 31339772813337) (lf 31339772813337)) (node (lf 132505178595529) (lf 9371783754641110941742) (lf 132505178595529) (lf 132505178595529)) (node (lf 17249034485) (lf 7231970428395444469768) (lf 17249034485) (lf 17249034485))) (node (node (lf 6510092305) (lf 112162668904506) (lf 6510092305) (lf 6510092305)) (node (lf 35738356244535) (lf 774706000816341022) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288921) (lf 131956428505140) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 1153002877057646612) (lf 3514795) (lf 3514795))) (node (node (lf 33538393350181) (lf 6862945479326081286160) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115691389105) (lf 9371900839435329765406) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693605) (lf 9150593972437638709312) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 1044949469739221028) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900812294652559497) (lf 3187075) (lf 1044931877552930864) (lf 900812294652559497)) (node (lf 11289920815357227335731) (lf 6198817661073102192664) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 114912724082885) (lf 7527172396562072010796) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818463007429755056) (lf 1044951123838697520) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 100066162573463) (lf 95669054717996) (lf 8707908141265799938108) (lf 100066162573463)) (node (lf 66524816023577) (lf 7379535382582227583000) (lf 66524816023577) (lf 66524816023577)) (node (lf 8855378520966094717072) (lf 8265096203806836424750) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 70927023726655) (lf 666610813532012558) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 30239321546759) (lf 123158724870216) (lf 30239321546759) (lf 30239321546759)) (node (lf 34638307647519) (lf 8264925058224903012382) (lf 34638307647519) (lf 34638307647519)) (node (lf 761931) (lf 9371810780636921724982) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 127550328455204) (lf 3440927) (lf 3440927))) (node (node (lf 34637770743847) (lf 1080958478232944656) (lf 34637770743847) (lf 34637770743847)) (node (lf 97926681079912863791333380) (lf 1008898681950601256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 1080987069562224716) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375433) (lf 101158828261414) (lf 3375433) (lf 3375433)))) (node (node (node (lf 95668115996815) (lf 95667175669776) (lf 9002857881465015205936) (lf 95668115996815)) (node (lf 31339638464533) (lf 756688303771942936) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 9150512896649229615148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783927) (lf 7674512142180183867400) (lf 17114783927) (lf 17114783927))) (node (node (lf 972878684850651272) (lf 105564793733166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1116994424628641944) (lf 7527172385566955733016) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 972894631594852500) (lf 1008908577555300404) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 70927023808609) (lf 855761998687125518) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 57727112241161) (lf 17047617662) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 8264961087021922041886) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 9371810782835944980538) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 855780690384781348) (lf 3326247) (lf 3326247))) (node (node (lf 131404458745999) (lf 927820693310439440) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646665) (lf 1080969474959999016) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 9372063005305799114848) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 1071960072789655590) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 2483101701) (lf 3228003) (lf 127550328553514) (lf 2483101701)) (node (lf 97318524526761) (lf 7600923328666862616592) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107668906181) (lf 783720896652492844) (lf 128107668906181) (lf 128107668906181)) (node (lf 139654084813006) (lf 14160379940) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 97316511015049) (lf 113259898847256) (lf 1044939574134423602) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 9150359763266782461976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535523123217) (lf 1116988373152989230) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303956185273) (lf 792708304563732488) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581552459918) (lf 17046683700) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064504365) (lf 1117024659184746520) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826967) (lf 131955086164020) (lf 1826967) (lf 1826967)) (node (lf 141303956250817) (lf 792714901499232276) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 58827831877675) (lf 6715326490739862650896) (lf 58827831877675) (lf 58827831877675)) (node (lf 4362592305) (lf 9371810767442782191646) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 1080976073640476736) (lf 843877) (lf 843877)) (node (lf 3506485) (lf 1062950674377408548) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 1062953972912341034) (lf 79791760605864921497911300)) (node (lf 132503030800529) (lf 8265069165716397735952) (lf 132503030800529) (lf 132503030800529)) (node (lf 5302214667) (lf 131952938483756) (lf 5302214667) (lf 5302214667)) (node (lf 132507057856689) (lf 116011227922474) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182981059645284720644) (lf 136350046027806) (lf 8560145037491505184828) (lf 10182981059645284720644)) (node (lf 66524816023607) (lf 954846689523826712) (lf 66524816023607) (lf 66524816023607)) (node (lf 132505178595473) (lf 1080969475362652206) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332093) (lf 8781496930589865377800) (lf 16846332093) (lf 16846332093))) (node (node (lf 1297089473536049168) (lf 16107651130) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 35738356211759) (lf 7527046288075924013086) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 139654083887156) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217))) (node (node (lf 12685025453) (lf 7822176171160722800656) (lf 12685025453) (lf 12685025453)) (node (lf 141300197728433) (lf 1117024659587399710) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449944167) (lf 1080976074177347656) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 1153055653616320548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1679533) (lf 3383707) (lf 6936804530807277813808) (lf 1679533)) (node (lf 31339638579237) (lf 6715326495137909162008) (lf 31339638579237) (lf 31339638579237)) (node (lf 15906480331) (lf 1080973873275011116) (lf 15906480331) (lf 15906480331)) (node (lf 66528306045013) (lf 116012436029490) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3825410057) (lf 105564659515436) (lf 9445795918614033694780) (lf 3825410057)) (node (lf 106115288719513) (lf 8264979098121896673304) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 115457138711701987074490430) (lf 846754799298052110) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10847144912192706764806) (lf 16107798604) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691405495) (lf 837756396002246686) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 1080976072969388086) (lf 1007691) (lf 1007691)) (node (lf 3244321) (lf 3355787300) (lf 3244321) (lf 3244321))) (node (node (lf 61027123585067) (lf 6715398548333900709904) (lf 61027123585067) (lf 61027123585067)) (node (lf 116561924391109) (lf 6863008542915004121128) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803241) (lf 1144046260438679628) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 127550328553510) (lf 3375437) (lf 3375437)))) (node (node (node (lf 113261375897743) (lf 105562780467216) (lf 9445615768031868780592) (lf 113261375897743)) (node (lf 64325524299813) (lf 7600815246673852039192) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300559) (lf 9150539918246993887276) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926621122665) (lf 846751500763168776) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1302683) (lf 116559910174766) (lf 1302683) (lf 1302683)) (node (lf 34638710399019) (lf 1080973871932833816) (lf 34638710399019) (lf 34638710399019)) (node (lf 729159) (lf 918839882200645684) (lf 729159) (lf 729159)) (node (lf 17249067257) (lf 7674692289463813898254) (lf 17249067257) (lf 17249067257))) (node (node (lf 31338833158153) (lf 6346364587667236257808) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015642808479) (lf 7084387480700872769566) (lf 105015642808479) (lf 105015642808479)) (node (lf 778319) (lf 1080976073237823546) (lf 778319) (lf 778319)) (node (lf 3260715) (lf 1062946276330831908) (lf 3260715) (lf 3260715))) (node (node (lf 130854635823246) (lf 1143993478645448720) (lf 130854635823246) (lf 130854635823246)) (node (lf 57729796874309) (lf 7600959370658021179432) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 950373879711924232) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3408215) (lf 1153049056546455590) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 4630814725) (lf 3211625) (lf 140746078699562) (lf 4630814725)) (node (lf 97318524493969) (lf 9150449830861283524624) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107132035209) (lf 7527055302971760164908) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654017433774) (lf 140752454680612) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14026940553) (lf 139648178307096) (lf 1153029265336860722) (lf 14026940553)) (node (lf 104465954168982) (lf 6862972505321892069400) (lf 104465954168982) (lf 104465954168982)) (node (lf 53331750395921) (lf 8264961095818015064110) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445854497302812229816) (lf 8707655911099364409352) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4362330137) (lf 113261912113206) (lf 4362330137) (lf 4362330137)) (node (lf 12953559227) (lf 6862945487022662680606) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002143725928598) (lf 1008919572671742004) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3219847) (lf 792714901633499156) (lf 3219847) (lf 3219847))) (node (node (lf 10994736881380318601226) (lf 7526983229984559317008) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8657575997) (lf 9371846796239801221150) (lf 8657575997) (lf 8657575997)) (node (lf 942183) (lf 8265069192104676802624) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 882808885621522468) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 1153035862406725674) (lf 92919001391241)) (node (lf 8855234388183685070992) (lf 1080980468465827856) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 44535388921925) (lf 8264961094718503436332) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419314385) (lf 129756532932650) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080579607) (lf 11274715176) (lf 7674728343549600366652) (lf 2080579607)) (node (lf 35737953542185) (lf 1143997876691959832) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709085556881) (lf 1080973873409228846) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248919741) (lf 8560172030501967134728) (lf 17248919741) (lf 17248919741))) (node (node (lf 29139809902597) (lf 112163071557696) (lf 29139809902597) (lf 29139809902597)) (node (lf 69823350956079) (lf 1080958479172468766) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272265) (lf 9150422830154240180278) (lf 15101272265) (lf 15101272265)) (node (lf 3293461) (lf 9445579723841686962196) (lf 3293461) (lf 3293461))) (node (node (lf 1433647) (lf 6420241635954756255760) (lf 1433647) (lf 1433647)) (node (lf 1153027620231151800) (lf 6862972514117985091624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 1080980472223924296) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 103358119886886) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43432789811215) (lf 3506559) (lf 8781478938181588418608) (lf 43432789811215)) (node (lf 33538661834773) (lf 7526983234382605828120) (lf 33538661834773) (lf 33538661834773)) (node (lf 1062963875027697860) (lf 7822338316140471222316) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712114389) (lf 1071972722408276028) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715094446217) (lf 116559775957036) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297241) (lf 7379562404179991855128) (lf 136901614297241) (lf 136901614297241)) (node (lf 64327135043605) (lf 9372062977818008420398) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578824383) (lf 846754799298068494) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31338833174565) (lf 136353267253326) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372719) (lf 1008893184392462366) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826971) (lf 9150593966940080570422) (lf 1826971) (lf 1826971)) (node (lf 3227941) (lf 127550328487972) (lf 3227941) (lf 3227941))) (node (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 14228750533) (lf 7822257249148155150376) (lf 14228750533) (lf 14228750533)) (node (lf 136355549880488) (lf 1144046260572897358) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359055) (lf 855785088431357990) (lf 3359055) (lf 3359055)))) (node (node (node (lf 44531361898505) (lf 123154966773776) (lf 846777889042399282) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 9150341748868272947224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405532717199) (lf 9371954890327439704108) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445950812216) (lf 792708304429432840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12684845205) (lf 139649654702126) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 1080976070956122136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 581655) (lf 131954280759348) (lf 581655) (lf 581655)) (node (lf 141304358969585) (lf 9445579720543152078862) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 57727649128457) (lf 7379382255796850196496) (lf 57727649128457) (lf 57727649128457)) (node (lf 7084410014100092207262) (lf 7822257243650597011486) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1827023) (lf 1080980471284400186) (lf 1827023) (lf 1827023)) (node (lf 3440943) (lf 101158828261412) (lf 3440943) (lf 3440943))) (node (node (lf 26941189365777) (lf 9150404794865009737744) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877828) (lf 8265060171711282511912) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906480301) (lf 116008409137172) (lf 15906480301) (lf 15906480301)) (node (lf 3539287) (lf 855780690384781354) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 4764852231) (lf 3342697) (lf 882808885621522474) (lf 4764852231)) (node (lf 132503030849681) (lf 8265042144118633463824) (lf 132503030849681) (lf 132503030849681)) (node (lf 8560226109437932765320) (lf 1080959579623637036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192107185) (lf 122608163455014) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422724115) (lf 10603626526) (lf 7010609525898806263864) (lf 3422724115)) (node (lf 135252682399894) (lf 1080959578281459736) (lf 135252682399894) (lf 135252682399894)) (node (lf 123709085573325) (lf 7822257252446690033710) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523833403) (lf 6936804508817045258248) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092319) (lf 136351656640566) (lf 6510092319) (lf 6510092319)) (node (lf 12953559213) (lf 1080956280149180446) (lf 12953559213) (lf 12953559213)) (node (lf 8120901717) (lf 1008922871206674484) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 846758097833050132) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416811) (lf 1080950781651435536) (lf 59926672416811) (lf 59926672416811)) (node (lf 96718788228421268288241712) (lf 1080977170870419486) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 1080980471687053376) (lf 7852597349) (lf 7852597349)) (node (lf 3277113) (lf 1071960072789655588) (lf 3277113) (lf 3277113)))) (node (node (node (lf 92369178460297) (lf 3449251) (lf 1153055653616320554) (lf 92369178460297)) (node (lf 32439284441139) (lf 9371954874934276915216) (lf 32439284441139) (lf 32439284441139)) (node (lf 12249124497688531386436) (lf 7600896322462261133356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014928) (lf 116010288300080) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3691175943) (lf 123156577386536) (lf 8560226102284798001212) (lf 3691175943)) (node (lf 66524279119913) (lf 1080963976328036376) (lf 66524279119913) (lf 66524279119913)) (node (lf 132505178546321) (lf 9371864819434403758126) (lf 132505178546321) (lf 132505178546321)) (node (lf 140754267504828) (lf 8781587002582412951560) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10773348923201055662084) (lf 16107700288) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 69823216705591) (lf 6715398556030482104350) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564270233) (lf 7822284278442500816950) (lf 14564270233) (lf 14564270233)) (node (lf 3490073) (lf 3355754532) (lf 3490073) (lf 3490073))) (node (node (lf 34637904994343) (lf 7379472327789397770256) (lf 34637904994343) (lf 34637904994343)) (node (lf 565315) (lf 9371729708147047514152) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 1117024662405972040) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 846773490995822630) (lf 3293509) (lf 3293509)))) (node (node (node (lf 96217938927759) (lf 86871082516496) (lf 7674692308155511570480) (lf 96217938927759)) (node (lf 64324987412501) (lf 1080950782188306456) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523106831) (lf 9371864818334892130348) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 1153044112770859068) (lf 8121147447) (lf 8121147447))) (node (node (lf 972861642219094152) (lf 139649520484396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136901614182553) (lf 8265006119719660945432) (lf 136901614182553) (lf 136901614182553)) (node (lf 102762974708232082422267924) (lf 1116992771199516724) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445881521099197104318) (lf 855761998687059982) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26940786663433) (lf 16107962464) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117039) (lf 6863008537417445982238) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056395) (lf 7527136375461634375738) (lf 2056395) (lf 2056395)) (node (lf 3162407) (lf 140746078634020) (lf 3162407) (lf 3162407))) (node (node (lf 91277957943849737030778894) (lf 837748699420852240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 4899528711) (lf 7527136365566029725736) (lf 4899528711) (lf 4899528711)) (node (lf 7449976939) (lf 1117024663211278420) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 882808885621522470) (lf 3490127) (lf 3490127)))) (node (node (node (lf 3288473609) (lf 86871619387416) (lf 1098979471933243442) (lf 3288473609)) (node (lf 31339772796967) (lf 6715389545532692463640) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125297806) (lf 819750793317351470) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775554793) (lf 936823494652772360) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 13422362676) (lf 1302559) (lf 1302559)) (node (lf 137451705696443) (lf 1080977170467766296) (lf 137451705696443) (lf 137451705696443)) (node (lf 1827033) (lf 927851479636181044) (lf 1827033) (lf 1827033)) (node (lf 141304358772929) (lf 828743699055018004) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 128105521160329) (lf 8264825971336519286800) (lf 128105521160329) (lf 128105521160329)) (node (lf 9371810785588483047582) (lf 9371783745845017919518) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8657838161) (lf 1117024661466447930) (lf 8657838161) (lf 8657838161)) (node (lf 3211569) (lf 127550328553508) (lf 3211569) (lf 3211569))) (node (node (lf 35737416605737) (lf 7527109330774125920272) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912455614661) (lf 1080977171541508136) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538450182190) (lf 81370236207124) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3375457) (lf 1062946276330831914) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 103358119952426) (lf 90119)) (node (lf 11215841098488869093392) (lf 9371783738148436525072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 128106595147913) (lf 9371954888128416448552) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735727) (lf 14965620772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731956873) (lf 102264782405656) (lf 1071960072789655602) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 7822194189957278826520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750412365) (lf 954858784151732270) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641238745) (lf 846751500763217928) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014031999119) (lf 123151745310772) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1080987066072563736) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 927853678659469364) (lf 2023635) (lf 2023635)) (node (lf 17248952513) (lf 1098959680723779604) (lf 17248952513) (lf 17248952513))) (node (node (lf 1044936280432255112) (lf 6346391609265000529936) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 35738356228145) (lf 8265006123018195828766) (lf 35738356228145) (lf 35738356228145)) (node (lf 140752589668568) (lf 9150485886046581620800) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375413) (lf 855785088431357988) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 1098981670956531754) (lf 40134926082057)) (node (lf 132503030833297) (lf 1080976070419251216) (lf 132503030833297) (lf 132503030833297)) (node (lf 5302231115) (lf 927836086473228332) (lf 5302231115) (lf 5302231115)) (node (lf 132507191877809) (lf 116010825220138) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46730922074117) (lf 116558836432926) (lf 9445615772429915291704) (lf 46730922074117)) (node (lf 66524279136309) (lf 864774695634239512) (lf 66524279136309) (lf 66524279136309)) (node (lf 114912858284177) (lf 7379562416274619760686) (lf 114912858284177) (lf 114912858284177)) (node (lf 17249034477) (lf 7674692286165279014920) (lf 17249034477) (lf 17249034477))) (node (node (lf 1297071879068254224) (lf 113262180548666) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 35738356244527) (lf 6715389548831227346974) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901705) (lf 1117015860944044084) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 6936804515414115024916) (lf 3547567) (lf 3547567))) (node (node (lf 59926672416805) (lf 7084306408210998558736) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197744825) (lf 1080987066475216926) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 9371954901322555981888) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 1153049056546455588) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885804043) (lf 3219847) (lf 1062946276330848304) (lf 2885804043)) (node (lf 11289920813158069854226) (lf 6346391613663047041048) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14027432139) (lf 7600959372857044434988) (lf 14027432139) (lf 14027432139)) (node (lf 7852679219) (lf 1098994319367241776) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 11543150636) (lf 8781695117560772362300) (lf 1253401)) (node (lf 66524279021593) (lf 7527109335172172431384) (lf 66524279021593) (lf 66524279021593)) (node (lf 8855446076609906966672) (lf 1080980470479093806) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 115457138711704186634747998) (lf 78067876003854) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10846928735012546469894) (lf 16107765832) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 69823216672815) (lf 1080959578684112926) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007709) (lf 8265042165009354391606) (lf 1007709) (lf 1007709)) (node (lf 3473695) (lf 129749620146212) (lf 3473695) (lf 3473695))) (node (node (lf 25841409253391) (lf 9150359758868735950864) (lf 25841409253391) (lf 25841409253391)) (node (lf 97926681115941660810297348) (lf 131952670048296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757367775272) (lf 9150593979034708475980) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408201) (lf 103358119952422) (lf 3408201) (lf 3408201)))) (node (node (node (lf 113260302041231) (lf 9664102416) (lf 9445579739234849751088) (lf 113260302041231)) (node (lf 64325255864357) (lf 6862945483724127797272) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 9371873825534146887724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654621749430) (lf 74769341120520) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1269787) (lf 109962840309806) (lf 1269787) (lf 1269787)) (node (lf 1116998273120665752) (lf 7600959361861928157208) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1098997070630109332) (lf 131953878057012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70927023808577) (lf 6936804512115580141582) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 31339370061861) (lf 139654620758136) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911243935) (lf 1080963976730689566) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321741) (lf 8265042167208377647162) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 882802288551657508) (lf 3162411) (lf 3162411))) (node (node (lf 104465417232526) (lf 1008885487811067920) (lf 104465417232526) (lf 104465417232526)) (node (lf 57729259987013) (lf 9150449844055423057960) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639370194860933196) (lf 1144050660901109880) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3490133) (lf 1153024867290284070) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 129749620244522) (lf 4630585349)) (node (lf 106114751783085) (lf 7822284257551779889168) (lf 106114751783085) (lf 106114751783085)) (node (lf 119310502109321) (lf 6715398563727063498796) (lf 119310502109321) (lf 119310502109321)) (node (lf 139654084812974) (lf 116011093688356) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 114908697059465) (lf 123155503644696) (lf 1062953972912341042) (lf 114908697059465)) (node (lf 93696104730988573316399126) (lf 9371720692151699734552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750412305) (lf 1144009971319865390) (lf 53331750412305) (lf 53331750412305)) (node (lf 136904835801273) (lf 6936768480020026228744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 999903581552427150) (lf 102266795671606) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738221977645) (lf 1144046256949018648) (lf 35738221977645) (lf 35738221977645)) (node (lf 2023623) (lf 1117004865827602484) (lf 2023623) (lf 2023623)) (node (lf 141303956119745) (lf 81367216242708) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10994520702001000833034) (lf 6862900443329807499280) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8657575999) (lf 7822320294045380313118) (lf 8657575999) (lf 8657575999)) (node (lf 876645) (lf 9150503900445091135552) (lf 876645) (lf 876645)) (node (lf 3522869) (lf 1098979471933243428) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869319544422404) (lf 3342703) (lf 1098986069003108394) (lf 79791760605869319544422404)) (node (lf 132504104607889) (lf 1080977169930895376) (lf 132504104607889) (lf 132504104607889)) (node (lf 13893214411) (lf 1116987273641361452) (lf 13893214411) (lf 13893214411)) (node (lf 141303419347153) (lf 116011630624810) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295441557) (lf 139648580960286) (lf 8707718990081450033212) (lf 14295441557)) (node (lf 31339772715033) (lf 1008889885857579032) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709085556937) (lf 9150449847353957941294) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846266557) (lf 9445579717244617195528) (lf 16846266557) (lf 16846266557))) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356211743) (lf 7600833264370896437278) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 1144050653250650164) (lf 14564368585) (lf 14564368585)) (node (lf 3326223) (lf 9445561709443177447444) (lf 3326223) (lf 3326223))) (node (node (lf 130304812916909) (lf 8264898028930557345808) (lf 130304812916909) (lf 130304812916909)) (node (lf 141300197695665) (lf 1144046257351671838) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274567) (lf 8265069196502723313736) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 96760244813862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13691617424) (lf 3408255) (lf 7010591507102250238000) (lf 13691617424)) (node (lf 31339638579221) (lf 6862900447727854010392) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432133) (lf 9150485875051465343020) (lf 14027432133) (lf 14027432133)) (node (lf 66528305913909) (lf 140746078969906) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252196339615170568) (lf 109962706092076) (lf 9445804925813288452156) (lf 84628054252196339615170568)) (node (lf 136902151184567) (lf 1080966175351324696) (lf 136902151184567) (lf 136902151184567)) (node (lf 696403) (lf 9371954891426951331886) (lf 696403) (lf 696403)) (node (lf 115457101795695841518534718) (lf 855761998687010830) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144912193109417990) (lf 139651667968076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115691405487) (lf 864777994169122846) (lf 106115691405487) (lf 106115691405487)) (node (lf 1007643) (lf 8265096208204882935862) (lf 1007643) (lf 1007643)) (node (lf 3293473) (lf 101158828195876) (lf 3293473) (lf 3293473))) (node (node (lf 61026049810447) (lf 6862972500923845558288) (lf 61026049810447) (lf 61026049810447)) (node (lf 116561924391109) (lf 7379517376979811090472) (lf 116561924391109) (lf 116561924391109)) (node (lf 132506789159081) (lf 1080980472626577486) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 129749620244518) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187857) (lf 112159850332176) (lf 9445777897618454413360) (lf 1187857)) (node (lf 64325524299797) (lf 7822176175558769311768) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858267791) (lf 9371900847131911159852) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926621024313) (lf 936823494652755976) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1532059) (lf 123156980039726) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 9150485864056349065240) (lf 33539064487979) (lf 33539064487979)) (node (lf 974937) (lf 927847081589604404) (lf 974937) (lf 974937)) (node (lf 17249067249) (lf 8560136005003482988558) (lf 17249067249) (lf 17249067249))) (node (node (lf 57728185999397) (lf 684626311687372816) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551833775) (lf 7379535385880762466334) (lf 140200551833775) (lf 140200551833775)) (node (lf 1040479) (lf 9371864826031473524794) (lf 1040479) (lf 1040479)) (node (lf 3326251) (lf 1071953475719790628) (lf 3326251) (lf 3326251))) (node (node (lf 1450033) (lf 6863008529720864587792) (lf 1450033) (lf 1450033)) (node (lf 44535120437257) (lf 8265042157312772997160) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639370194458083372) (lf 116008006533134) (lf 1639370194458083372) (lf 1639370194458083372)) (node (lf 3424599) (lf 96760379080746) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1006706695) (lf 3228009) (lf 846777889042399274) (lf 1006706695)) (node (lf 132503030849705) (lf 9371810759746200797200) (lf 132503030849705) (lf 132503030849705)) (node (lf 128107668906121) (lf 7600842279266732589100) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192107241) (lf 14160314406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027202705) (lf 92369580261406) (lf 1098992666072973362) (lf 14027202705)) (node (lf 135252682408119) (lf 7379481339386699038744) (lf 135252682408119) (lf 135252682408119)) (node (lf 53331750363153) (lf 9150404811357684154414) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445854497302006923448) (lf 9445525674049088651272) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6509813785) (lf 116560447045686) (lf 6509813785) (lf 6509813785)) (node (lf 12685107373) (lf 7379454321087469649950) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 131955220398132) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 6936768486617095995412) (lf 3227907) (lf 3227907))) (node (node (lf 1417261) (lf 7600770206279531741200) (lf 1417261) (lf 1417261)) (node (lf 4362543153) (lf 8265060166213724373022) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 1080977173152120896) (lf 942187) (lf 942187)) (node (lf 3473719) (lf 936852081955274788) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 1099008059235991594) (lf 110511187435657)) (node (lf 8855301943827497320592) (lf 9371900831738748370960) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 59928820162629) (lf 9150404810258172526636) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419314353) (lf 130856044576810) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691192343) (lf 100066832859176) (lf 8707746011679214305340) (lf 3691192343)) (node (lf 35737953542169) (lf 6863008534118911098904) (lf 35737953542169) (lf 35737953542169)) (node (lf 132505178579089) (lf 9371846805035894243374) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443613373) (lf 9445615746041636225032) (lf 16443613373) (lf 16443613373))) (node (node (lf 55528894308389) (lf 113262583201856) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956063) (lf 9150359766565317345310) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711950553) (lf 9371783759039157452854) (lf 16711950553) (lf 16711950553)) (node (lf 3375385) (lf 9445831925420820168724) (lf 3375385) (lf 3375385))) (node (node (lf 26941189349415) (lf 774698304234946576) (lf 26941189349415) (lf 26941189349415)) (node (lf 1153027620231151792) (lf 7084333443002902364200) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6912794663) (lf 1080987069293789256) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 134148203560998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863553039) (lf 3539327) (lf 9445561724836340236336) (lf 43433863553039)) (node (lf 64325524299827) (lf 7600770210677578252312) (lf 64325524299827) (lf 64325524299827)) (node (lf 1695823) (lf 8265060173910305767468) (lf 1695823) (lf 1695823)) (node (lf 16645005524) (lf 1153024867290472508) (lf 16645005524) (lf 16645005524))) (node (node (lf 119309428007061) (lf 123156845821996) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288604825) (lf 7527136356769936703512) (lf 106115288604825) (lf 106115288604825)) (node (lf 102762974726248130400632900) (lf 864791188308672564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310388927) (lf 792711602964348942) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691372703) (lf 131951998959646) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 9371954895824997842998) (lf 1728715) (lf 1728715)) (node (lf 3260709) (lf 129749620178980) (lf 3260709) (lf 3260709))) (node (node (lf 91276186993368266130636814) (lf 1080959577744588816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1630279) (lf 8264979106917989695528) (lf 1630279) (lf 1630279)) (node (lf 131957033337000) (lf 1080987070099095636) (lf 131957033337000) (lf 131957033337000)) (node (lf 3408207) (lf 1044936275599491110) (lf 3408207) (lf 3408207)))) (node (node (node (lf 3288473615) (lf 16107307024) (lf 855785088431358002) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 9371702677753190219800) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131405532684431) (lf 1117024660526923820) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643491687329514818043960) (lf 74770146443272) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1548443) (lf 12214255668) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665754) (lf 9150503878454858579992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 1116998268757737524) (lf 974871) (lf 974871)) (node (lf 141304358969537) (lf 81366679322644) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 101716705222793) (lf 7526956208386795044880) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588751548590) (lf 8264979101420431556638) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2089183) (lf 1080987068354265146) (lf 2089183) (lf 2089183)) (node (lf 3457327) (lf 103358119952420) (lf 3457327) (lf 3457327))) (node (node (lf 35737416622121) (lf 9371765723749927010320) (lf 35737416622121) (lf 35737416622121)) (node (lf 99135164195684672269221896) (lf 1080976072029863976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131957301805228) (lf 116008409186324) (lf 131957301805228) (lf 131957301805228)) (node (lf 3391835) (lf 882802288551657514) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1122313) (lf 3178861) (lf 936852081955274794) (lf 1122313)) (node (lf 106114751766697) (lf 1080973871395962896) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262138234951729288) (lf 9150368781461153497132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303419363561) (lf 140752454680614) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422740499) (lf 100066161770526) (lf 8560136028093227171896) (lf 3422740499)) (node (lf 1515577) (lf 9150368770466037219352) (lf 1515577) (lf 1515577)) (node (lf 132505178595533) (lf 8264979110216524578862) (lf 132505178595533) (lf 132505178595533)) (node (lf 2089211) (lf 7674674271766769500168) (lf 2089211) (lf 2089211))) (node (node (lf 4362280977) (lf 139650191573046) (lf 4362280977) (lf 4362280977)) (node (lf 1581245) (lf 9150341752166807830558) (lf 1581245) (lf 1581245)) (node (lf 5973385241) (lf 131955623100468) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 855765297222008852) (lf 3326211) (lf 3326211))) (node (node (lf 33538124898341) (lf 9150296708473952649232) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691421881) (lf 8265096195010743402526) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258181) (lf 9150539929242110165056) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1098981670956531748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109961364504713) (lf 3473785) (lf 828759092217921584) (lf 109961364504713)) (node (lf 32439284424723) (lf 1117024658647875600) (lf 32439284424723) (lf 32439284424723)) (node (lf 12249124504285802504266) (lf 8264979109117012951084) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9445818464107210014896) (lf 950362887279837232) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671562903) (lf 16107503656) (lf 8707800054874742849596) (lf 10671562903)) (node (lf 66524279119897) (lf 9150404799263056248856) (lf 66524279119897) (lf 66524279119897)) (node (lf 132506252353681) (lf 8265069182209072152622) (lf 132506252353681) (lf 132506252353681)) (node (lf 137455329968316) (lf 9002947931467330224136) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10773348927599102173188) (lf 131954280783936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 34638576082975) (lf 6862972508620426952734) (lf 34638576082975) (lf 34638576082975)) (node (lf 16711884953) (lf 8265006136212335362102) (lf 16711884953) (lf 16711884953)) (node (lf 3522841) (lf 101158828163108) (lf 3522841) (lf 3522841))) (node (node (lf 26941189316623) (lf 7527046280379342618640) (lf 26941189316623) (lf 26941189316623)) (node (lf 581699) (lf 864783491727261736) (lf 581699) (lf 581699)) (node (lf 13282196222757368004680) (lf 1144046260170244168) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342661) (lf 936845484885409830) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113810124972175) (lf 92368640737296) (lf 8560136023695180660784) (lf 113810124972175)) (node (lf 33538930286629) (lf 9150296712871999160344) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028331806735) (lf 7822347323339725979692) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523800631) (lf 1153029265336983620) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850667668) (lf 11677368366) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 1080969473886257176) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134704738771093) (lf 1144014369366392884) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445881518900173848766) (lf 1152999578522697742) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727649128487) (lf 136354475212896) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117023) (lf 7084369466302363254814) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 7822284280641524072506) (lf 1663131) (lf 1663131)) (node (lf 3211559) (lf 96760379080740) (lf 3211559) (lf 3211559))) (node (node (lf 105015240155279) (lf 864770297587728400) (lf 105015240155279) (lf 105015240155279)) (node (lf 98531217785703672605851654) (lf 7600923341861002149928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 1144046260975550548) (lf 7315742763) (lf 7315742763)) (node (lf 3293521) (lf 936852081955274790) (lf 3293521) (lf 3293521)))) (node (node (node (lf 5435957257) (lf 94568200896536) (lf 1153022668266995762) (lf 5435957257)) (node (lf 34638441930791) (lf 6862963498122637312024) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125265038) (lf 837765192095268910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775554745) (lf 1044909887320277000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2080563215) (lf 13690830900) (lf 2080563215) (lf 2080563215)) (node (lf 1126004373065261210) (lf 8265096191712208519192) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777863) (lf 1008916274136809524) (lf 1777863) (lf 1777863)) (node (lf 17249018097) (lf 846758097832935444) (lf 17249018097) (lf 17249018097))) (node (node (lf 101166882300040) (lf 1080947483116503056) (lf 101166882300040) (lf 101166882300040)) (node (lf 9371806279240076607646) (lf 7379562407478526738462) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106390194929471084095537232) (lf 1144046259230720058) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244337) (lf 129749620244516) (lf 3244337) (lf 3244337))) (node (node (lf 26941055115281) (lf 7822257235954015617040) (lf 26941055115281) (lf 26941055115281)) (node (lf 128106595147973) (lf 8265096200508301541416) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503516619794991923246) (lf 1098994317488193556) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408225) (lf 1071953475719790634) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p33044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6209bc0051d623a6409b818f85e23a2209bce7d1d123a6409b8ebf0c8e39bc12d80051d6206d414082450f0a20b43b1876d031e398c0f18ebd0bc216cc124418f808e006c8b28194826f10340c880051d6206d474c8e6f1d120bc473e818f05021dac41a8136831f00147588e9905e239bc20681910b4a3aec0da818e826f16442c687610f06052409b8244881b001475881b51d32164c73e8281081a3af40f1858f1d12398c75d82f10036053c3af88470ed2063e0c79128881b17847444191800a3ac474c8191081a0a0473e440d800a3ac40da8e991cde103475e81e31d1239f473182f10b62006c0238eb9032a188c3b588350ec2051c0a8815522921752206c5b31cf906462068ebb0b1e064475e458f800a3ac40da8e991cde078c7448e7d1cc6163c140801b0ed61c640a74191881a3aec0028eb1036a3a647378191108e1da4744858f85e206843bd4191800a3ac40da882903223b0436285fc83231d7c0028eb11cde064475c858f1d3e435473e458f8d0618dc0bc85d483232054737858f0d663a9c0c8801500223acc73284e10cad163e73786690d0a17040b78e9e83230644737440da2a639bc35b8ea7032306440cf8e8883233a647378253000a3ac417581b502821d44422876703223a22124c14f000e0652002c1b51cde163c0a88e89000a06640d0819f02663a4475d8ea703be07841d08e7d1cc63af40aa81590036011c2f085b31d3e3ae420681950ed620d43b0880d029e09ec8a88e991d7e09243238598881b39bc744800503423aec0cc8e910b1e39f40ac8eb903c23af42d985e103be398c023801b033e3a9c0998131036a3a6435b8ebf0c8e09242cc88110f561d9438f814f047e002a124cded077a3acc22983d107aa103407c84e6800b163c7378005106a1dac89e912c800b163c0a881b51d3239bc3aa8761101a09248a381df03c239f47318ebd02aa056400d85e10b663a7c75c814f074a09ec00291511d7d001612d8647000a05028a8c68905c1451e2c78e6f225b3a440a98e7c84931e0c2c78e991cde16442d285a9026e3aec75f912d1cca027412482ef225144b673785a91d7e169475d85ab22a23aca2c7ce7d1d3239bc744858f1d4e44b475d81a1228d44b62c7912d1d4d163e7448e991cde094c0cf858ea25b3a64737912d228f163c897c259225d163e7448e6f0272163c3a88e63108a07948a38ebca25b3a2474c8e6f03323a440ef81e11cc63af42f085b322361d743af8845108e1d44405912d0d6e3afc2d48647027e00160028598a25b3a64737825b225944ce8998752a1ab09fc2d990d4a27b078489e81b503be064c0238e62827339bc8b1813922aa3a9a8a3c5e1228d45a62f081cf008e064a8b1d1691cdd163e00d81c70b1e052c2c685930276458c8b3458f8eba1d7c42288470ea21da409d858f22cd45a609d914f0272169475f91531d75459e02381c70325451e0e485b3228d43560aa81d30291063e737819f21aa063c75e804703c6398a8b2c593029d458e89387508f7b1fec3de5161a2621d428afc44d0ac545760ac8e7ca2b7112c2b15159874a077c11c5157877a13541e350d58bc243528aace6f002244ba8a9ce6f002a00447598e6522a3138489a514f8b5209b409d514d8bba17a28a5c52f0a2945263448e9e8d33185c2eb46938d26140434c4817906a205a8a3c75d0ece45160a580070325450e4268836a2831dac38c911aa27f1a84181513d8bc23af289dc27d048944e60838064a26f20d441147158e2a082289ac45307a9112622485628e7f21143c047278e4e1cfa419c82d106544ce423877c904b17bc390c721104944c6422875ca25f03e473247198e321d82896c6b71d7d1ea623b83e28ef7177c0c847158eba21143bd43118efa1c543d48310a257211c3b451298d6e3a9a39ac6d10e251c7638e8734a24f21143b351258a5e139a891c8350f75448641a8754a23f1d9c422881ea23b14b42c2511b8036071c0a54741909a1d02517d11d2236289c2428a2ea23b287c6d684891b61446e249848d1b81446600c85b10295444641d883d0f6120fe0cd82ef18211c968888b928e4720fc42087230e4a1f2c39e83f909ea033a88bc83f222b20c43e551138ae614d425d8584a2232c742de8bac8c6b18d42ed510f8c7608e2738c15f02a639c2385c5730a6e1c2c2c350fd81da0422211c57521f90ffe20683ff0a29107621184ff0839443627083d4a21714f407151098ffe172642487e28b8f17242c685c6a20f109c21d46d38aee145436985628fbb1c943ee510586ce0d8c64a51038aea0f84217849b08f5440635090ff862e0c0287ec3e108fd43ee2b984af0b0543e635086bea1ef10bc22a42fd85aa14fc07140e58e92201c42a40db81ca140c06d42fb85fa158417d50f58bbe17a2879c5ad0bc217fa878c04b21df01242fb50ed81e2042a875c2a1064a43a611e828aa1cf02dc05480cea1cb00ec20f50e3847a0c2413a50e18a560acc33a50df815e437606e80df006a0b8286cd0d921ba2ea408c8a3aa1bb0474092899ea1b32e2c6d2811b142915062a08b8b1b4a045c5704541a1b22ea408a8b0889d7133c275854109b5436e076810a9a87437486d8d43054a33da86ecae1157e0a8455950db856e0aac66e50d98246047452f50d78ace15ac24a85250afd43560e682ed0321) (ReplayFast.packedGroup 6 0x439a413c4a51d7d20860fe91b2903b15d48a9480f83fa4672124c5ab0491202e2cd914c900f057473847b782ca44621e2c3bd07890f1e1de83c687930ef41e444dd899e1372231c56d08c5136e26784da89af133c26b457f8ad615fa364c56f0d91040e2b881028d9715bc36546c78ade1b1a367c56f0d9d11a62b6846888cf15b423344618ada1182232c56d08c91e9e3db87a68f1f1edc3c74551900e15423e1c8070f850f7e41a83de801720d40054729906a1ca23f9c8470fe51ee642387b88ea7211c3a947fb908e20823e9c8310fa51cc641887308fdb20f43f647f9907a20ea3c5c83d0f151fc642487f08f9f21243e7478990921e223cfc84d0f3d1dc642687708f571eac41747f78f5620723dfc7ab0f7d1f7e3fd87de8e9f1fec3a7472b8ff61caa3cec82d0f391cce41687328feb21144134599901e16623f9c80b0b3115463fc85508fe31fdc2a844f98fe213e23f7c7f509f11fb63f784f88f871fcc27c47c18fda13e21efc7c307bd1c5e3e083de80171c5c00552118b620532907c0ed23cf02fc08546cd8ade1b32870c65d21c144be2b9912ea3af14fc8eb51a98a7a479a8cfc69f23511cf616a873c832313440c8516b8aee45aa8b6c57322d943f62bc90fc8b1315cc2c445858ae61612274c4d109d1139626884e488f715d423d458b8ae6162a23ec57508f911e62ba847888ff15d423f44818aea1202370c5770dc11b662bb86d88dbb15dc36e42fd81820bf2087c579021d04262bc8108821715e408546db8aee1b6a36fc5770dbd44de29a9136a31f1a7c8cf435986b2463a87dc53521f5161e2b985350b0d48363719154a41715cc25f87050b11482607680c306da04462bc8110a1b715e486d520787c2129c21051cda39a0fda902c53b0dfe172c348520380ba03c41b3810d8af20432900d1790ce947fe2bb80c306e2436a8fec69f026d47ee28980dea3f315d41f085148e871e843a151f3880e145289bc57323e51eee89b87ba8ec30f6488383f70ec21f3a8fbc1431fcd1f2e41884f30f960fe28fad1850ced47ce2578584a3e312f401b80dd0a2210828f7c2b10cba19d2888d111073947b62c7839ca3d716f433c47c9907a1f228f4c0271379479e05f803701b947962428c56a3c71a7c1b991a8a3c318843138fc0a3bf15cc3828586a3bb19e441b884b909a15bc42586c8a3b717c436051d98d3a15bc19e865f0d91475e33182d50d2d45be2b9916ea3ab15dc30286d90dba143c332837500c2454a8e9c2b123a3197433c41378af20dc409b51cf8af2181402f86d90a1e454a8e6c7d50f89136626784d8a36b15e48da44e389c617da8e5c5730b0d47262de8c4ca38f0f641fc477790621ddc0ed44e78a62139a8e2c6610d291c6e00587fb0e35470635091c0a38700dc25e809aa3830da48d441398aee04e28dfc0db237b037406082e09d7f0f8475f51bb8a2203728dcd1150e751f9e40387e6a36f15cc8dac5390b0d1f5642687d4a367080c4e251b18042009454051af8e0a160a8d6c347233546a62bb91a889cf134427344e389a2138a8d5c5bd0a4e00941ec848d07f146a637786070db9469e28185130d2946962f886b8a347158c35c85f10861468628a86910b960f8a8cfc5770dda198436d440d86d615dc20644e78caa139a8cec1f71839466e0a1828ca3331294211519790a646564188776a327461433a51918e0e086c1d942978c921b0214ac2950a260a5a8a8d1510ce1463e3328e88a31b02bc060853301bd3a262bb86f31d110d8e2bc836282730d9409c518b88e201aa8c4c0372215461e2b9871122dd46162e48838a3071c1c8c0c22f077545fe3278674a2fb03a48be512589a244928bec28b05ee1e4c3d0c8490f411e464268790a2f719d48a1d1430f2145e640888368fd721343f584f8a2ef17dc35e45838ae612e429a85828f6b1edc3da517590a61f6e41887daa2e7197415390e8a2e30c541db516f897e16228b6c7090b0d43b62bc836b21d945ae3788586a2cb0d3418983b0a2c703b46f651558ae614dc2c35153895a11fa8a8c4f307f1452633186949d830c5476051478af20d44876513d80c2440a897c4b50b0944b62b086baa25309b47c1511d85161e5641e87948e7320f439c50d58d420c6435d4ec18d421aea341c53f0ae61a0a2c7c58f10953afe30284789d7b15dc1af90da9d77134427344e38796138a758c4d109c5201640388049d3f185c2fb47558aee1d5274cc23d21153a4633085770dee0d7c744c69f0db539f611e90809ccb14fc06f4e63854a0a2a6f6c57906ae030c085473d8a7e1cf23cdc7b70f351f8e29d85cb0d2d1d763ae87e28e1f15cc29b870e90531ff4408c84d1095203635087c78be21af23c2c56f0cbe0cc43644783815e03ea3c0c33921251dee2b987548edb0f842104769847a09d2387c70f0b0d1d9e1fd87638fc61d8642487c686c70d8c06190ec8ebb212442747558a6e1a0a3a4c0bf01bd1cf606080de8e3f201c3a446838e02161a2c8c805100e21022c7c84d0f59103605f90ec850315cc88e4249802a04f20c8c52f09c904e635181378cca1b6a002c1371d2239bc00281991d11001609c80051cf9063e403873c82733a647378253225e3a9a002c1371d2239bc0a98e99000a3ac4140818f036a04e43a888450eba1e040a380090485063e0028eb1031e)) (q (ReplayFast.packedGroup 6 0x3c7213bd30f12ae4b148a9864f268a02a49a382cb261e0b5c979831f26964b1413b92d109ba0c3477f8f11033208a478b4277815208f413b8f0e89bb4d249684277853e1974054864f016e08f46fe83e91e3a05441769173264a1e4c3cc87911e2a1e242e4818f106e09dc97884dd246e49c42d0800d25b64d3693b83c4a6970b5c98792f305960a7c5bb8d33259e15c405a865d04520fa40258d671ad600e42b491f50b72060a9a4c04918694d1e962933aa68b0b5c987888ea687401c9a0c19920814cfe19d80bb261a03a43cc871f02054cf69629152a6770c7c3c6c0ed01f51da626d878d0ed14ce611483b6a66f170c01693358e56206a999c471098d4cc62138464a65f08ac1db532d8be61af2995c05d02194ca610f83b6a64f12ac2c45325874a3c0479882531e3d4c8e28e852715d14c7634f931ca6430d6c02e810ea4cf499c33c531f8a6a12ec2c551158ada0f6488a51f58a3a47d426d531d8d760e7c744531b896a162298cc06302194c3605d930ca62f192493e522780b2489a98ac7090b11489e9138102a6270c7c1db531181de0c4c07d530fa58a0b6418f8709261d49ae2b483c324d54c3e07d85610cae1aea986c33b22e509d626d878d04e94c2e19c818920114c2621387d508c94c1e2e784bd0839329664f86e5194941860cc81a7034a408a6adc19f0342418269acd3506960d045ae4d35967a0d0c6484c97a60e0cf41a48b3e96932d2469a8d5b0682325a5a4d30719460cec5a45307868a0ce41a38b7ca60b2c2c5d5811314794c0e32b927ca5732a9408b8b4c974b4ae45d252f38a464bca1f4c4cf07d21f843f485c90fd61c9c41c80cf07d619da980cd7b022e2df297fc5f303654bee0d9804ea5d3018404d5283a5d23552275c6cd22f219e21f4c4cf09d613741f480cf0e6e1c9c3f5884325050fa61f483f125f54bf600f8182a5f71fac97cc8370ced4bde3ca885123b14bd636688290afd4bce28e852b15fd4bc62b484da8807104c2018514a5df18340f552ed8aca136a3b4c30d0ed14b3658392cd174d485e2b4843f242e136a975cb0f022e2eba974cb69022e2afa973cb3725cb045c54652e3a59634aa970c23d13e14b7e37292c6a5bb046c08b896ea5b7066412452a9833e069480150d1a1a244a6954912921154aa612b825b1f4143467d692a921a14b6632792c6a5af17c496ac5f3009d212e425857ea5a700e40c152d195762d9408989f0a59f2ddc566811314014b360898a38a59734943728d2ca593196c32e89f6a58f159491c52b1816e45ca957d2b1255d4b1616b80b0a55b2acc9568b58a5871474960c64f257f15a491c52bd8ad2193c32e9238a5770f0c26c52b9822e2c1251bc113146d2e8e5818dd9022e2e8a5b1d2010d912ae655c811716c54ade33a85910afd4ad632d865d15814ace32d865d1aad4ac69588a5f02362c22958c12102262ea2957c981133e045c51d52ad822627aa955c4a90b114aa6129909aa54f1e6c42b478d8fce1e32952c4b30b114a8e19e9172a543158407d511da23a2142895d12b0ef94a7e1f084a508414a7601d82d10182442a94dc6070dbd4a6616786632501212e42587fca3d300848f4529785662c9a8a4c2cf22914a56319858aa44f489c23352938d3a0d043645289a5121b02948c24f05ed4a3e3c88736a51b1824945c49f08f94a263168692a50f125424b8c4486a70c7c34f80ef06a60c02942c2cb04560eca941c3e70ced4a0638687e2a4ff0f0c85a41118a2604423f9c65b0ce91c5e3f9801d0e2d49f6379869f063e1aea93dc213076549e62e88696a4ef1efc3ad52758dc6472a939c5cd0d2549c632e82a70ced49be1f18514a4db015490d526b89ae485c22152698ad2441c90b84d6a4cf1f0c42052658cbe1fb442851b3815e14cc8d95263854e19d2930c3e108f1497e06080e2a4bb00dc06d525b8c0a1b6292cc5010a26037292bc5f1096e1912424c3d91091495629f85cd05ba1a5a909c5650a3212441e19212a3a716f48e95253893e43da8a8c0250b7a4542928c03501b5021600f8084a49f1bb434f924d8cc21b62925c22d030d492605f90fca48f144c07148038fb6200a922c0bf01c5490e02c8102a4830dc4085523f89a2158c272844b009d48f61e0843aa4773aec35980fa8ecf0f0c2b4876709b148e68c984daa46f02dc15280cea46b213c2e484daa43b129490e5233818643f2918c64909ad48be33283710dc148b618c86a122ed48ae1b592298d461b6a913c7db0e8d489629280a92299488e2878696a4431534363511589f244541fc521f87f61d8e3b184d688eb11d421851d18566474290ec3e108f5486e1ec8462a213442426b5207807214ec2e89206a43345d423052178fa61f928a6c5650c9e453290ac373231d446688c90fca42713642e487ff0afd15462a88854a3e314b48b551d58a5a0f4427251cf8a0643f28d9c4e500960f428c2d18509ad46b62178478a26704f4899820aa33b109c231515381de0c6407d514d8afe442426d511980a2118a38dc69f0db9166638d8598a1cf1a7436450df8de2437a871c64921c1437e3328ebf8d3e1b6a738c605109b1a7c36c4849884e1182423c5d1083921161f08418887310e423087d50f9920f629990de9077473c8ea47238a521c8a41ac53d23e120c632f91ac905f0a84871482d8a3e) (ReplayFast.packedGroup 6 0x4d9e1358f0aa39322c48e48c769d373a6c0b881591ced3a6e7e681571d354d967bc82ed1e994d8e11783b6a6c305640af8f62a6bf185c2ea535d8d3e1af29adc5d50c460eda9acc14311614d5e539811716393fd622884c69ecb3fd47b2819f20b14d567ed81cb1da942b69aa88c6a05740ac17882eb204140ae85682ef20553a26379869f063e1af47449357118e17cc484535786b21bcc34f831f1d120bec35e93550be6246c379831f0d3e1af41ac8e8905f64d542f9823d12594d56464823d11954d469a88223076d4d46379869f0dba0c7c35e93510c3a4d4e02585f6a6a31bcc9894e89863e3a2428786f30d3e1b740cb86bd269e0edc30e82190bee1844250842f011211ea9a7d34b268d4b3e9679271a4e2048408b898ea6971bcc18f869f0d7a463c9818e890a0e14042bb845322be4d2607984e4a68f065c027534593ba2d3408d8ce4a67b09dc172530f820e0b923c7c7e90f1e09e27d4c189261d3dc67ad8fa9033a3dc279bc25b1e6d4ce6644818919c94c960b28f3aa61f07c47a552df81d24c3419d92dea08f4c3c992904703323dfa992c19d03423d7a987d00f1fde069c7a6530785463dd2980d301260e3e041348efaa60f099c1328f22a60341f478d82711ee94b7e3c987a105e54b1629691caa1cf25fc24a8af49cbf10640be841a820f0b5c44192df113a0b649628905020e1b8c48586e512122434115835f26252d4e2e7929e820f4b144828121020e012c4334107820e2d4c1f283d096a74b144828121020e219c5a983d10b9e24225a9c229030600e447e4107a58a241409081068a93196c873410790ce09dc2a48eb109ca0284962890509a20b6416b82cb053e08a45a9831f1216041c062450d8ace15fa083c50d0166192429280ed0096397c33a883710822044402818f019e007c980832306be041c04d84830afe151c2b386c91a214c061db810d00be10c435285629cbf197447b4b53859609dc96f88f70a923ac432492c5120a149416c890b21c220dc4208811100a397c5a98b51242e2d5a72fcebd228e24348ec88f88a930b6448582cb04ee4b7c28188f70a5e4b1448285250ad60a7c2a4898b13c2436c0768ebd228e0e7c1d380fb13da277405091d91cbe21422a4c65d04ee140c96289050a4a4b7c2b5829f26024c1c18f854901de2d345a987fd100220443fc91d921c22d6c3248b5709d21bec0508e5e96a7012c5a98567092215fa72fc65d016e1fe439c91d1019e0fc41f58e5f0fd9152632e80b70a4a15ac07d80a100962d4c2b384910afe1ffc40087cf0ff21ce48e880cf07e20fac21d85490fd94c1e86d8ebd228e43f4990832300be012c48688df11f223fc480869d092234d2980c52f11f94bce25885f10c894b7e962890505ae045c441474785f623e23a2c7470fb61d142b8805507b21fb42a48462a58b09dc951c52d22d94a0e087855f0a221202935c4bd0b9e1082363c67522f21b1a90cc3471a6b17ec1ec842724321b3a27cc4630fb613e25d2c4a50c0a190a556c03901351f461e183d90aca49a488387d10f9e1f243ff83f50cda15fa26ec5cf0c8509de16b930f05b209dc26e8ab325e62ab455792c5063e4cec5258ab10e0e4b7407d804b0ac22aac35d86bd0c92179489a9217155212449354b618d3a212a26ec277261e13744824ac18226279a55cc8170b852ade2818511083d137613b92c5022e4cec44e4277956e09dc55c829f09ba193c054812105964b1416b930f25e62d8456086e3022e2e8c16c831f26064cec99c89a09583193c2b280a909b6172441c8ba321c24b1c32c81171d122e9255bc2771572137432782d7261e4bcc96282cb053e4cf469a86e30de61c1c5679283156e2b0499d8343149934d699e8b6104ee2ae426e864f05ae4c3c97992c505b20b2c14f831f26064cec99c83b704264a8c9389283156e34d45605271949e046c4b84b61a67a0e941d3839f064609dc55c84dd0c9e0b5c98792f3258a0b2c14f8b6124e24ad455b92a30cea4a0c41b8ad30e82204436686c90bf2153c99d837f149e02ec081805103d54a8e372857d161e4cec07d8a610ac2046c3e386bd13062be42f2926b226a485c5785283a56a193c33a88370f22204498691d92676298255bd2b515822adc3728b638d3a2d8a938c2d92605485e01c930696c30c8c08b928306be0d740908117015249c45ae898d167a2d8479a830d00922c9a5b0c64f0aca136c3f0879f0afa2d9c34f80fb0d7a1f1c07380490bca2d845939217061a06242a682f8a4e3193c2b280a909b6172441c87e90e4e1f843c8856b0cba02dc416927107d245cc00f85b916de263c5bc84bd083a44d432252838c9e02a45d1856509b61f843c88ba5016e45cc99d9300974b4cec5b54ba38cb64b7a55cc4dd04ee4b1416c82d70596454c99d930315722e943728ba314b22b2c6fec0bb157d2e8e3728117016e2afc5ba4ad18e0e1f1a55fd1d9254e4a8a26ec2d909ba0b5c962930f26762e8a26ed2c522a609dc98792c505b20b5c16584dd05b20b5c962933b261e4abc165831f05b20b5c55f8ad1047a08a40248a8d061a41047bb8199200d137626e933b2505137699d831f0152137478e8117047a2dea26ec11716f60c3459b8049255d09de98792c505b20b5c16582771aaa2c246ec80a92676454c6bc823d255e0c7c0248c73061a))) (q (q (ReplayFast.packedGroup 6 0x41c628085130cca437281bc4fb0a1203727b8cf7120e2069c0cc9036a0e341c40d090008f1f1e3c978506ba0b63d9c0d5906aa82f13ec28480dea3f714048fd51bd8a7a00dc8de925c956f00dc1ea85d5156d46ee2ad926ea1a7087425692e8a0af0f0c2de90d2a09f2fbc5e28c070cb6464a1cbc4ff23750e261c48391072e419a1c4d057072642921c2c38507220e241cb9058870b0e14827839321390e161c6838520994e36194938ca82b0f5420d54138d3e181c37786d8a82314f406e80df00760b828bfc51d22fd503ea078119024a2d52a07c9e7023a262aa06c53d09ca02bc20580dca8174f7c34e8309047a1d8e42787a105ed19ee26785690fe103fe3b183f48067196c3ea80ff0a9500c60188001006519ce33984ef0cf550263049260a30b461433d517b8cba45ec98654079b7e35646ef865d23255016060803505a2038aa01c329065e27ba8c9c5270ad20f0c3279192a803046450153ff87a213929fec539012a16129fdca3502322e829fcc0af1d754fde8e585010d3e0dcc36d53f58862158a07fc0ff08c5128e29a84a30b094fce29580a925814fc62818584a7df030c1b690daa7db25b408c8a46955b12f455653eb84024fa6185839c8a9715bc40887eb0a964f729f3c4ab0b0a13fc281847b0abe04229f2c56925754e36192832b16d54b4e2e792d2a6534ca408c811d12f94ca652d812512d12e8e2918ba2a5bf08f496f531d8de64c728a6c52322991d9e28d8766a3a30d2c9c6426984d24ca26adc1991ab5325e3618c9687bf14ac8e843bf877e0f7a416c2a510594f7e37393de908b159442253238a564c8a920c0c32481209e2bb8826a7c702fc8a353e18a7245b29efc69d06564f7632d86c8a29713448a55193a326135a9edc48b07b2118223ac4750ac510e62138438a7b3109c790532b81da4caa8bbc0ed22ed4f5e2808298a7ab14b475846f785b6198437b932ea7a7196c5b04f2da6023cb41268f06a7a34b1432b4e93a5ae1af273fc5610d79201e7338e93100e3d140b48e7ea79f06c41dd53cd863a088c1dd53cb8ac20c7c07d53c98c5602547339368a033414c80c81a71fe1414e0cc81a120a54f1e3338514a78b0d541db53c38d421af29a0d3411eed4f0611583baa77f08941dd53bd85b20eea9ddc0ef0d42158a775d05b1dd606e480e44e58a66139293fc48524fd3a4e7338e931ed6055c7e053b9817e14529dbc0f70ac54c1e11e9306869f0d3c1db53b59e2a3bec0a98f0aa7670c7c1dd53b18342405a926c6f52499211628c857e8a9f1294422436186c20a6a17ac4e107a50bce17a854f05e54ebe29c916a905320a48ec53ad9512044c4e14e41822e38ae08d896c9c4704844c34e1186920d0c6194e079c46384471581a51c0d38460cd8e109c473904705819f1c454eae08d8972940f046c08b898293ef281c19d89f6a753048453053a7824229727fac5750ae63fd29d2c17b04694e8e6698ccb19631b946684caf995632c43728cae9c9731942fd8c7a9c3f04545384e159c3e392c0a98e149c23066470853a1a73e291c0918b32a73f045408e8a888fa3149c3e847f58fea204a9cec02d27371cac3ac53998c5a08ea9cbc41500814e565c283c316fd4e4e1a18d30a723177c0c9511fa23e45a29c7cccb02362d1a2eec5dd0bd54e3619b8349192538767088e4102a63872588c0170059298e5888bb9022e298a9c5d16126f519462d486470ca14e2619b833106562d729c3c01926e5359619d8d64a70b1df41035383803205329c0c3f30b854d2e9a58984a6ff17840c9537d8b5a170a9bdc01b03aa4dca9bccbb5177a0d0c58853778aea15dc30b860ca6eb033401453738b66052a9b8c04722554dbe2478bfca6db2f8c5ef848717b94dae01687290efd4d9e0a5935b8b864d463fb8764a69f4d2c58d8a45024226129a5d34b022e046c4b5534b94e2044c4d7532f8a7e1a5a994c26104ca3e7a144c34106962ca2143c28909ee0a1a992c00d027944ae2f081bb040e44ac0c952eba5d63c6c1358f74a5d709541298efca2ef0d6c9954f898a7244ba795c5fb0d953c861ec848b08c53c0e10c83b09b833c0c7958f8904b241e26d8cdb11b5a122c6e04f039e063c841328f7a9e0709341278f029b63121c2488db0a11b11e4240808f0995410e29886551d613f5620883d29f9b1484245857e9d13214c42a87db100a1184276857e9ceb10441e84bc9a5d6378a559cab305460a9453a4ab395660abc5e4474782860d1c7ea46c78cb61b1a272c0af09c91b7618f86f326a20c7c379869f0dba463c3a3935b208639d23a3c7471f9a3a24821c31f0de64ca27e6c31f0de64cba744c31f0d3e1bcc9a591768e8f4d3c3a34e75a696013a3a3c31f1d1239d43a381ef1f9a22c40d992d7117d3f360b5815f1e791d1e18f8e8905f63f343a38f5f1e9a3ddc7bc8f3d038a4d94471820f11953f3618f82fb1d120d6445b88b91162410c19c8fcd1166083c82050439d12410c822c225117d3f3619c82ed1166083c7f747479cea056474d816f1f623f247e3803d1f8a0bb406a93670e8d39d617d8f7d1f9a420c846900d033e0bb40e288cb1172238c0a9820f20891f4624887d09ccf39d40b5815f02ea399a73ad32502e2056473a5325a64a39aa9b4cffb20423e640cc905e9ff73fec0cd81a51ea93fee7b5819f1ff5) (ReplayFast.packedGroup 6 0x1344297819106b2262411784bd07fd26264cc912506b219242919427157a0afc18f94310cb619d441b88411022201428690d7090e49c44cb80fb2526157c4a38988957b148c2b3898b16b62d3418f849521ae196c34e884b10020c8c1a087f9157a2cea4ccc52313320d645b18b7d0e0e0c7c024942728962cc45ba82cb061a515458c4b7d857e4fcc054865b0e0e0c7c02494271e6a2ce41868b7c96c708bc5ad8707063e4f2ca13944b0cb60edc35d8b4d053e0c8c3248b6293330d6474982bf024226844cc865b27e53a4e090898a95933a4ca27811715910ffe383831f28960edc07d829305220d542aa91f907fe514e30a8642959312f4117852326220d64a2994570cb61c1c18f93cb289603ec1db86bb053e157c19186490cea20dc4208811100a4f74366850d0d3a17e424392611591515e5698707063e0124a258a8f05960c3453b9455825e3e82a29caa5156a1c1c18f93cb28960d0c32d869d0d76514614f93dd0c924802a27c1171109496e37d925aa89b4cf4a25c31f23055126054864f25e13a4e383831f01f615847495447853e19d2a22c3411095510e32d811b2853159c4ba942912e151060908998a86f35444c6543182422682a04c3430a9145de53e8117164d43e610d83b69aa3046c0908a4c957b19d414f919092a71c1c86a4947894a50221edc3db128e24f405f916327c63af48a1865d2676028405789531a4a50d46eb4953815e028432e920f064602fc87e85670a462af46a88495090e50dc02f89529aa3148c2bf884b0ffe1a742e49430957b34b41538d50928f0f6c49e917712ba0c7c8a189470c9243e24a3d163228619742918abd0cea2104402850d0922251a6acc65b1ab150fe9f98d00a2ef25748bb864922860c7c87cc433283e43e405b8890a1f349f443b890912ca012455f85f721f224b2a1ecabf140550e607690fea83f048444851778a46458c0768abd2286197433a8841100a14342418495090e21dc8bb895300be0434211835f0c1d498e02f90fca287458c48d50e5863e43fa1edc3db1b46450c87292630c9250f41ed8da322864394a1c92638a46159c6c2843310524ffc6ce50e5a2860f6c6d18b8921ca19a493183db1b462e248a190e51b3a14f4219866902364a745098cf5006e46f4050914d0906121ca0a83e11b2d47ee94e91bca1cb35048728d8523f61924a0f943da8563672a0fcd4121ca4fe66c2865d283e33d28fdc5230ace47ea872c53d21ca19249fc8d9d2873193c67a50e58176197429190e5015e33d41538675106e1e4498691531ac5439629e85230ace15ac2198d9d21ca14342418495090e284c6cb803707c25052872c4cf0a7a19743fe87ff10021fac2e487f907ae135c8f7867107824392931c0af02364a748de8a12a3f712442bf88010ff2197433a917b854e33d2872cbe50b7243928a1c3db1b462e2408b8adea2131974931482989220f0c884857e8c9711f424083e109950f6e1ed8829059a03041ac918d0c962e9c5d78ba10ace2d5ca138b790d3a450c2488495172646244ce51438cb6148c06082cd229a212c050832323f60a6a325c2cd231a0d643258de31bae196c28e94271a4a35dc32780e906861a74364884f10a21e842e487f925e245fc13092908c970b348c6835901820c7c2b385230236509c8bd80a12872192c8c4943d287e377c6ba91431b6950fe29185670c9e484c26d8d691b7e32d43f0865b10224a4aa1ecd1f24263402a1cc9e91406290451a92358686196c34e864f246a1b228bdc0c123f60a628a1c3430cb61a746e0c491109520a6455831f1052354c692865d01760a9c8a18d77157e4cfc6f186dd06ba332c029917b147120a6291811b285a20a493e864922f6370295ec0af0cad45ee34f831f0de643c435e4dc193d227cc5018ab7854e45ea414d42d0a4650e46e0829f05ae20a405080af156e35466ac8ddf257a34b255bc5230cb624249608d511bfa35d2414c433105214cc9ff803701ba24244968965123602cc55f4829886619a455b9407105250eaa03d4071a5920a629185670cb6352424891930afe339c4148cda956f14f401b8ab701b9370621986691b820284057925d287a36fc9098ddea87b3524909943b9aa235d46fe8d1e9a9335246b48dfd1a01497629e9189006e1444a0a8ab7012e05fa6e0c0db24ba02544a3890909223702a1cc9e913e6280c6fe8a40a86f27a44f98a35259250d615392c2a867124450f543199ce3c0c6ba542f8c9250ae29993f8a28703bc988878301424b0c6eb4f038c9e136a1edc3db1155192e1aa8f0289c7450c8b943dd86ba1b721edd42b1121029e29784e28147136405380a30cf61fb426b842908560f741ed864d0c961662871d27d106e438aa16c31f28452af655e82b3057e336a55ecab1054e2af2a15c11712b950a6248834316c1509e18f834d05f54e3621284270ac615d457e4d37865e0ca469b5389a7124e345be542590420804458542381de44faa10c36f21bd507e8c982a71a813afe3788ebea1ff02c407d508f9eda356c7fe502d86d21a8c81650858cba196c6a2502d81de43fa807d00f205a423c17790aea01f421481182eb201d421617882ed2109507656f8b8d9712044c5094ac395862db408989f895c72e345718113142d461628e9184a837235ca0cc11d1131225e44b811d1179)) (q (ReplayFast.packedGroup 6 0x1e443cd908b1c9e412c40288370fde0c34105850d0cf200743bf8491090e16bc1df496b8cd209ec08b8b51063e2b4c11e87070092422c1868a8e830f061c44743df81de0c0a0c3d42d0e72061c56083df01762afc96743df952e24aa0c3c3db0e7209ec3348b5107b61ce418f8187017602841ef896b157e24aa1efc22f00de0acc29580bb0cba09ec2b886690df60eec172815112564c3411e87990f221e6c8458e4f2096063c41b830d0fde082c06783df21c21dfc2ce85af07d62ae24b5cd7b047a1c1c024908b061a31d239cc739022e22141ed81870e72509c08b85230ace028418f896b053e0b2c4cc865b14924b749618707156a0d0c34e8aa50236212c1488293285225ec243852f09a247e44bc4ab592d629249384aa58686046c85983b7061a08944b64a498596266414f831f045e1c1c024936306460d545248aa5152a299c5ad8a7e94931c1c32d85230d3a4f7442887f90cea1924868888293330c7c1ac8ab515a629dc5038707045e01249b18a8f06aa0c345648aa092d70c7ca2592dd0e0e046c93883bb12d6089415e896d061a42924b5c22f045625aa39cc3db0e722aec4cc8359161526664cc942715992666557869d06864f7442a871f10a21fe442787a101d226644be865b0e0e0c7c58c8a89044a17cc3608649076e0d5454d8053020613c4a2383ba933329244cc8acc94932abc34e834327ba213c3d080e90e0e0c7c0248b1915111ce61ed8187285a1ce24ccc313069a266239cc73906b2246239cc739259e1ce45be821b14922d8a5bec4e9259e2d8e2958707063e4c1432d869d02264f744f38851057e1fe489486748e731ce45b18d3306aa2dce383831f26c52d8e295831f28960a7c5b18b7d0cb61a749ee88510ff219d43248b7319b21c1c8684b7d9aae2dce1aa899896c70c8c4ccc70726c51ce611787391a66339464f8707289601241658c3f16b62f5a39cc4e9045e02d429580a10e0e0c7ca259363053e0dfc16580490e72266469447398cb61a749ee88510ff21ce433a8679019e19242dc801f21a2201c5e24999999e262463a44e989d20d0c1a58c9e89d335ec19f8cce830f061c45484e9030e0f6c8a98998968740a480181a51eb92666447899912552a5e19d80bb22e61e448719304933309ec3348999261e512c560499986760c7c05d91730f2220dc54b90e089d3061c1ed899916ca296c274931116ed13a65aa82bf0a5610cc18f83591756196c34e93f3173e2d0c19193dd10a21fe433a8649224a13a25a1c707250a2c6c5a18225076d2d0e5aa8b33061a51524ccc18707b6266455d8b4326222b325a1caaf06b22c2c18f870701d21a741a193dd109e1e8458c8a890be64a8435e4b19861a42cc17c8355149f062454d4999830e0f6c48c835922a62664560831f13320afc52792cf0cb614ac58c4a4fa60a26661ac9153063e14ac4cc8ce51a52512c52783430d3a196ca284999863e14ac15f8999168601241178c3f0e0e512c1db82cb06aa2f5c64f8b5b825e07c47b94b438cb62c661a1869d27ba21443fc8675152f19245274999809235ec63a870728960c341659455180d22966b385bd17ad222e2ba83e12295210615f93f2832316f42b483c32309061e1ed8191030e21f429185671082222c2bf88010ff22d0c870488b89222292420c0b704f619a4445915310822c6487048418cd209ec5a8822f0a4620dc4208791100a14342438707063e512c1db82e5267a0c8c2e780390a5e45cc94f8b7291170acc32e8e93111644943248a9721c1222e9f99440830f064413d852307b619a408b818713322d445ad850d0922222a5adc2a70cba20043fc86751687192418f8a4e830f09ec2918669133208bc5a18187106e1e445a8930d22a6221a5a8d30f28952d0e3348b198c924494a2641878cba19d48f78671053e0a9c53285b90072061a4ccc52313322af6286849510b526668a9865d0a461ff440089990ff24b7415393170ce92a5e420880521ae2172527c70727961aea4ccc81124e2476450349538df6197429188010ff219d48f7829f02364f044b541918a46159c1ed8191152e26645268a5306b21244530865b12a608bc9888a4f0d3a212c524c707063e0c8c1db49538a46159c52984910afe20043e487f90ffa20441ac8a610cb625a4383831f12a6293c34e9293109629241919191250a0a7c8f58a4492a70c7c383834d12a64a1432491511489266654b83db0322148c2b38abd045e227c4cc82bf163212442bf88010ff20d64383831f28964f2c16586bb0c9219d4339865b0b7a2c8258cc049045e1c1c18f944b22a60edc165835516312666291856716a21244383831f06b2454c1db8b5b13322d3255ec5230ace10cca1b8e93057e2d0c248857f10021fe41ac8abd0cea1924383831f25aa1b025a1c2bf0a4610cc4c98359092a435c5ca92251002196c5c787f90cea1924274c3d109d12c665b78b4316562c5c0c481f120052af632d9430952f0f6c0c885230ace045c4428abd26222a5c248857f10021fe4383831f06b2512c9e5829f05961aec32486750ce6196c2de8a76952f08bc5548ac50e0e0c7ca258049076e0b2c540835514d20c3454b8ac983e2419a55ed3110a46510c1ac8a0693330c8c9e948298a46159c327882883232b240c8887c93130c341ffc18920510646564889f1332) (q (ReplayFast.packedGroup 6 0x2b0e249842724d9283e2968eba887b0f0421e493f8142454a398c6a30605028e05194230632028e08a80a301fa2b0c9058d628147028c15f811313be482c67a40a3814624fc8f8869f0de203f4089941d23be4aac2c489df141e140450684830db217e4398493f8d3e1bc4793932723964b142c4850109061b642fc8cf51b3a1cc46cb40a3814603f40898ae313be196c9f98a0f0a5a477ca0e40a3a226482c0514543803e2a92051c0b50a5615c449f8d851b56028c32d869d068636749ee852d0502213c4288855090612ac3e787f91b2e19d421383d90c921f0c758854324791b86332836f0dc11f2e332836f2535028e1e18569099e03a405a852b0ae2196c051473b8f961cea37cc6f92555438e33286d8a1af12ac140505783323e82793c6f922dd3ade32e82ad0ce93a4e01c85d29c9f0cdc1978d568c9b0ca43264d5987820f0c90b8d46972b2ee40f988b0971f0cdc1998cce96a31bbc86a4af186660cbc64a4ae986ca0c02569c6ef02712b2e08a893a8847129c2114a738d3e1bbc99645518d3a15449ef4a4986de467a51bc907143704544474907803a24ea39cc03908411cc6213852b27e6193c05484f325e2118438bc7db0fc919ee33d8d61066e35ea33dc3290686369a326c32f1a6516ee6b08115159910a645285bd0652360a042d2eb1f0a41d412c8f26803b00749f0831f28460e041ed801d0e6202bc050808514360c7c33493030ae203f49598a490e722b4c14f82d7159629cc074869d27ba213c42888550ff21e5438f8a3707ca2ba468e890719b2133c28e867b01760a2c8f78679084e10a43e18103048219342dd871695d34b0c9868d4e946f4acc37d86750cf228dc2de8cfe95a70ed41dd821b06fd1cc61c083db063e286c00e80fb0ac21af42af843315a603f42f987310dba0d741d28ae9104e01b48e1804e95d310cc00e8a1b063e03ec2b086bb0cd22b9e1e88ab989ca195a398d153010a10d64b08905125637f448c408587020f6c00e8a1b15ce10cc1668ad301420c7c1dd81ef076a0d54a13918d06b203042b8944b157234746948bc519ca279c64485690cb603a434e805325262ba428e884f10a633fc2e4867b0e62442c26c843501092ba601284930b7a1d9a55cc0a115720af48528f9104a641fa573c2cd063e0eec1c0822b07b52b4e18f83bb01b603ec0498561009e06c435e4acb99ca4b0c6b947398e7234a255ccc0717fe2f5c28e8569246929ce5eb8bd101762f146038abf17a128de3278ad30176353a50dc70707020f6a4fdcbc5056233624f7c51d2471269605d911c8e734acc6ed94351aad007655c8739003925c613b822916f91fbe13b89ee8e7310cc33487ef0e7226948b687090a6a0f3450d8b0115da0f0c4fd821f04262a2c9168a9d12e22b3a50dc4331433089402749a5886619a4117911304522c045768a730bb61c241e690568e731fbc219831f22da1c2429a83cd1432286c0228739022628d450f8e4f13611ce621983cd0b1214ac95586330d821af432485610d3e1a8407d8a370142196c39c82c702264afc4d24a1b8e12025c2c44a1988660f341158229043e084c9168a190226287a50cc113146a280c4eb89c513ff0f0c4b8c18920611fbe21986690fde27fc18f916d0e122df41db85010a2e14d414f827716b60c8c1e68971160227ec576497188660f342c492ab12e21a7c35e89ab8c361b624b8c0450ae2286450d897115962b1457489ab15cd2b2e2de802516c63adc536c3c3159525c64b88d5912e9286e4c1897915e2009475b4a198ae229bc5338a6d14ee26ae2678569135527fe2198669230e444c5808aed0e122df41e6827713f729cc2ed90568fdf10cc3348b7d04ee2e3c18f916d0e122d6c29a83b7008a0f341918b5104ee0a7c3348a3713f64aac2ed87ef02262e5450f49fb8cb614ac2b887390226269426785691c9e27ec50c89ab81d21a74213855127b926964ff8d5914351ce605a87390226133c2b889a91356269421383d901d21a7433d87c0946f3a4c51b8e4f0226288a749c1131365393e1e180271d6d2e562de80271d852e3e5be8277053e10cc334918722261c245ad83cd16a22e3c32d86690bb614ac5ca8e4f20ae50fa727cd751b6a35662de8b62972b2f1c9f98c00971f19a42ed8c0b1b7e415c6ef40a38d3a0d0c9ee884f10a217240514b7d863e1c241dd4b638cb61a741a191dc96b70c4c5644b5186b24cf258cc21f009d2c2e20a85da960b129c9744ad38c9e376c6b98abf1a9d2b2607790fe9583014c54d4abd911e044c43a4ab9a546007255ac40b07a100761c080fd00392a9629580b5019d2a5e2978eb088871bcc35e443d887a15142214a4994920d0c19d8d56949335ec1a48d32940f1bcc9ae440988120f42251c4a3086127de236856293df087c1dd49ad8a064f5a4ccc097138925ee4fb8343069227ba4bccb0507862bc24b5c51d0a562c024a9c65d1ab11fbe08989b08f37044c53944fd89fa158a39cc11313591bee28e85271b6516be21384870bf63a243664187874a429200ed42d07b61ce40c3801d017616bc5039271157e4b722d7c117063e148c93e864912a62af21dfc4870a19007608b80bb04f619a45a8801d12d62afc443401d8cd209ec08b8b51045e01bc37d831f07760b940a88887054e148c05d865d0ae24c3499f823d0f32) (ReplayFast.packedGroup 6 0x210c00e81911279193638b864c89770464520419183220ab415c84bb006609cc8db870519b512ee01982730a7216140c882c3057212eca0284bf178d12ee0198273032246dc3828439857220e20c8c03304e614e42c28191114a12ec25584bf14e619d4327843889b3454c6714439866e196c2b4851d099e340466d8d170176109c1ec84390a96339c3f084d922a519d601982730f1e14e42c288a5097e12ec0c8867494e700cc139878f0a72161445284bf097606442699406907304644f446758ad21474269940712a648e433a80a11072454c2e48d49120f0f0c32641918f1e00cc13985390b0a120c45284bb0956501425f81910c9e14746808d2d1a2e2f1c1e1865b07b216f41fa91170cf1064601982730f1e14e42c288a5097e12eca0285690a3a064432d92390cea028441b883922a620442e493df0c9a0f0c6b441919b7e064460548a58f1e210c2b4851d023229044f4865b0c9e48e433a80a1106e454c40893df1405210e0198273106b1c148db47e7a7f235023c7c273275e00ca3c4d17b1a8109ce1398119120d1bee3f387788c9b14742b484d689ef13dc3028607197d13de6e8860b1995138e01d8b52886b080c6014369861208f483a86b320fd09ce139887481c3030416880e084e709cc21a42ff8c2e1ae213cc0af237909ce482803304e600dc29e801d086619a417f91bd015e09e417091890a22505425e925c84f300cc334801d04e60bfc8de80af0142241c15c80370d3e10cc13c851d0ad2193c26d85c9107219cc2dc904f06d235dc214c0ef06320c0a1b4c56909b61fa43da832906121e3c1ce816b180509e6332803304e619a400e82ff237a02bc05089070d3e012413c8d7301de0c64574427986122ffc15c8c6903fa04bc6dd87af0f1244a413c42ff920e0ae40198273003a4a7417f83690142255c28e92c10cba24621b4c01d0066241c139929d05fe0ae401b853d0cd201248a980dd24b220d486b864d01660da432e917f106e1e448b98d7686d34a7448c42ff8cd202bc41a895c84e7241401984e3015e1bec050890705720bfc1b482730c9e4b0432e8d4703222f421b4c2ff120e0ae401984e3015e1bec050801d06d215a432784db0fd217243da88390ce613dc56984290aa30c8453944f7980606446db44298c9e0ae48a888a5032210a41848c4b03fa0e721b4c2ff120e00cc27180af009236cc5ff85bd0cca19a4634914b061e04bc18c8ad30bb63e6217fc907057210cc01984e3015e0f3c37d80a1003a03f427b82732582196432e8d530dde3564116912520da0c641c990ba84e71bec6a78273009231a2139c32f0cba0ae434f830f04e635cc077831905fe19d43248b511bad0bfe42187b5073a07cc17f8369198909ce18780bb065e0ae48b9823d25be1e4c3c887890f5a09cc0cc839c89ef00cc060866505a20a62271c9070066138c2a88669086603f400e803327fe1bec27191530092241c34f8cff20e230ac6728d1d078613dc51b8bc50b7a07f46dd87b10ff21f2433c84f307ea12146928d151acf1bbc41d44f7a24a3492271c03322a60124483869f003a10cc33482b920e24ffc37d84e3146e452c32791510322312c6b381fd01d20ca46dd87ad0f621d043fc917f09ee36dc08186ef149220ec65980591b5d4546327856905721a7c5f78bd70786464c074832909ae13dc60187e10dde292441d87411772490c5fd514b857236cc6348d7317fe04bc2de81fd1b761ec43fc8673225319246eb869f0dde1b647b9861d0d71138e15c80fd0c9a435c8928d530cba02ec8c9917f09c6359a892c69f0dde4476a0983750db5435e6348d731a9e0c3496f8189198a504c6eb504f897a0f5420e47e58f221f926ddc32927d110d621a89048e530f8425394148aa30a7c1619251178910d64838875057200cc00e84330e5215444b0865b1b7619a48a984349b7702849618956906b46f42e788348aa310cc00e80330e520ae42a8865b1b7636cc8bf92c3106e0284408915327be359a6ddc0330866007439485510cb60ae48c98956946f0b4492845518572376c6dd85690c9e0f0c8c98551230a4acc6f180350b720b4492547298cd202bc8a993ff086b47ec21a403180621ca43a6455187ca15a41e1904f0b7a4612019c01d146e1544019506ba32e076275dc7f922fd1f9641b917e8aa304642a84671884a1fc22a8c0a31111110632d80e906861a745b193dd109e21443d087f90ce2098c12882f68067007451b8ebb01461104019885a88c30c64a1144398ae203a42a840338146444c90580330d3e1bc48b592c50b12140428b84830db217e45768afd1602109c1ec85690786118421c87d70bca172491886b88067028c905911315da2bf45878527084e12141ec83370066482c8898aed0a4e1f843f28b010ad20f0c88e47e5906e196c905911315da149c2198ab1057219d432487d387a24f52220c0a3088211fc4bf44d981424aea23fc7052555110605184ab0b0a13fc27d93270de2444c86b9323241610cc5768b01161e15a41e1865b066e449456780ef00920c64350915315160f3c9c680a109b21f843f288110fa61b3422085f90bca11fc0308089153a07cc8355125a416444c57690d716020f0c2b493270de22c3c99193df109e172488ec4d70c9e2ac275dc01d146e028c4b980a324162b7a571c7c907e9))))) (q (q (q (ReplayFast.packedGroup 6 0x12442b388290afe34f43fe88010176197415387910ff219e4370930d180236746af8be1006a1f9c33a83490516152c18c825707ce0fac1e78ea48fcf148c2bf87fd0f224c34153865d0dde329a394c3fb04f215ec01983e50a46338c073857119da33c466b84910ace133c90983c3017619742bf80a10ffa20043f587f907b233ac677803524a20a7c33c87e707d612b41e78eb287f7039c49a857b006609e40738ce307f620a449c43fb8a4633b467884910ace484c1e1857f0142200451b87f90f922efc2de83f51a920fea13cc57b0066338c1f293fe8067039c0198afe81cb03940814033806624fc3348ce304f21ca45698a48994f148c2bf88010ff21b848bf864921aa357a33ad0851b4219d48bf4ad3806e12f456983d5242d2b4e29e82e101c61444a0a472984f2338c29e80370a46039c060918901ba0a7c05087291b2233b46c4865b25b11ca613c8ce3006e14f406080dd0142462414f80e70e522b4c6538ca98cb64b0c49c4ca79b423664243914c95a7039c47d427981ce35146718279045a435a13ccce30cd209e22d7c5670b5d24fe07389328067039c57f80e719c600cc01b8932806700cc56947e58c9e1f94963893f1ab92b4e0738934806700cc524c0e71a8900ce2918ce301ce19a407e8ca9149224cc836803294931bbc34f8665253a2b4c52486d91ace17e46534ca98dde148c34f8ce301ce19a4654827b05c2036c6b894130db217e43028ca70a7a12f48c485110842106c9af910d0d7132a62918ce301ce19a407e8ddb1952360469c84610065360637785230d3e338c07386690cca2b4c52486d91ace17e4653853d237e02846c085670a46121c8a6857f19021ff402c93089b03039c49b4ca78ace329c8278d8099531bbc2b3869f1a7a19945698a490db2359c65485f91b26413e02c84872662200c2bf4ddb99c619a429980af237d370e34e8ebe9ae314049234d49803e13cc6a480da9acf1a7c6b34d65869632aa6a6c7a105f135161ed8d8c90771bbc34f83df10751c5e38b8d651a89338e0738d711a9a482c0258ce29ae3039c6b7c11711113536073804b15ff00746c54ab781424962551c3c315fd039e2308ab701ce2a8c6b88dc3023a00746a68f8912b935366b78dc51b9a35b429c80e9281650146a64dc3823a2adc07393af009636ee00e8dc49ae3047400e8ab701ce34347c48d2495cb14e4a024ab781ce047408a801d00962bd2199c32f0665039e90580e7057236ea073c4611b8604746b88ae507ca482c0258ab701cd370e08e8aa31ae2482ca0285331b8600748274dc3954608b46b88a3705a21bbc07c83889b6b34449098d22956f00749ff8ab71ad535c69058d70958f1eac3b240e781ce342a551caa3158e370c08e8db51f1200745fb4dc39546482c08e8db5803a012c5fa4b63803a2fd2551c4611b862a8c563811d05862b942de8527003a376c5b18db51f1235b26edc11d003a376c7c48dcc9bb704744b04d6f86520cdc00e8d6e9b87482c55182c315ca16f456385271bb60474894865b066e3afc2a3920b0a4e0f948a9801d236602840258dc32472193c6855129803a012c6e44ddb958e482c55182c315ca16f429383e5023a19ec00e91b32252452c5b18ddb1a52193c1848ab4a297482c6da5129a4160b0c0fe804918ea2d8c61f4ebf8cb64772551cac7023a00749d7804b15452b1e6b8857b022a2b1c00e804b14d52b1e08a8ae507ca19a46b8920b0bb615ec2de82c3003a012402582e715562a0c0978f8a94db29b45634ae59d7e2b94889920b1f1215ec00e8daca1af00dc2e78182a0db470429e8037155a2d4c03647e58cba1f94986504f9b6a047400e8dbb009637246e1865b27be45e48bf4ebf823a007475f4ab79b86352c39cc51d0c9e2ada019c4bd224a144c39c80329d7f012c4a54dbb823a00740258d0a9b6b012c6b54d37866e34da572cd71222615ec08a801d00962b926d9c64f0cb648049ef4dafa2d6140475f4d7382ba4e1a6b8c11d003a04540258af2955b08b45564d598dde1a7c8d24d4f80c2182440e4d49853e19e26a3c4ab0b09350605d8345233533ae6758bbf1802335a68bc0cf2372471a671c01d1b191ce628785010b9e1ce266dcd69091635c2339c2bd0ce5300629391d297ff113c1e74bc7896a0a02199c33319212d46259858490432084a1289b08c9b0f0c3268849890a2122339c5bd0ce52ba62828562957f46dc1714ab5a22219ca551c11d129529ce6d685bd17ed28d622584e4908712742c248398a7216123c7c7ab0eb51b8629192b68c6b181c370427395da2bf4246897e83230ab415c82c5154500ce1709188803b10cc00e803304e614e42c280e7032213940578ab501ba02cc06093af22a6250c4908911157e23ea0c8c0e7032209cc0198539003a477c6ce40e7832200cc1398433108618d49d780e727fe1184a1d8dde81cf00cc13985390c6a4ebc8db91130f1e02bc91d915301ce20e4452c11910cd20e608c886910f6500ca05886a8f1f09cc889819110861e3a31ac03304e610cc29c883927fe210c0c880fd0c6a50149fd4635806609cc219883927fe210c0c88669236e14e42c286351a3e30046da85bd023228d40248c6b012e07f40978f6a907300cc0608843032209cc29c8585222650343c7c11914691c5e1a493928ceb33e41538d448323) (ReplayFast.packedGroup 6 0x2f2e5e58dab0dca368a5e5c6e70dd6378a5cacb1b180a2f445e2933f17ad27ee9cd82488fbb2e540fb81fd18351de6898873f27061654123477582863fa23b9c0bf1d79077637181dc85634c8446f41dda41e458c1ad835f259607741d283a1045608943b982b10eea1de43728cdf191e050c5e5477999b232240a18bc485630ac437289fa8563337c1588bca8eeb3f4c7d9819f1e7d1dce61586e5186107761af92cb06b60c8c028916327c646f42fc81dd1a52337c647865d20fa1dcc0ed87790eea15f43ee87951f7e11c48f08d1b0cde119c27a828c8ee733a42fc805102862f2c08383bb060e0c74618818903b23fc43b9827d0f420bca83ec35b06be323c8dc81431796041c1dd831d186207d483e51b986b60d7c64793e323820eec18e8c31237207d45e5907da0fa27b28e0c35b06be041c1cf8bcb25fe46e20eec65b0dca339466c8c890d3a1b3c4299195238207740c48c2b23bb0c7497f51c182862f1408393b2a37b0d7c1ad832322c64f8c9d9829f020e0e7c8de86e5120946f696580511a52337c5e58ce9191e148c32e8143237217cc360863f0c8219242dc8677106e1dc43c887d5050e46f40fc89ed00be12dc25e8d1b1a224f6468251bd9f7a0bbc0eb51b9991e33a46188189214707c47d7507d806a05fa21dc3c30875366607480bb0676040a6c9c69f0dde04da49fc59b0b624e023dcc59f0f6e1d761e286958f721d7a088c4750221135e26b8f812112097c83e44d789ae3e7c12690a289af092c1298f8e87830c7c37191b71a720b6c1dd83b50646305434a82252306086c9448649238246e48de91490d7a45341f28d93267602fc87e804f0d3619640348d9924a617e41e0875d09ae24ac48c88ef23d6235a26bc0a10cb21b8c26b91f10d9e213c2e48d81122e24a48f588ec8ebb243448189050d9e1d7449f51c18d3e1bdc3168442a2930c7c16d83bb043608941da91b9229a47024f9c30d0312401a34ac9f3063e1b8c16d83b5077614fc8db91ef24fa3b0434a8693229235c490b85d1006e06c411a91dd06b6487a90cc11b1389485e29f82db0bae084c0bd9245238147768ee8c70a3df0c7c37182db076a0eec8db921706b20d7c1a9835d12ba22ac8f788d90446486290bc9f30d560c7c37182db076a0eec29f91b7242e25741ef921f017e0d6c07181b101264e9290fc2db076a0eec45591c10432486290bc9f30d560c7c1ef86e3236e257416d831f076a0eec90b835b043222ac90cc11b10ed485e16d86e323ae27cc18f83bb23de06c446c49f3863e1b8c16d83bb229a27cc107821f182a246c48488f1125a22fc900c2a3028647ee11e8fc493e71b8c18f82db0d7a0ed48a6869f236e23644f9916306b647ba8f8c91f11ea24348f58930a3df246c49688f1121247ae0c4830d047a401a4f9c6e305b60ed41dd91c106aa086410982db13e647766bb8c031a4a354c8e2c12f260d27ce8e391c5023627a44f989b123a70c3411e812f1eed47168e28b1ca38f2de408d8a02a38b2d5c5b3812f061a0a8c7c251c1982a0dfa8dec31f05b60ed41dd853f182e086c8dc914d182a0dfc05f90fd1aba038a8dcc31f05b6460c8d9c5f1009d11963ea881108c91bf637e92c495a30b348c64749a41e1e341cf874889af14043318661119e172c2a786930782192446488dd0dd2233432a83d511aa3664568910325e6159428c84d70bf21824465805103de08ac3f088c5067222c43b8919b8286076a8cbc6050d3e49328c8c06508f9461629f8694a2f7006c0df814a9f173d847c5815f1e7d3bf677e825d1f1d45ce076810c9a871a7c37886ba83230e040c88d42a2a3197c146514d8d420c6435e514b8cbe1ba44254af98d3e1ae24bcc97915f144a61c086e70065350632e82b11a81435e98782e288cb119c23284f32441421602f93e6a0db1444084504f859a46227f5c6cd22ea11a27d2c2531f7130661f883c4982f0b649e049ab80de26ac6d14c1585b603043318298982714ac60a920b136a477c8d787050a5a304c9558c190786008c60b85690ec11bd633086f524a93c0e08b8a789d73193c6a44eb386be1b726edc0c10cc6368616a82989b3312c42e585f10c79364e37f87e29b234cf41714d898de24fda69bcd3727112b4618a8ad09b031464976493f8a3224fa6afc51b27c9357604380409a9f025c9e443e98a520fa23a2c48d0e8934d62428d349a9b197c90c4d498a3a4b1a6a2c51b243d1d8624287609a7b13fc9114d3b94261ba45204d39815e139a574c60515d134c6303924c95a31a845684cef8dea19848e286910b9a0b7a675c2af1061338e88181e30ce92efe28c8bbe95d315d4217849f15d246b2398c0ef06321cc251bc523146d2aae15c82c51555329e1eb926a97c30cfc6984bbf8c924bb24d5cbbf1b0918be31789aa977f125c509436185a20d8257fc5f109621152569d0e122122a9a524c64f221128de2b28f02927f159426b4829885e4a2a3f3c42f128d1f96217928c8e53114422684788cf31ee440a4675885e126c930459186aa0b2c93d44dd845613722a5c18903b10fee1f08d4e87d7193c42285910ce50f9e75c8fa502ae3faa13ccd4d109d00ce025803301ce09e46c5920b1b1909e600e803381ce148c13c83fb0e5200cc69d8d890cba0a9c3f240338e520fec13c857b00660f942918ce301ce)) (q (ReplayFast.packedGroup 6 0x242c46f88f711f22424463853f0cc21bd41f18189116a14540a18e169907483c1af88fa907b4fbc47b890d229623ea3e8c12513d1136699d84d911f5151e3728523091620f479087d50fb61ff4429857f0a8e4f7226cd3a50a96488405f90fd00a2483c19184d925ba4fbc1b3805d28221f449e98d288fa34f943e893ab27d24f6c245883d1e421f6c429812527be277241ec5230cb615342a2884a8fa34f9468a8d2713ce33fc66c8ce5091a0f6415691d910a6215c3ed87b508c64fac2138c2b009a342a26cd3a50a96488405f90fd00a2483c19187d127ca20f4688804b09b234546938c8919fe342c32d88038bf60f642138fea89b3483c19192210a964f949ff8c87017e43f4028851909b2346468788031a0513662b285190a9602fc87e8051241e0c8c32d8c831a0e33f4248884b0d3a1362641ccfb190a320c401c48727b2200c2864cfb9f9a4e2c67d4c879a12348468e8d13190e196c2d74d118a9602fc682c06921f920f62a580bf107a43f23e8d3b30fa2152c05f90fd01da20f4682812513c2012c0439037279120f68d480688fa3483c3e8837112191f469d9854b017e43f403480ed017e43f49d2854b0096021c41e90372792346c6978d110fa2348a9e4c5790d3e4fd29d2d3b3279202fc87e93f325ba01749d289eca7e702fc87e854b00d24fb605f853f01ba4f5e04390fca7931cf490786c327924f5a9f4c12513c94f2647d93b3017e43f402e93c8a7674884482454ba44224149d9854b0dd21b9448583c111f54f5e8a9933b06ed152e9eb93b3017e43f402f806300a2483c191886711be23dc09288fb27c623e48ec885310aa465440293e71206211424b8495010623f447f8675009a17e42a588c6a7cf02bc2998748a7af02fc87e805f24424f5c9e48904a7cb1ba43738d26a7b704944f053d7a41e0d5c47d53d5817e3af448653d3824a27b29e4c12510cd4f0629e829f0552038c01d88b4a76702fc87e805f2442483c486890510ce0d7c09288faa75704944f54e65817e43f429f8e6501ba0b746ae53a5824a33e291dd1b70a7203b4057923aa44314e48ef89089f9b3f342fd87fd0faa204491093da8893134432a90430d7211241e8539b8fc21f5442452298cc248a29c9c6e325894e36246921aa7171ba419a85aea71303e450752618ace121c930533d8dc646da994c3410bf61a7436753238a7610821a5c34b067e0d04590434b962a0d2c5ec53218dca300a60cc59f18314c662ca814c9da3055476851458b6617840e49144a62f44c4893911b0b26459a988c17b080e175a987c1790bad4c268108fe1038e3bba7a1d3091e8605941f3530982e20f9a983c14b26a21702275c3350bf61b9c32d84eaa60b0f2c22a5303a19e40a40e48fe693df0ae432d86e70c9e27ba885c03b2215466e0fc919aa5db193c15f89eea5d703740bb80dea5d315a44f752e19abe1f843f487d50f6a118c080839ca22f445c8d552df817e04225b3cb5716f208f45b34821803a36a20ffc821119a2f940ff8a12a5bb0dcc9074b5d93220074505433386664b745ae832716794b76192832d167d00ae3df872d0055326e07688a294e729cc6e5433386520cca649c0ed00cd101620283e29683326c5a0833b19254b6606080bf06e94b562358430983f196c8bf4c1d8c7608da60dc5fb18c527de08289f6906b306c60e883518271c149524835983a20d43858c1e906b307441a8c1314f120d641a8c1ca58f02240844d5ba58e41846ad8ff2a58f3d8c7cd819d1ea14b061578021019d4afe8528fa102aa3f9a0b6c0a1267505860b681611e81095e12b84d6a57709b47ba52b7a56e09441338f76a56f3e1412d9074a567124c6a2c3c31a894a862e58806a4df00dc069926ea51b0354946529b801a4e0c8b0813ca51b05dc046803ca51707042ff5165859a4592913c1b7051943e61ec92268c5f0d6c87c44438d3e18bc22152858e224a9293dc31d24e317cc11281b2a4db083c1dd526b81da43923b1c23d0ec64762930c5fb084e3a24795525d89e611a2929c4830b1145ae076857322d61bc427d85010a0647ac87e511987b2109c88c524d83be0794321524b8186436a921c6a101de490a923c70321163e8412682db2149490e8af914ca47b43347d09239834240a218bc6a1062e1af28a0c0c30215370e1a08dc29f3f025c0f1847100d13e068a091668dbf198436f4f33886e0fbc1e24dd5832e17da201c6390806176a66fcd971ba21ba46ea4bcb9796337a791d38b027d06be0d793989e0f3c1c91c8f3304da094c7914f079e0e09547cf825d1eed095612a826f1f013c1e77d8eff04ae3c1a799d2391e3a096c799523984e209ac12c9088a46b0a4c340817d05c20a4c340835d0ccd48c601e920f00cd104e34784130bb527ee00789fb005948962d0813e9acf055409f47658eca1dbc8a2483b90760c646b352238e224aaa90fc35b2631485e29a916c88771f3c21d51f1815e4c428f7c39f05c547ae34f84750db147869f68f2f823e04544c34f259e4a099412c907e9e4b3cbc1268f24a383055c0b48fc2a37b503c5a789df023633ca8dccaaf12de0494553507d919a047c09189c29fd3280497089e69f7f4ca452893ab15b93ece7d98fbf1e1209547c14fbf84d6094c7924fb39f423cd412c908a99d33abc1f890ba99bf36a46f086e91bcd) (ReplayFast.packedGroup 6 0x12c62b4ce18dc6344c4668d1b151a46dc6708c730d3e04dc6764d1b86ca344c06382e69a270b345468d1b18e6045c6894d1b859a346c8c38c769a37346c5464d238226271a690d16f138d34768b78c4c9a37271c0898d13a2c62cda687cd0f151933ee8db91e0991f1b8c8b7436586ca33ec68982cb05a6233464790df1a361b9c9258b389a37492c59b4c8f86ca33ec68982cb05a20b4c4668c8f21be04545474c8f919a1b9c6474d139a264cf467d4d19864a39f2689cd13241a33ea197c65f01760cbc184869d1a2b08f48be4d1399f61b8c9628d9099fb31dc3738c7899f7235c67d83650dc61a7c36d8665231e33f446686eb05c6483c6764cfb99fa233467082dd19f621fa67ec3650dc60b6436e8c2104564c4a646ca8d0dca2a3a1b2c6e319fa0d9416b8c87191a344668388da9a1f04844e34d0791ae1b9446e4c8d86be320e43f8899022e235a610cc7718e21b9463c4abf98e2045c59a43659a0e33f43718abf1a0e233467e8c830dc60b441498d0f0dce21fc96288cd06ca31bc1b8811516610d96466858909060d940548115184231e425f8c8c98430dc44268b350bf218148d784b3165e2cac22d8b2c86cb0c8c6188c2d06ca0dc442691af1ce2308459285f91846309c07480b521f1343e46686e3185e2a349c98c6d0152344463d8c77235e313c68785889a230dc46404d0f98ee12a42598c6518b617ec22d4d0999022a32683ccfd1a07233446b8cff8dd6236a67ec2dd10fe0b643bd88cd19f7048c46b4c85990a122c8f24c859896121c6224c83990a1dec6414cf198b212a46294c83990a0b6416e88cd19e2235c46686e9190633e60918a8e9907493c3038a8b022e320a678c835024629e2642c8c5190a33c467c88cd0dd6235a67cc2d706b60d7446b86e5151e33de08b8b3899e331cc67888cd05ae0d6c9734cf198e633841b98ced823a2cda670cce118f61bac63a4ce18dce1ba46394cd7823e271a646c11f139132163718c87119a32143738c8d166e46dc647c115151932361b691b505c5321e9628276990b0e0499e82e306da0dbc54781151671320e59a837318f1320608a8b36983b005c1f8802d266a171a481c61d0bed24068c8806a91ff32b466586eb0dd233449278cd28813113c20448fd8fee171a2ffc5b10bfd1cbe2d685c3102644c40e487b68bff170c9a8911a80b716cc22f805b0bfe1eac39745a3a2b6013a015c017001e168c1f78f3300ea00aa41ec04f088e4eda3ebc1650fad1ece0498d5d03c61ecc404c675009d1f5e2d883f10b464d6c3db40138026455a3e8c0d300791ece0ef92308ee305642d8801b26cd1bee0bc868905cd16fe0da80971839167631685f68a9716c498345478b3a19b42df41af875605e40d74521806a0a0a18bc5f3062d0d86060836089b34ffc1e7448d8a76198c1699278878f16ac1e392770491119632a90fe88b74e6c6af430ba4821584917428580ba4822141c53f0a8d077691081d71209076e1ec848d08cd075e29088fd03ba4b7446f81dd25ba47fc206846503b61f442b584d9015e152c05f90fd00a2483c19188fb120601a447c88f7099e14649e08049118e07cc0c4830b073a1eb43d887b30ee21e7c40281d703b20bcc422845b050a0a0c3f641dd83ba2432232c1dd27a9076e0ee80bf03b63af464141db89b202bc48181dd0a42483c28c8565121a23ec37584650bf21b5c05f92dd23fe136405090fd00a2483c191890b11fa237c48488f70dea481445a864903ee050c26d86fb03b511960ee890d0dd6493c48541dd8a9602fc87e920f08ca077403788fb05630d6c03441dd88ca148491080bf21fa483c404851910ce23ec47e9189006e0ac49f1829f05b6041c1d288f9121622d40ee8e671b8511963e88465090e123c433804b11fd15362a6925c88cb1ba43e880bf21fa01449078809108a1ff423285fb0fae237a404c4d9015e240a3ebc38106460d9c2b285190d8620f434e88f88fa3152c48045218a961484480454785ba038a290c0bf21fa014490783230a421f4437485470fae23ec907835b078232323ebc5210fa21ba440486e309160f6426c80a1017e43f402885fb1902119c34d869d0fae17246c0864921aa1aec18f8ce08fa31f444864c83a44202fc87e83c103ba34ba640c8090a42122c1ec84d9014202fc87e8051241e0c8c37485470bf6119c3eb87db0b92214c6c086cf0c92196432f8c8119ee458c66e4c818dc60f048c282d519ad202629087d109b202bc05f90fd00a2483c1918d230dd2151c67883c11a41148624584d9015e148442289028a431f4405f90fd00a2483c19187fd0faa2044790854d0a423cac4864521a41e02fc87e84d9014202bc3e8880900a21ff43ea8f210a8a153424585210646237c1c0883c901301443fe87d51e4215142a6848b0ffe1724408852106462024640835b107920267958809177e348a640c5450a9a320464791631096197c63e48099e5633e46da8d2d063e1c1c8ed47d18916136405780a1241e0d7c3e8880919e2211490987ff19da17246c086491ab233d2404c7d125ba47fc206848b09b202bc05f90fd00a2483c1918c830092237c47b88f91206231c422830b03e606243fe88090ee21e7c3da81d705e609f41ce4c83a5ba34423e8c3e519061bac64280490aa21f42642c40d23fe4b742a580bf0af2))) (q (q (ReplayFast.packedGroup 6 0x50c15187471e7e3f141d082531fa5308605b8cea9333086c1ad83b882db05b446b482d8f2243aa0b6c16d119a0e643748cf882db0c7c0b64737868e0cf4608416d99ee070c37183bb02da1cdc5458c2d054a508c620823d0afa04844cc90788e6f31c40b6c16d03861b8c1da83bb19ee0e648c1822b04364a244588655105a31d45448c2b138620d463480b7055e008439b8830905b1924458882d14f229ec4b681430546046c523835123f629fa416c82d024226d2416c0b7116220b401089c910e626dc67580a919061e4a416c8b1016e04844e48873136e33ac39bd28f105905b60e186e3077633dc1cc8c210e6e460c681822b116202dc10d8c75185631cc4e188350a5633fc0108ceb16661e640c7816d246d340e09089c90dca271a67bccf71a06246c53e831f0386460c09089b899ef340c67b81c31a2e291c59a944b1c45345e0e183570529340e67b8c3522c62cca67bccf711ad33fe11793ac99ef33dc08b8a8a99ef0c7c0e191831c812a967208e23148d1cc608d89b687330e6446687310782340a398c8d7073223341a98eb307ba0d640e186e30e622c8c5928b271652291c11e82a5063e15f409083bb20f2261c0488cf71dc51cc646b8399119a0f7455287311e052a961ac8aa48e630e6446688d706a6070c371831f0776045c08d8a7f12da08a453d920111610e6646c88d719fe1cc40e1941b0732364c856857d073641e4313903e99ff235c9278cfe9a0723646818eb311ae070ca2588991a0f046c4304ae38fb219b45714cf7a00a071c7e24c19801e3062670cfd702d63eea646c1611cf5320e2e48d8098bf08f41519078989347844664ba59f7a3b840e38ff28ec30f0c3b0476798562e9453d46a182861d9a1b2cfaf1f7a0bbc7dc42ff89a2156c87f41c38386312437183650d42236492786611ce20b5416d869f11620bfc2148661282623348c7837525b243f446288c9215a01a40fb81431f723cf40468e9a85ff1a2417f4c498dc6070c350877b0d3e3124167813727422332624c36503861a8416f8e910ef6320a611c87f181b045c44c4ba5822e2c9255fce451c12056470c46a18dc61a848aa81c28d431a8446688d70e4f1ba446e46a183860b6c16788d70d421c9c8bb4aa5822e29f2393c6a111ae070c16782db053e1c9c5528a8f0e76291c53d896d0cbe0d24545822f285a2dcc53f837f0d3a08f414587990f2a1c7c4288d990d9e01442fc81ea954b235c3508cf711ae1a8439381c3059e0d9414f86e30cbe2a9405b85251162045c55f8b25130e086c1a78b7316520c8c11e828b0f32063c5d29237003e009c9508b2a974b028405484e716612a9608b8abf130e2dcca16837e8e4f04840e182db0236291a350c8d703860b6c35088dd10fe04840e182cf119214940e183651162197c05b8aa50f321e540c7872710a226d44db89c506024cec4dd80a1265248dc4e0801f23d214ec2e5929e954b197c14f8831181a0c04608833d21d11c9e1b281c311b208bc29282cf1162063c46288c706024cec0a190ad01423cf47dc8169246d1a861ad81c30dc61a84995931304362712350c2db024221fa180c6a106a203c418a83008387070c39388d6869f0c541a741c383861c9c68841c398922a942dc836511621b7475983a518be070c8e48c2302362a2c4e28037100d070e55288db06ca22c42de88cf18be312436e83a51d66070c1ee88c50dc60d9455285b911622e9446488d300da050c02c8ed302d63b1a62fcc491d662262624c1c306ca0b82552c1c306ca0b843938aa51a2131168a9933b06fd2a960e188c9154a1c9c75988c506ca22c414f889911ae236c291865d1a8249f43c8864925f130c6068851498471c9c55f4aa58e4e0f74688476786723f221a7c21b069d1cee53e80bb148d1cde6468a888e4f1b8c0e18365236e0b9233bc8b11516316401386768e472cac59785bd222919de1e18eb5012a01122a1c3c31d69070e6949163059a0d6467081c30af6323408b8d2e83871c9c69482cd19c20d9445886e3038629ec5408a890b7a4b145458a8722de4a14327896d150646c42b492b283871c9c694916306b233841b288b10dc614ac0e18c23185630c459285bd004e4b142c4865b016a30a42418c2d099e45bc23f8113222a27020e1cce10dc634a418f83590386028407d85610d764f4468341c39a52458c166835919c2150c0e18c211a5e2dcc9d6454399c214ac3938d2922c60d641b288b1053e1b8c2c487370906193c2a18571016a19dc62885bd004e0fa439d8aa48cef02d42b8829f0dc6196c1f48d1d022626f22a1c52b0ced070e670852b0e4e34a48b1835906ca22c414f86e3074a070c2c484830e6e193c2a1867796722cac32d85bd004e1c8c33b454386ca22c4371854318a216f401381130ece272498d8c5c8a8702d42b8864f06ca22c414f86e30cb6150c1f48c45254a313239bc6e30b12120c962852b06ca22c414f8c49166216f401380b518d6345c23f8c5e838734a41aa8835069a0e94191872722c60d64670836511620a7c6258d2f18ea30fc01380b50cb603a434e8aa50e6e1d0440881030d9e070c0ea81cf1f5d1c9e694835919c21b8c2c38d068a8714ac327856925e247d43f48e670e4e150a697cb390dca2cca694c36505ce338446686eb0dc646dc46b4d1b884e33b2689c84919db) (ReplayFast.packedGroup 6 0xa243bd91e1119a1c2456487092396145c27d85890ef6070c2b98443151a291c53e873b0cba064424e9243150a29fc02a87448887162424191cb0a2e4b140e183e502da008c0898443166e2cc4593865d099e02dc59a9223254a1c8c1e78b2d11620f0c64390a685130a2446e86f10d3e04dc1ac88cd097205b42758f2701ce2cd2275c28911ba4ebc378869f026e0d6462444b989d647fc25c44eb89720d649d788cd0ef6342225cc77b18f50a261448ac30ec212e45e388cd0e1213aa5e3cac309721d8407e91e10ef644a454644b989721dec3b08113022a2334384831f26362f1c4e344b98ef61d842bd8113022a12e446682190e120c7c9e24a8182da2a023b0cac327de070c3bd8a470a5230b42968b3118861c14905847f254a2b245978b2d004615a43b04c43a7de2cd2616d3ef23be2cd260dc15520a12b0e29c91df11b12a0663b801d18b10b0e2b18447009d0a2614482c30ef6236a161c2c3119a1c249f09163148e13ae0c892a515150b0e2bd883515021c141618a8b070208dc32d857b106a05b441c81c307ca149c61689c5057207ec2758457093a33c49ff919318d513ae33486c31836184c631905509d60b448e442c38cd2444c0e1852715162b9441c88b1239212ac16184eb18c52a068db8a8124162a2a540d1b70af620d419a896d1516200e8db865b02da46bc540847f254a2a14541805710050a26144877b158632041c08ac302da310c0198c4fa4162cd2621cac31e5d0a26561857b051220d2564c57b130e12e495289c48513233438480c70d8605b40e1877b258a162418f8ac90512313c59b8c4318da30bc34e80a918a21b2c63b92231c95314642785c91abe323a627d2c5178e196c0b68b2516622ca415f8c1f22f24a4a5e3c65b0b124b140e1856f0af605b405a8113003a313c0508c51178e21cc98d8c5498a326dc98d8c24989f05b407d85610d7a11447d98c24978f193c15f83e895872f1c5614c378cc617341698696978f15ec41a833506c6070c3bd811f178e1c14905847f254a271c4dd89c1137e196c34e8d34978f1dec0e1833502da310463b89c50d3a4f7c32d82c5210a21446318c2d0ff234d460f8c59178e31aa561d1631199266695387d9816e08f473147c98c9e19741538d488e4f02a432783e88cef00ec141458383c608da0e1c461038512e60b689bf003a271a0e1c1c327c2233c0e18583275e12e22c1d1af0ef631da25cc8cd119e070c25c91af02da31046358c7927be21443fc92210572307a25cc8cf226e070c2bd816d050212e462c801d247633e21fbc05d06ed070e1fb8c4d1502070c466811f241626f2233c1e303c245ca1fcd16126490fde0e191af119a2a2c889811f1389070e90b88ce832315ec0b68a830e1e0074546416d82da160c0c886e7119a33ec0e184b3230e013a0e1c16d03861b8c2c38c4c832305b40e181910dc6161c62841c382da1b8c0e181910b120fdc63384a918f10fde0b686e30b061b9c46683f908ce160c37388cd07f2070c0b686e30b12318c24e804e8387160c0c8816d0af6070c37191b70cee0fdc5618a8f0dce196c4668cfb15160c7c5be83b5043618cc19188350d7a1a6c69a467782da1b8c92943f782da1b8c1fb8727119a0fe44e28467a54a013a1fcc6e302da472c281850109f6162496291b707ca160c3348573038645bc98d8c6b16fa25c41e68403239219da1fbc11302da1b8c962802307b215b42c185270cd2064423387d90fb61f2442991ab07f20fdc458866b186e26646358cfd099e23343f69163016e246a4ccc16d0dc64b142c18191038626641e18c6f0dce23341158b7c933305b437192a52396140c86d832301da13ec22b81910ae6266462e86cf0d364fd261bc16d0dc64b145988b3507864a94596446787b2160c0c8816d0af6070c2338b390dce233459a8b7d250a086c59688350bf62122233c6e302da472c28185830cd206442bd90db21fa01442318467084e2664627883506b630da627c457183631e24ccc583032205b42bd81c30dc64a9462e86e70bf623344cc8834986f33f44664ac382da33fc5418cfb09662a2a393c5830cd206440b686e719fa482c4e44583958605b437191b50e4e05b43718a8d0b0631dc8b78cd68b071c9c63b872702da1b8c2c18c4f1a4205b42bd86e303862b0c4668999106a1c9c9428c5b032231ec2498d030a06451c621869d22c64aac61b8d4d18c92b0e393816d0dc62cdc56192c518d92b0e5618c76991f316c25a8d229587323c4e38119191e271c0b686e3119a46dc8e58a8d0b06488c2c48517250a313c632848318b6008c1ec8ac307864732647cc8f02d934463f587e1120d1d163a28d989a0749d40b64cffa67a05b267dc16d0dc61622221cb37252e291a0c8c16d032223341ee869f0dc6472c18f85010b121af4221884d0bee1274308419182da1c9c37191b719f6472c889916f0a0236bc4268cff284207840c881c30ba606040e191c90736414267fd32722de184267dc16d0dc61a7c2b98cfb239645ac07684fb0ac6111c2c44cfb82da1b8c67d4cf9966a46bc5954727a41a05b207fc51b078612141ec80fe8d274a1c4df849113790e662e5869282db05b467c88d707320f0439388cc8d2714fc997850f0d26106432a83d499f30e646884cf780de013a641c415099530ae2fd84688e8f)) (q (ReplayFast.packedGroup 6 0x30462bc85630a12042a607d0e7160d2f1e2d29324977f273460440cb81960b22564c50f26452b0e28e84cf0ada0f646884aad8a022132550c63125291fae32e80b70fd52a762fd83350d992a4e915851321d92a0e32d8a8290970cf44254a838a461a7437294449503050c85149db8dca49824e7d01f1ff206947a949cda642302a4e5c1890bf640ea4ccc30d1ab5241e02e92de91a701749244835890a4462402c0c3021d1c8e391930104a2096c77e43f7a1b60fdc87e426389ae098c95d92b684c7135c13192b690073b4476c47c59eea40fc0cc90048f8302dc93291d88ec30dc48c7474581de0de2391d3011e5a093c12c8f8e8e2315642a985148c07333c1938d7a8c0318042c986028b5f0ca46bf428f851e0d6c478452581422efa27cc77b19a113b6747848b80ee39821fad2c521fd0a3e147871107ea0d6c8e592230a063412147c3f506a20d6c1af848b051e273c64f8ca3194a13b409093e7152913b61ad8351194632741ad835106ae324499d80a10f9231fa147c48b051e4f9c1fa8707063e4b5c275c6570d810a3e18f848b06b60a3c4774297a5ae18fa147c70707ea0d5c1ad832309da1a74275828f153e2a4429186e527ba08f4428908b0ff20c34884829714f10a3e09089cb13b21b9414744eb89d62a4a276c3f506b60d7c27689da8917122c27c835106b6238a27cc4f9063e1c3416d83bb044a0d5c1ad852518fa303c1e0830d248d149638682db03ba0f0411e908b1f06097c83f44f986b622041ad83f502422192276c12115410a5e2f9829689d704844e6448b86b623ba1fac48b09d60d5c1ad835f07ea32642928ccf016e1974295908522da1c2466185350a5a4c6c2b68cb7199213b465e43f589d60d6c1fa88ee89db12141ec84cf0ad20f0c3e087cf220d0fd627686e326364c7c96290850ade122c1ab835b0ef645b490585170b12120c48d8cd11982331c65a8cbb016e197c26783d907861f043f585c90f8a241c33683f489db13ac1a8835b09da327c9058ca089db122c275835706b60c8c2768c95051e3222276d18709160d5c1ad832312360a3c645448b89d6122c1ad8a9b24162a72275c48b06b62204276835b09d60c7c2d78107230623c2275c35f06b623d41ad835109da13ac191828f11c513ae18f86e309da0d6c1af84eb077613e439187610e8a32c23b0c35b06be33543a2c2d90b5d1c8e3728cd289f31b8c1ad835f0e4613e437288f48e4716bc27644eb89da08a411184ea89db0d5c1ad88e089171c8c1a8835706b60d7c47a88e111c6237c24588f30a3a13b2245c35b11be0d44471835711c202fc1eb82db0a7e22cc2458c5f01c6023c87e44ed89da47648bc8a488e77057c7f3472386b64f9c47645af809213aa292ccd50ef6333a245c0bf23120d6c28693e1091632cc65f8521890a012c65c448b817e0d6c8c4850d11ce122c475450d817e498a27ccc1711e513ce736815d1e8113ae1a8835b08c622cc47184eb23a6237a276c6e511de482c47844eb873e471446f44b9825e3dd2234c15702d20d92231ceb305110f5e05f8520877f064446b428980960a22158c33d051f197c4cc91d88513237414482b107ae11a40c888d702da03f403784b909d6234c4688567047a476442a880510a61f6c4288795067a197c2438427077e3a2427884ed21d60a2c1478463024e0a8c9bd87190e9913ae0eb8a7a897305b48ec8855100a21443ca833d0cbe14943ec8c27077e3092234c46111950f5e158846100be45cc19188dd1196498c05f887f02da476442887950cbe1f6446342b1919211842bc819102da0a14061916321fa436c93188cd00a20c8c46e82b118e2315c61f883518e6318437f869d0bf6198c68d8f2b10a61f6c689933108d2312c24183d70a76172c246851508421f740468e488563234406190db064643f40289263050a1184469816d090e0ac43ea87db0ffa214c28684ef0b5e1b2434e8c108563109c243856702da4cc423185fb09da13cc5b08c1085130a2446e84610322196c1588c3f186630ec14280c322c6304493188cd271630f2158c2b106460d0486d932b0186303a158c69d0cb606440b693dd10a2214c42b87f90fb61ed41588c7118ae30d414280c322c6241441a90fd24c6233418482b900a231841ce8c1f1a3634d42fd87dd18d211a462580390a5e329a158c16d0d3a4f7442a88050a4623440b6850d090e234c93180c311910a260c8846111ba0a2432e816d11ae236446788cb11a2148c8ec869d067a159c428884b0f2a121c469926300be0fec05980bf155a231443f8ceb11610a2629384610cba06440b688d71196234434e833d0ace37020c8c191241623620e1c8530fb621220c8c1910e0a23620c8c1910512070c466804f0b1212748b6850321fa0ac486d41c3a36a1dec25c896d138e472c05b865d0a56140c87e8051138a4b1443984cf0b12120c0e1847f254a27044df856d07b2109c27c44b9a36a1dec2bd84b9106a0cb408f8a8d0e464a948da880322d62a3a25cc77b236a13ac25c8723823e2a2a275c2ab055a2a3225ccd890972070c8da92a5258a13ac08f8a8c89d705b408f8a83150e464c53d44b98cbe197463d428985122322221c6550d7506460c8920b0ef6313c63b920b0ef615ec0b680330e124c6c540419183224f8429c88cd23be271408c8b348323) (q (ReplayFast.packedGroup 6 0x8ec1f2806f00590e8649f87b70b7e38c2175c393035e0a6c06585a90c92027c0048e270ab205dc049823104761ecc31886251bde1afc71b838305d63c8c70b4393872605440d7829b013e18dc11d8e1702ae024c6f543939c660e460ac8e16871f035405842458b62385a0d7ce3b0196192404f855909a21ae40d7861d234a18cc3168e371c6238cc2d6866d1c4a194441988190a8e0f941f68390835f09141d583a1072638a471d829b0196192404f80091c4e141c27d8bcb0d2205e40d78233075a38dc1c78099012237ac6f780cb0b52389470b825b02ae3c8a1c7ce370536027c0048e270196192427d85071c760e841d58bcb0d2205e411985570a0a38c423c8cdf08be37bc04681df1c2e37ac7168157071e15f45f143ad92064c3c89e860c875738ec14d80cb0b52192404f80091c4e156428386d90db60784712825b0d72091430e823302a205e409f8e330eae19b44198650874313ec8e5400f87e2003a1c9c0cb0c92156418386ba8537032c324809f0012389c2ac83af07561aea123c4fb1541032e0048e271c72134432b855b01960b6c87240cb813e032c12280091c4e38e41648e3309a2195c33486b7226a38bc123829b02ee4b5c11d429b9c5e38cc2d08deb02e20fc414d813f11fa1d6a14dc29b1c51091e0378089012637bc6f581711839032e71c809f0012389c282850909f6032c6348e29075603e46fb8247059238cc71282590726025c0498e31084237ac06e83f301922aa21c9c55b0a1246f408581dd21fa46e40ef80c9046205dc6f542c989a21a2432b424789f61acc8e540cb9c720024713816d1c761a142688656813f3884123809f1c721adc71a81a70195027e710809f034e38d41648383048a16a4123813f0eae20cc26891351c5e03e46fb84d50ca6191c712409f8012389c0b68e3b07060e4c04f868d1c650e0e12d8e24813f388416488b10012389c2d4813b0ea20e0c1c98e3302fa37ac70b809f1c4e142427d80dd21ad0e4e2d48e21059204ec3ad87f70e421d5c419816d1c76091c35a8e3509a217a42f785930b2e10cc2e1865307ca0f0c1c8c3cf1c5d0e0e07c82468593054c70b4247848e38cc0b58e29034a13440048e27116209dc1c988cc8537094c71242479c5206940b68e3b0012389c268868d1c2e054c458817d04ee37ac46683831c5a091c71b81c11ae61d7c3a9914f0cae38e2123c61f0da20644389409fa26222c40b68e271bd21334268827b05a24e0c53d8c29185e38942db85b50a3e1de404f92668013002470b424589a2005489a8e2e8487187430841bd8122443a0d6c5c30c7605361f98e3082930f941f883f31c5e2ffc7184147802e01cc01640cb82da1acc71d4009848a134414d800904fa3892004c1bd075a38bc00a87590e561d4439f9131029a055414f80cb1c52090c1c880091bd600649c181470b6638dc1238def037e38841d081ad0c4608dc03780970291091e6f58e2f048e0b2471083a1035a188c11b42c99bd6156c0f7817f0592462c23886210c26490403e89a2859337ac717850509f638c420d83ef010226a2123c06f0116052601683ef1c6100261c882c91c4200240df858d010e37ba004c149028e165400482471c4916362838509037e07046f78e3700d211c414c8e31010621a21c8c1b50292051c2d9801b1c6e07946f742c9874206b4049817b046206d40f081490b6638da121c55b0ab2141c2848e330b6248449c181490012006c6f581b51bde021c03482991c4a22dc121818105d20e840d68377009e2ba411b40cb837a1d5c3ce815509a20e4406582c91bee031c05840cb8722032a1d6c75b0fee1d64395815509a20eb47198fd507a637ac1f2800d0032033401743ad89a216c42e183e507a50bae00880f91bed06f60aa84d1037a134414d414d89a2053414dc5ab0b4a38bc89a8e34829b05343af8753048a055426881bd9ace04ec00a80111c5e37dc89a8c6901f238a20a6c2451c5a09fc0aa84d1037a1cfc3a8829b24220534719858d1ace00540068e2f1faa37aa14dc15509a2000400c8d67244a37ac2d58e331faa38ba122c24d1c4906f6716827f02aa156c2ac8557037a05249c181b503a237ac6f78c110b4d06f61228e291c5a09fc283829f0a120a6c0aa855b0ab2155c2ca8e25048e44ec0048147037a0d04193833f1c420bac1d686db18222daa175c55b0a12042c5af42459c5a09fc0aa825f1c4a0bac121824500124c62634c1ab033e38d227ec4fb09f900a608a802898cf125c6d64c6389a2158a388c29105261c4226bc5750a0a11cc2b1426386ea438c1bd425784ae4adc26b425784ae098a62fc5b3253531760178029092e124c6e24c5b8cc619841be4c55947207ec665440587da3092200c401080a1152628c28f241d313e692812f18052d0631393328f730ccc5a0400f801e1ee2612c015184903fe2b480fe98930d448b8432f85420cba1e3c015078d095613582548ca3096c32843c98b560f22621c3a7190d169e04380648027169c0094c3383f607d446645558aaa46ea569ceb715a530b60d593b0984f08b49694a498a3a29221e4c0150791076e8ba81da984b16ac9a6824898370ddc147837e982f169409e417384b209747d6415b82e6305c7c5815b02c63daa0b9c17319c2059c0b78fc082e73cfc79d81731e89305e0a981591835) (ReplayFast.packedGroup 6 0x434405080f30c921aac2b1843108e6145428b84df0fd231d461f8c7308822cca3f4c7e9022e2a3c5468ba3150d1fa659c8b3717462cc23dcc31f045e1c1c360808b0c8a190430a85d91116195a3d3c22f23b91e760978fa88ebf12b423d471d8ebe1c723c0c4e916ed1c7638e8f6084f31a740c4834104f24a4a0cec199033a3eaa3bcc6170c1d1d7e80c8f4f033a3e323abc6d5033a3c12138cf2504e23c2239fc49517f1091639f82451e3d1cfe126824f1e011cce0d08f188e3b414c7f846d59e263c340d38ef68da31a3445846cf955a472a011c023162d1afe601811b16391a3610f90448d0b4b148db80b08cf326c424a8bf68ca742747c9824d21010d2e1a593788ca3191c5d98bb5067a2ef2323c64706820ce45e94647979a0d1c5ec463781da439432a863183621b02312cc090dba273230fca6b078629ba240c55d0daa12022f7c7a70fd117a616d83ba81cb11e423d85f900a2039436745bfa502172c56445b7822e2a522dac0bf01b916b60fe8bba8b531eec2f64251849a09447d64597829a2f121a2cfbf0b2e0d140908113170d0d167df811f0b2d0cce19987b90b520ce41a28b6c8b532f845af41118a0e04422cbcfbf0b2e048c08a899a8b2f284408b89908b2b188c31384208b2711c4262458d8b4205c409e45839b6e0f0c6eb4547811201a220fc41f1995147e08b8a9089ab44e428a44cd836208da20fccad0dd633421d6c0890b050eae0d98d5b02d90e862d88f80872342cc1c8908a87270054899439185e240a2164cddb123109c67c8824f1f05027e04f8e7a848f08f43c0424584ca3de20d7c0c1209d06b60ba8eae829b2f4411e8bd6813f027c7f04149a056420a065d08b049a3e82056c1c7039e3f9204fc1711e8100a60dd937e8013002470240138cf2170a004c4d10012389c0148013071e37da04ec5b122f5004e0098e330722027471c8011002638cc2d084d1048a1d6c3fb8e170b6217043348656813b027c0cb8011002638cc2d08271028202747178e17002638cc3ad87f709a20f4c1f280ab8b4205641c9409d813e065c00880131c66168413881410eae1ccc26a80ab013a3892009c029013e065c0048e2709a205f47ea8e2f002a16ac06581491bee0b2471c84d504e205043ac87bd0e3a004c1f28045018e02b20a4c02909a200241c78e268197012404f4029819638c46f580291bde01d400b800d02920f940d6939d0489052604f80cb1c6237ac0148def00ea005c0cb81491c5e0fbc0a689fa829313441e94029848e38840448deb0052091c7108e1702ae052400682450ea244c40d780cb0012389c0bc85570a0a08e4311838388f201a20a4c0cb1c62091c71080091c4e00a40bc8deb013e088c112807f1361032e01482471c4218e40658097035a37bc1238e210012389c01481791bd601c44d840cb8052091c71086390012389c0bc8deb001a156c2ac85570122456470b8e2d02ae09143a89131035e2eec0e98c11231638da014cdeb1c66032c7198deb001a05c4122875b0fee16840a48e3100524df471b41499bd600340b882450eb61fdc1238e21013e06c471a893f1c2d00a671981491bd600a40388dee8053091c71086271c6605240378deb02e200a41d59332829337ac0068171048a1d643958149019637aa123cdeb048e37ac0068169048a1d5c41983ad07ca032c71983830c4238cc00483a11c4d0eb66f58169001a09143ac872b028e37bc014808b075a38cc1d583830c424cca1c1cdeb001a05a4122875122620e0a1d5c09f032e0eaa1d6c169001a09143ad87f70b42385c1c9c5b10b8500a66f58029072638cc06581831bd600a47108247001a05a412287590e56051c6f783ad011601f44d443ad805238846f58393048e134428284fb095e0f5420f43939c420e4c1d64383870638da1d6c169001a09143ac872b1c2e006403e802c875710cc2278c251c5d0e4e1f28e21048e00340b482450eae20cc0048e27072638dc31083a18ba619a43448e250ca238e21c9c00d02d209143a8913107070a6c70b42eb8c56175a14dc1c11ae5091e2688e31048e0f941f783d31c5d091e040800d02d209143ac872b029300b400c8e16805337ac0048e270292091c014815102f238cc70b85b1001a09143ad87f70b42032c2e1424789f60ebc8e54149801a091c71a85a5029238cc0b882450eb61c843fb829b0c4a18ec71b8e310b5a4e0214dc1491c66091c71a809f032e13ec2c58627101638da0a4c4fb0c6e18e42c540299bd6052411c814d001a156c28482450ea21d64898872b035e37bc084801700e2261401489a6848b027c0cb80091c4e04f42d485a11c720b2471941af836a078c71b93871c2d06b66f5814d82ae385a0a4c4fb012e1612065c4d10291027e0d780cb0b52027c0048e2707260bac6f5800d074205e47198245070604fc3ad87f7035a0024713809f0742385c0bc8e3305d637ac06585a9001a0e4c1c1813f0ea244c43db81b50eb21cac00c829b029a08da1d0c2eb1bd600341c981af0536032c2d48649013e156426883a11c521afc1368631226a04fc11d8e2f0eb201bc04b80890e5638c46f783ef16210e860d7839305d637ac006829b019616a404f80091c4e1ad41c18e35027e1d443ac875b22621cac3fb83a11c2d05360378097029a00b21d0c019074238cc34686370bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c188c00d072504b60a2822f0e0e010c104820b26d216840d485e524ae01bc188812d05fe003426e8483097e12f4256861b07a20eec1db829f0646147c1f883930519147e82d819f1fed0a365f78bed14d22fac5e784270ace02dc21f87cd0f220a348a88659109a2fca26ec22f0e0e0514104820b025a0bfc00693690622168492b806f09320e4c1cf449987ca0fcc1f883d120d10e4e00c85b1266d04b6383822f26d20c442d085b724ae0e040378095010e0e7c2d88393139e3b5c2be84dd0b861dc440d874f0fbe126402c812c89bb0f941f683d11fed0e4e2d0819f1dc208fc2ff83e507da0f4482d4311845e05641cf42ff9d1e067c741420b845e05b4458820b05fe41bc0ac8fc285ff05ac0a98fec841708bc7d38f7302be3d22104c22f0e0e051492b838100de05448c0810704120bfc0b690d1221a0e4c7ae8fa11ee63e0c10582ef06210e4e26e825320ce43241c990ba89bb412c84c9095072716841c942ff80861c1c8c08277285a4b14083822f24ae4da40c184dd012a00e404383d105fe0c340cf8463139d0bfe2d0823f08c60bfc28f81990312416c77083ed0ee1147e803901d047a0fb448944dd845e4da40a8838100de060c22080950072021c26e8f631d9a027425b871489bb0c340c584639256248c248892484131c1c0a2918104ee50b49628107045e3ecc0b68183012a08241868241125615f40c54209845e1c1c8c08183010e4da40838151070201bc26e84631ec608243bf87191e82027476644dd845e4da4383918104ee041c7d992c524ae060c04a8039010e0f4425b8eeb047e0fb42be894488c7118c12c9342896f3b347b181b91ea1118e78b81991e2109060cf81a504d63c320a2c22f0e0e05141dd418b939e066c7b44145896e1c1c021822f0a3e17c430b84630b6e051413b82d9020e13740be92c507a22dcca16809b00a207c40c5830d1246249424889cf0336067c7b4418b831615f411fd01f033241720f8c92b1232257c99f823d115227cc147418b9f2e39b47ca857d07de25120a2c4630a3e185c25b822f0e0e16dc021916f285a04c4099819f03e206944e7857d117a24640ab8a811d0623bc04381ea826704cc7a58f691ebe15f4177892a826711040cd8f59139e07042be88ef117a07ac0ae80871cd104c60988f6308823e747cb81c10afa23bc45e81eb02ba021c73641318262273c7da8ff30afa054c45e41318332410482e90631f7a15f42f085b31256216445e8919031608fc1208131026605142cc45b7968616dc82b90668b6f4aa40cd8f7288c7064443f88d708c6303228fc4b7008608bc38386c10352190434482e502fa0c545038b730512026c0f2837e896f010c11787070c561b041dd8689096e0b920d4cd5b0a3e16dc0cd81a91ead16de7b681a31e95147e6ad90610356423a25bc22f0e0e0eec1db83230c561b04344808b095a188425b84bf0086041c0f583150d7a281c1bf8c1b0d360a244cc892b126224bc49389db124913a611e907e862b0c549e144df94da2b12239c4731f0a405c0cc904c88e711cc7f881a51e9d11ce0cf819b1ec111a66428c6118a6124462344419e723cec0cd8f40873f07c417fcfb503323ef20f8c1a5033e3eba0c6c78109d22d141a08baa80870c7c021405b8eae3be2021c707045e0e7c5b9835506ae482c1ac83bb053e0a4414982cf0596016c3d3818d02da22c43b382ff1c2a43447d9864901421fa426f851503e2010c20384bd23f2514a0f8c09b100e12f42ec418d80b608bc38383bb059e2dcc1ab920b0f4e05b46398b33003a33b202dc22f0e0e0eec16582cf16e60e7c1a6835506ae0c8c905835900b6356c823818d03e226641298c9f10322f5a0f8c7b919124ce440c81f103563ff20c6c18d0f72147c95c8d5b08e620640f88095035611a474a418da08e356c4cc82530b6e20640c6405b845e1c1c905844100b6298c0c6874317ae0c340c48ba5101706fc7da418d9016045c53b8a67031a29d2405cb21162a2c7c0c6c6e51311016e037812f1a9e202c40c8c9f061a3e5c7a88f411d9a011c0c6936100364da430b805b1f3920660f88ecb1e96071c79d480b825e202c0f88f690afa3dca405c12f0b6e0c347cb857d1f4116de2db8b3e88831ee46a78819088111ce40592b88883322499c8ce503e23ea47d78ed71fe605640ea8ffb0c2e3ffa1cfcb7306aa0d5c036944b095a2dcc220834d06aa0d5c191920b06b208bc383829f073e0a4414982cf0596021c23987b91032322499c8ce503e23ea42348e8290334ae4405851f8a3e2cea405c1f10312273c2be90028f7329945e28117162511ce3dc82ff045e021c028920b10161d0c23988ee8e872f5c6038a7116362ee418680e90d3a02d40c482f90e86040a405c22f010e12b4383881901e620cc41f857d139e202c5ec8189177920fe41f8b21022e29da41fc197107d20ce05085f10aea065c41990d10c921aac23a84d70c8614542dc851709be23f441fc12f08e63e0c7ae8f73107e3e8247ec8c117463afc34e8bd4906715f4372880b118120667d9857d1016230437288c29017273c0cb812f08e63da47cb883f1ef511ce403812f0c2e07c47b78f4b03923cea220cb73069a0d541ab920b06b208bc38387a702da512c18f829f05220a4c16782cb00960bfc4588e150f72021c73387671f66) (ReplayFast.packedGroup 6 0x1b540cc873294a300cc52849f7a72a2e024edd2392199273ea2a8be282bb05747a449cd83f2300a4d4cd970bf632b24d1d06713333f9c0db902893130d041a38d328e870d043a14985863a1c1c9df4673a22e19ca4b8c35b243e018c941493f874e0ea4826492583e62d1a30fcb8f0c3e2eaa2fec14b158e17f2491c1891a66050c5eb491383e608044ea48498c9a2b8c42444ef89de20da2ecc5d913aa07ec0fb89ae91fb08045204859855a444475b483f8e0a1bc45d7440187c2100241dc5b325151d8e34e876289af1c1c26b48338b361772048c091168120b601b883a903b4a8c4b840f18d4603c2367c6f10d9d1636006858c887715a421d436985420da240cc33b1a291fae2bb91ea8e5f059439745758aea27da3b1c33d0ec51fa637f91488147031c05147df8cc241c2301c52b0fd516b62d686028ee316843b8401f803e3d0a3e6c0a925d9039e1c080e68f730ae41628a4a8f4f08540c141c38bf6070c54e479f9bce0cac6be4787981207f463b4785844e419a333c4270ccd1e0605f90dc8ecf4b14439475f856e3362333c48524350aa633382a88eaf0de469b90b28e9f011475747438bf6070c79547159236332c0a18c028ccf0aac1608bd08cb32d6415b8a5e8c830f0c85d462186560cdc5bd44e38a7a138a070c03501c1187e19a8337168917fe198832b1a65176610181fb177116fe348862b0d7215648d045b5a17a3e5c0ac8fde8a9f14ec2a745ad866a0cac64f454d866a17ec54e854d1e550bfe17f85148b330b4c58d43618cc60d822c7c36d228116061ec84850faa4672277c7910f3e13ba1c3c60523310c168598387214903c61b580f10609156e55782a115750aa655d82a914e113c608d8b5689df0a1c0db82f284eb08f441782750f0e13c4277882c8a3f336c6bb450b9726116c5ce430b87862e4a09bc371018619942bb84af24820c2c087855b0ac21ea409b85810a2914160a98f9689bb377c6e785fb198d135e2e7822b25e50396074869d068603920edd3290bf6015c0ed44b7831208f480a44ad8b1e1e121dcc2cd06aa086c38383b8893307cc2d6426f84c209bc3f94441808a3a8a1d8c27707610fee0d8823487c7046c439439f896216fa1ccc61f14d10e5e29c85b486071ba4375896685ff135c034425183ee419a11fceaf1f4205c486441a581860422086d017038e3b9a06bc1a50c12181406b805f24c61444061875f0aba157c0868303006e0dda06bc251047d010e460804301ad0bbe19882a11e523e1c12c9076851b0a3437586e919a90a3666786e71999094630281a48483230c37488bc847f0694304831f00be498c28880c30ebe157c086831906ed082e0918894834b017c256847d103a157c83640d797ce2f8c3728be880871bac3738c06806f010c01b831f23060b5c16d85d901ad066e1cf815302ae0bfa06bc31f0086460c383819b0d76069406b93ca834b0c7c383819b0d76010c8c181a501aa4f2a0d2c31f0e0e066c35d869f1d82010c8c182cd045e0edc0d284ad21a6026c02f837e834b0c7c383819b0d761a7c2ac8043045e06942f9918305ae0b341058e0705b600dc33383e318624f2a0cdc043063e460c0cd82db006e2b9a104cbc5178212445e1418b939e062c0cf823e8317062c7cb41a5845e1c1c0d28043063e460c16b81a925fe082a0f8c0d924dd069618f804323060b6c16b80370bb1066e021831f23060b6c16b8037045e1c1c2ec9256825b04b483f8f8304ce426a0a2cdf51c1a097470941339696325c59e413185ae494201bc04b008608bc01b91c3097a14f40d781330262017c1fd83e116e650b41bf94150d3e496c057925882671c1c16d83988263010c11791c300a200dc25e81af0e0e4f84024944b16e650b418f82d7028a069428785050a160e5c05780f307aa195c8f5841d0d82066c30b90d102da04c41868133025e22e20d2c04327c208bc38381af238601440248b73285a0c7c25e81450a7a00dca2582d708425054057878327ce39fc036861707ba066c7d9816d02620904099419b918e242c48686e50b6d051646b81f11209010e11791dd063e010a096c2511f22096c8544043845e04b40cd8f630e0e0514104820b008606940c58f4b0b6e482c2be942d12560bbc7af41a5845e353c0d44043845e04b40cd8f4b0e0e010c0a28209041606a42f2936924ae06947358441090612fc25e84ad0c36022c1e883bb076e3b2c7b3829f0646167c1f885ff051911060cd812d028a0824383820b045e3d8c0c5870724ae4da40d28e6b09323d2c2db920b076e026c926857d177229c45f78189019210745eb8ef9221a3b020d2c22f1ec61c1c2db8095241613740c5419b825a051411787070412082c9b4838100de066c0d280871d9211040af809d837e02720d2c19b045e1c1c0a2820904164da409685b7070201bc7348175034a12dc0df8ec92416022c4e784dd8afa22f225bc175096d06960a2822f0e0e0824105812d0881066e1178707028a08241059369025a0e04037819b034a39b42208175036e12de38a87b6834b08bc9b4838100de021c25b8ecd08824d8404ec715013904b61178707028a0824105936924ae04b40d2819909ba0f941e8901d07da0fc44e780951d0d137638381450412082c0968199034a08bc9b4839f02d6168403780ab102644c404e8edb010e)) (q (ReplayFast.packedGroup 6 0x144c1c384810986015c8618a25145a121450e44818c0a120436c43879dea0e1c02b89f112fa0aac852897902ee3f9c2ca859292f327c48fb89ae80af047c02b8afa873332ac4d18d6112f208841cc49799a7e32ac8fb8be291af1814981481d86be28641db459383aa433a262c06b01da25748e58589236e140c296853521b604241e7808b217600fc2628593009e3abc03190cf032e45ac814881d06ee09ec46b9067047206c40a88fa1219a169462f8fe691af01f40dd89d310e60f0c4e8481da6060a3a3abc7512262449c540473b85be4292094c09725dd00c601881288e170f3c26e90ba8bff17fc6bd83251aad1bf66b08d3f15ba369c1588cf28dab333c64f93df199903361bb90b30b5a03344c48caa8aeb1a7c2ba45bb9956275408f8a9a8b33131c8618dc5147212246e843398562279a066cd7b1aae0ce4667406b819a207403540238046294c0128a448b2329542498a528047008401144dd95e62a8c57543998ac240a213ccdc9003a3792065cd8b003a3692035c06b236e45bc8d792c50e160f3c85d80cb09ba27da065d2c5079e42ec8db83990b22047c536406b84c601ac36a85990b76087483380cb0dfa09e408a838905a6190453842798b32419c39d848d05a609e4939473b8c822f8a37ed067170e0e2416986411635032e16a90a50712032c67945bb86660d122ccc7570dfa2e1a199c53f23ae0bf461b81f78b960102035c2630cc2504c0358263066607dc1a285bb00921662320c73b1fcd16668148561022a293c9cf45619956062446641f78cc203046d0406b80d61f2c546406b96ee2e1c1318333168a01ac2b0822720ce0e240fb85988ac32a1c5a2426394ee22a2035c345172e2ddc5c38b45064e42cc035860504c615742b088270f060f3c3208b9090433574757481d819a00dc93d804e8e9f2d8c460473b82a63e8233dc97d004a2baa320c641173d01ae5a28b9b00d619ec4cd47178b6e235a309cdc71bb20f0c6dc42b3947609f600e8a24819b09f406682b30ef6184a37ec3790e2e42ca33dc0571de9184e13e80cd0566184c26e8399822a0e6226ec4dd022619ec5328a148cf700740198a0a8c274b142c383cd21760c2e5cc830b1741164653588730786264a26fc8211b19137656b801d15c10e6608c83550066299a1aac981003a25da159cba715962c1a13ccd831b1619541e686411b3506b60198540830f0b8c85240cd84f21dec13c818704fa161c8e5852d079e42ec1aa80cd05661cec2c886fd035a044c26f42b38b0e472c29683cf21760acc993881d0c26176c86790c909ba29cc00e83c31b790ace15981130b0e472c29683cf0732137e2ed8045219233a4539801d14410ace2c391cb0a5a0f3c85d84df056619ec3f785db219229cc00e8b0307862bba33dc3ff03210ace54c801d153d03362c391cb0a5a0f3c85d9315056642945be8a6d019a3abc04c804507331fbc02743558b0e472c29683cf21764c541aa867b0e761bf40d6811312f642cc1cc8c43082601148648ce9143d0e662c390a516fa0334109874e835b161c8e5852d079e42ec98a85030a02396472e84df068642cc0d690a516fa084c2018fe70732058c86441ad8a5a0e94621841320ce01141cc81ad21911bf64bc81130df91cee10c8b7d0e76419a37eca43003a28aa33dd1cb0a0614042c3837f21660ed41db8b49190e00745314355a62a472c28185010b0e396472e82b3076a2df41bf8213080629a2159d1cb0b0e321c2098a6884f3061c13e827905660d545838de31aee246c1588d2486ab0d5416783b4856709e40c690b306fe0b3c1dd92cd044608a42fb8fa1257e276c458427984f20acc33d8219076e0d546dd8b0905f337946bc8d550562349a159ca5b16ee2eac1598b6506aa16441db8b1b041e2d54a2a8b3285670ac45aa4279831a2e9c33d8de1003a37246b58af319721a7432d854901d202d4427885504f21e8438f8c5705f2040c11181b920cd061e0c382b28b2f06dc7f34187940e1b742c3870f0dfa174c86485f70fde3f9c5398725003a23040af8163030e419a159c27d24fa281c45482b30caa17dc1ac908b11520f743f78fe70b2e01247f492d114eb044c0a18a9a856749f432486dd06b20f745478af31b8e32e46a582b3205119ee53a801d255d0ace05b83230566438432e90a5106e0e943c8922720cd09f68db8a9104fa2a545d3867b2166376c1bc4a95974e29de53b895e95234ebc548433386660dd48594a919522376c49589191d322412548c27d0d3e1af42fb88a9152229de00e803314ed2a4602490d884fb09f454882db27c230541da83bb06fe084c84592bf0b2d2a4654893e11b764f846f04a91a7c22e9a546cb5516ee3a645b2427da7c20d645468a9105b642948458fe704fa2462548d3e112962a3e00e895e951b4f844544a8787fe2cca540d1451fcd29de51281191b1529d6512811315e529be26590c294db295452c83c314a529ae4ca811f14a9131651784c52185299e98f92c523960f3c29b90bb15de2bdc1e18b0294cb4c7c96291cb079e14dc85d8d871b1e0f0c6cf45af94ce29942d78daa94d31c948644a6797122ebc1958b7894cb0cdc1a18d6294c7396472e840314e6432239dd2a304ee4c7c8e5870f0b12104c864872514e6007439d88c08e670e9495f46d586f60634859405b80b6) (ReplayFast.packedGroup 6 0x3e840d385a5019600bc97d8049012a021c45890c31dea00e40d68645189a124462c41ada0ce39d40be90bb002a06b2075c0eb092a319a0e1c5a51cea42ec1248437104a1d6a0d6c077035906fe1d08fe6835b0e2489940cb9f42433491c8fa10b4a3abc0658bc70eb61c8487a902881df03bc2f541878c364cca048c0911dea3f9c0ac8139a62e1d44124412b87da0f12077c5df205103aea198a268133026426540cd87de0f4485d40cb9d5e00d601a8fa080d716dc458403582ae3f9a018c7b90cb100be018802f236e03bc1fa402f806200d4017806b06c6480c0658fe7019a03ac1178c4881d734fc655814317c5033690180ef019a03ac101906681d702fc96340cd87020d8c15440cb806a01ac018802f06c6480c549822d20ce3124969893b071a42cc0758961062e032c06640eba0ce017c09540cda20a07cc61a40cb8cbe23bc0f98c5718c2070c625406b805e0acc018402f806a00c41b18031245a00d4024942d01de0334035802f019602fc3c18677037d032e9168197285a0334035802f0cd2032c62a906701d605440bb81791d5e3e848648fe70b1a16842d8875b0fee17141f283f314dd03361b382fa805f50b4916819700d6032c62a9067019a031c0ee802f214a0a8415c8d54805f05440bb81791d5e3e848648fe7003200342c687590e5600bc62e83e514dd03360668186819750b46d1406b84720ce48334035806201ac199893b04c60acc0658035115103ae85280cd8ab60aac3af4035819a00d450d40cd819a22f201ac03505ba35c492a40cd843a190483340cb856604e445480cd0196316c0d6848d186e495429883cd01d506b60d6825120ce0e2432082d51c3d094612890a50fc6376c160832d0a621a5c3119302865b045438542c197720b0454d4251844e0b5408a939f14e2515455741ad97c619043c288cd139e33ca065c0cd11520acc0658251045a0e2416881ac84a30cb4065874f04a2089c3a780cb01ce31cca2a8d26866700c4035803705650cb665c801d19990ace18b804e819b04e41be86a307bd01ae01880cd00d503ae85d84dd022a362c6cd83c31b050336024922c80d700c491680cd205a0cb4833806b068a0ce45d380eb21660ccc1b082d1060a032a075d06706720544018922d205206d42cc8457032e03ac77a81e5219e3f9c2f085b30eca1eac41d40eba0ce0ce407582b314220b741c440eb80f601cc0754339947210d46d1432da45a0334077832d22010cce7278da7069234fa196c59903be0784325855d07bd033603580cd20ce31546d14139a1660cb419981390c3e35946d3433395e2474406592291b4d0cb65a28b870c3e0cb409c8b64837f136485d85831b89033606680651de903360358239068a033485981bf13360acc62d82dd265e42940bd82fd142227c415091bc837f01e403880eba1863abc01d84ca80d701ac96640cd82022d140e5902880d701ac1dd8ba71b8a0b6c00e8de080d748b4346873305f500c603580ed0062472c8db852d21fd00c62628031019a08740248716819b01ac01884c5019a03ac061926321fa06fc8338203184e012404590c30b6e11a20dfc0c3037d03ae03584c500620334075808920ce40a42cb88ee840701243ee41bf81da4b1a075d24901d608b4833812b837e23ba075c3810551033606691631ac240a40248560819b03ac066822f26c6419c4cc8c1a81d724ec1af9362806301ac19993ef066606d4018806b098a0e1c83380eb040617fc859839900c6079486790291fce04ac19c439987320ce650089f1147a0ce44be43999dea0e1c03b9066840718bc37e40eb80d61314199838720ce06d4907924900c607947f390cf205203ac43a812b8bc216cc1018201010601f43b290c31d5e1fdc26183e50816105485d90c90b3e4df2075c06b241e0ccc924902903ca433c03180ed0f0606d462880c7098a00c41c3906701fa395c72d8da71b16358469f8d950256366c2b4869d23b2109c3a5884f0fe2449c075934700510e1e108804e85530aa439d433380621314035839922c60ccc83385bb0bb20e2416883fe866701ac26280310732458c0f784810b2a16ec2d68387140228f4199897d20521a740f7818920fa08844d782c1073a1eb47f3881103921b2a199c33314764f7c42b87b503ba0ae41ce43878b7616b485981ef09020e6408f8613159a151c33d83870b2519ee56684a5218640a403f81891d5e19ec544461381da1e0c199881d079e42ec309882105a2429415c81dc9043235c861807f104120760618e59253a14f40ee881d214a0a4c8fc854691af0244981481d85720ad460245bb8b760e6236ac221009d19ee110803c8b77458c49d459580d613140189233073112061cc9163193e333c655832b0b760ccc36a8ccd10ae1ed41ce82b919110e66066839920ce0edc4cc828e837f06fc77a4399819a089411590291fce23bc4919359186900c603591ff00d613148f1803080af1684188403180d603b426280fd103a0e6402b90670bb2244c01884810b2a16ea240c9130f060f3c85d84810b2b07ec2a889c28063419c01883ff933216ea018c3e502a2031c01d8eaf00fa00c20dfc1bf1fcd0e1e11083ff1511015e1c3881d073201a402b4593808a29c433d8eae890332e465983c319890e1e46b88ee80af207477a924921fa45cc2dd85030a22))) (q (q (ReplayFast.packedGroup 6 0xa40018007001a3abc00890291fce3e8422681b10126005477a802f219216c40668695223500be30e817b27324c4411a83dd005b11ec30640159f42114c85d85ab002a024c0d8861d1cb239740f185a7046a03b40bd915f219203343de8759027e1aac868400d9f4200040038fe70022430c00c800d0866114c85d85ab07de0f143df872d00fe00b2008c0910003000c00390cd013243247d090290bbe10cc0d0802f1d5e3f9c0ac8fe70b6240a40d085df0b363e0477a85eb103e208c8989121102e305c09d85c1000200449088f35054e4a34852402f8b3610cc017858c813300a400180071fce188c86684331f4240a42ef81a10132054495f81571d5e03bc77a801b008e459c3b580a5015642ea052c015014903be0f18d5d0406151c20890f681333e8481481a10b4a188c04c8ef5262e1d445e382491d5e42ec0bd80ab8822175a04ccfa10c46078c0448f9f218603bc85280991d5e05ec0554099801a4c943ac872b013103be0bc80ab8da208e204cc01900fe4dd2009c013183100a601480071f4202648648fe708a2114c06690c321761ef41f6881b015503362d0843308a2114c86190bb002a04aa04ccfa1013200a48678003000e10cc3168fe72606114422990c321760334757931102f6024c8d680cb046a4afc3d98ef508be2ff2066c5ab002a055c00c83ef0eba4dca065c093046a08ec3d983a503d902968919121077a16ac1e4800b0282134c052838f1e69026601481b1000500a691e90cd005243248678007086620cc40f912722623e848148fe702b24512014d0cd219e000c00380291d5e05ec7d085a5086640a404c8ef522d21dbc39085dc813316946ae83e5082242ec2ee80150f760f12014cfa10b4a433c7f393030032055c2d983f90295000e2db8fa120ce00a4864816b0196430c001800708660332014cfa10b6e001c01480030132032c81490671fce06dc0a98617218610cc72c8e5d08a642ec1248c250ea21d4c1f293170efa1a642e98ef502fa021c3d4803f0a7e162c07581e507660c144d5820481d714fc3bc85a70cc24ee204cc5b7013103362298405217502667d09067219e000c0038fe702a6114c85d80992051032e0488003a19a419c0038fa1034e16942198fe702a640a42ef81b70bd6207c411912722424e440018c1681231144003402f8eb61c842f640299d5e001c01490671f4205a4219845108a6430c85d83ef0b6e3092014c0070866419c8668fa10b4a069c757800d02d2305c3ad872101dd001e0178091005206c4003806b8126013a014d067000e3e840658049005200e40758e9f219205ac0354029800e032c0438ef5009200a48618fa120ce0f4485d80eb1d3e43240b583ed205216dc0dc80cc81d73e848338251219e021c77a806f20ce40a42db93708197013c003802921863e8483381972052032c86480eb07ca3f9c0b581b70b4216c40558813102a44c43a9814b000204f2075d2d701d5032e81481971cb2397473a90bb0196433c30b80eb080e105c0c3815102ce4d7c8528681028d061e07583e51cea42ec2cb80cc819706ec06583e504a203320a3c7d10a29033696d8c250ea612549c240cb8132054402040998eae4b6a014cfa120ce0254027857b012a005c864816b090617940cb90290052433c30d933309963bd41f2840b0372011c85d92db078e30943a88565108a449c3ff81930f9e178c21f4029802e43242d0816b00520f94205937d217620543a992da805306ec00b90c902d6130c1e88457217643cc3c792da802f18ac6414007800e06c47578fa1001a02648618029219208fc1f985a1019601bc0448ef5002e00b439687f712064df486740cb800e06c402740298052001a04cc0070c6606c42fb402983621672003d0671d5e3e840068169005201bc02480992186032c014804900de3e848338eaf019a16dc00385f6819b00a402480991d5e16dc86180cd0092233a04cc06f01163bd404c90c9028e0f4425e85f6828f3e84757801720ce05a485d8ce90b6e27ea04cc62b0bed00a675790671f4205a400680992186020401480cba1920fcc2d083931fcd00a68338fa1005216dc861808110ee001e1f28169001a185c8679029037644ac103800726d500a683390c301023e8407583d1019a185c85d90cf0b6e16ac0b4932513f61d4400391270051026675790671f4215ec04c90c901960f940a385b70b19051e2d08169001a1d643ad872b0fee051c9be8ef5030e433a065cfa10b423abc83381690996186c86783d1217633a49be88150ea616dc12440999f42419c3158dd5081242ec2d5857b0c56132c1f2848302d200342f29325078e30943a887590aca2114893872b0ffe051c3e78ef5087e061c21590cf005300a48144091805e032c0d690cd1f42024404c857b1f4206fc8618151205206842d285df1cea42ec00a843703860f942d483c4838739d485d8437012640a42ef80eb1aba188c77a85eb223e433a0dfc263013343240ac8fe68123433481481a10b4a15ec04890c30386432404c83e51fce02ac40a87fb21e9026686490c3219a024c81485df0d2603ac1108d5d037e3bd2048d0290342169413190c901320f9420590bb01220924867875b0fee4df204cc0930132010404986d484c718e420a8098835b419c7d081ad04a3054c7f34203812a4e5a0d6d0cd20ce) (ReplayFast.packedGroup 6 0xbc1138265841e013a131c213041e1ecc0ef809f0c4909267ef901f03924302113c01100024d740e1c95d127a1ba44b2416182c232347e941618386055c0b08f84838739b40aa8e9c83733f947ce81571d590346106804e80eb49241bc81ec80234d74017800101a2012c0dc822b043600442588075038618f43e385590aa6157457f8401081e185490e8065007a458c05f83c1278d070e00080d1009a05b40dd8075051a16c41608011096206fc1f2802f0372086c025841d049e027c22583cb0b86204c89887b72706099413d81c3104e01a20e1c0d1009a00040b6802f0372004410d822b101a1b04328823f074a0e7c32b407581a200442588001009a05b403a824f08220c5a03ac0d1002200bc311867509620004026816d037e06e410d804b00d20944056807510c9004e7cd8f510bbe179a008c02f049200bc06881b904560004026816d009639fc008863d089e004c0228d5d01f603540b18226802710cc04f801283730344131802f0386189c3e3855d260a1b049ae880d0c460004026816d009606ec17a82310cae12341bb823f037205dc154827f071624420dcc53b0cd205440df81b916a601a217ac623051a189c0df83e5036a078c4a381e104a208fc3b88f771ea20bc44358927091e24aa0eac1d50621098e01781c30493189c06887c70d8239fc2ae845505ea03ea0e1c0d1009a00040b681bb005e03440e184b10c7a0004026816d037e012c2e782310b9619d43e3880d26ba157402184550822098c0ab8f9d1ea23ddc1248ecd03be08fc36282f11261092603a845f10e1074e74382491d59070e01781d3042e054406883490c7a127c02581c300d205dc113c001009a05b41138251003606ea113c001009a05b4154828d037602b433782c10a95070e0e9815101a20d2431e844f000201340b684330027093c14681bb03860b042d883f10025074e068804b0082089a0b1c1d302c6427c0aa8f98844f0344026802f009608c40da83490c7a113c000816d044e070a1b0cecd02ae3b521a5cf9702ae3f7a1a4c0d1005e004631c801108aa0f4c3608e7f09c203ea18bc01108a9098e00080d1009a093c0b64227851a06ec113826307e23aaa113c7d7044e39b20e1c1c3216d0c461f98ea48397072c1b041d587da0fbc754410d821a3f4a068c001005e03440ea41b983760a34160825104ca06e216aceef02b23b32160c59b0b423e6a146c28d218909960dd825126120ccc0e385a11d0e01d41f9831083a300246f881c71c35072e0e58ed5038a3b6a0e5c1d103963ed2068c2d501a1093e7368eab044f068474340d185820342104c1a51eee093c77f41a5849a099478e40d1862e084411386bd0aa615649ae914d0d8239fc3118627034a0d2432a83d50696027c20e832d0f520df407d82090d1619fc28a80d10161082614a86472156194c104437d86ee44e433185150d160a621a5cd5d0a9e01a21a4c043013e00f43c18656834b0c5c108935d229a06941a4832d06c2191c402834a86c33ba47ed81c720350d26311830526120ccc0ac93551f6906969ae914d1cfe0ddc0d2837a86673d447a081c71d99058e0b181d2862f4d743608e7f0c46189c0b681bf009e0874049808901f615f4886841d04a206ec04f832d17de4c240e383f31d0d075601781d505ab08bc50c41bf837e42fa0eac02f03aa0b0611082b3845a013a0eac02f00020acc360914d26ba0b0411382110c7a0b5432a8e7f062e075404f832d039a0ddc8eb90fe865b2edc5de86e917710c5e056830591ea23bc37488e485ab010c0a5809f03aa02b2159c02f00020b0435e855d26ba45343608e7f0c72084411382d50caa172c33e868907a60acc034806508f2144414c837702150ace23e80ad05650b560a580ad039a0ddc89c80fb221a0b5414c8ab90df50b56287838285831af42ae935d0d8239fc0278097043a022431e80fb08fa4434056814b0caa172c159c8e711d623b493f88e885533e1461690a0847f406c7c981a1215d058e0b181591f09027e11f809e837706ec7f1428d9f320684810423f847e05640b28e6c84c7432c8628f9b20463aac7f185a10e5d09467788ecd03423b6a124c1c91cf508fe7cc8ea902ae3f8211cc1431231073611c81cd1fca07148124239a03642c40e48fda840f14f41a241d59aba129403441d39fc23d040b78fd2839b074c0e68fb4839f3f7c73d80751da902b60568fe51f6a073c76a40ad83aa02b40e48ef283ab40940ea8eda83873e540d0901c837f407c0d08f9683773d040d08fb48373006c2a541ad82ae3a3a0d3c4c1009613220c9c07f1d1d061e03a8ee082eb02540c1416b82d6054c0af8f9882d73d040b58fe082cf00ec1a2414b851a32ba0a3c11712fd05061b98344827f01ec999813da03e06dc7ef413b85ba0d1203dc07b1db606dc76a412b83ca0eda03dc1b91015001e0038ea700f63982077c51d24d103362d985fc8157141c2ac86d8814b02ec40c409986ba1b7a048c7d1077502068db8587008901ce51c8a3f0dca290201ac07d091500be1d58000805300a473681751f3100a60b581691d510056279816902a639ea008c55d0d790036026816c800f02040398eec80071a2436040018052000c000861d1cb239747d0800702a24afc01a8eaf1fce056486493110d324d7c20b86810a2a024c3e840078002)) (q (ReplayFast.packedGroup 6 0x3420b0ca13147e1bac51c40d184262f2c001884d0a26140434f80ab0aee084c068915f01e64bac1a2408d82f6106c2e9407f88a6013a008c003000a08848d9400580fe023411281ff000a2eec03d808b02c20922002c1ff044a01bc046807f00220e040da81eb0116021c1178265040a1dfc38c8161000a3f7c14d90c084cb058482e422f82c2062a112c07f033622fa0ddce1b038239520d6ce0f1c7e066400441718bd200f2046c07f002202341178219177602b604480ac82c315f4601409982c208d2046c08d000606c4101807f011a000c0d88235002206ec04c8171035a43041d290ab0d8a230a0d6c01100fe02340dd8161836a05820b8cc030cf226c49b7849719c62fc20b0c3b5051e0f049a7408d8022000c11291b280ff07fc03f8015011a0254043816b00f607ac0b0408d80fe00540a78e1d03fe02340b8801b035a386c0a98e0e82e317540a7408d80220eec03fc07f002207fc10c808d02e205862be8cca811b02b40e6808d074a0582065cb0d0dca2c3a03fc00303fe06c406580110baa099400181b102da01fc18b820388a217da03fc57d1472313c03f8e6c8197027c065816283ff00440cac003003300dc96b4011803200440dc924f04a10046008801902aa0054043814f00061754927810082ab01ec0f588fe8203053c00a820302d6006c19c81ff1a7612542fa81008037053c00a8e1d1c7e3ef47b181ad0329006600881550032066c00185f10be605b400d924f065a01ec04586430522062a00dc01b11750a4602182410b962f8c5ee849117b50066001801102aa006403d8305249e0a3647788e50dd623ca11fcfbd1fe6072483141558022000c0f581550336018404585f10be605b40c5936d0482493c00d419ba5ae000a0b5d05d0a0a3f7a0a7c16b1f7a4d8482f4015829e00547de4155800600440f580198be217cc0b68019010e013a00cc14f03363d02008c003002200640d880890461006e45e86eb1181006600c8011011208fa00cc01103be06d4001862d0c66084410e801b0be2467c021866902aa217c13190bd1fbe3e5c2d0854b0f66006475342638be222f4374873e82ab2f8c4d38bdd17d2125485586c52181006e10880030c5a1ecc04f4011815a004447f801b1165033616a8ed48037000c316809f0be6024c118401183da006c13180cd1daa3b341b0815502b239847738eef246a4c442ea8df11be61a3c28a80d30021098e0dc802f04a32f9460186eb181106e65f28c030dd2302a066c251019a061e049809e819b094400d80cd012606e40c3845f02e1061e0c38cde84a3006c11f424f8d121aea11fc003044f06c411d4171812e05c20c3c02f0ba905c60498316819b108c2eb401b815a000c3168633043a006c76a8ef31d9a3bb477785b30b420564066885f117a1ba4375848f0c021fd42e040cd97c6061c4d3401b843a000c319862d015a05c4113885f00363f948638f9d21821dc424b84930be22fd200dc0ad047e3f7c7cb901f217a006c2f085a10a961b9c066423f88be08fc5fd87e523322fd42498bee847f117c37486eb092e180441588170e32171c9bd8fe0844f02b45f189a7030e3f7c7cb901f217a006c2d0854b0dca43042f080cc830f12542478bdd10522f7a0b8c0030c5a18cc2da80790b6a08742be8874805300a47b18e8f02e2417a003c007030e3a3a0dfc17d077500d601a84ec830f061c82e4035806a01c4770407b80f62e920ddcbbf06ba1892020c67d0d0e01020d6c6810d1e1f44020d1f30081069e04a857d20b906560aa81532099055e2be80831421053e00a81ad1ec504066e68d8d0dd23712023c1cb177500be92781e1231d004e29d876d0c29004614882de8007089c001804d009600440178013046a011c080800105b206141e0804b037e01ac01f867500d10406001804d005e012c0088013046a089c02382d90d82195435e855d0aa615642e8867d0d0e06fc1e98455034e01ac237851522720ed2035c0ad11e1011e0018001008e00bc008801326ba089c9d181bf009a05b414681cd074a0aa43378962808f004400981bf005e00049ae801100264e8c001804d02da012c11a817b00e60bd4127807f0492174c24d806880270004001804d02da089c025802f036a084c0098669078200f4035822700261b040238689076901ae14682c10376027c12780190a95011e113802f074a089c0008013078200bc109800300960d6c1328161269d004e113802f042606d40008003009a05b40dd935d086600445df806b051a098c04f8163058216c40ac8251074a032c0098f9b1ea2006c233823f103e177c02381012262449c0ca8baf067a053a035c011044e00bc10985d48007000c113802f00d6087c0248157000209961e0803c837f4d743074003844e00bc03581570d1a0584001809e80d700bc035802f044e013c1148097000205b41328157002206ec0df857d0e2a300c167816084cb00bc113821904c90c5e1a58ea685eb093c038825084ff084c3074157805e4d7411380110002055c04b827f27462c6404b80010baa0c5a13fc09704c9055e017935d044e0044000827f0112024c0248219045205b49d181bf0376093c199857d02ae300a13fc02f26ba089c008800104fe4e8c17a8b19062f08d418886250396027c01e920f00c90c461d281630d190bd658c85d484ff) (q (ReplayFast.packedGroup 6 0x1f60018451010501860a7804780f62eea01ac5d30c22105423884a7006a01ec4eb40438082001430893bd008600142388041029e011a021c0130082000c002861108e2010c9de82eb082a3acc00a83bb05b600d49a5404780f622ca021c0050006010430884a709421a6474f82d9279901061ee80138026010c02093bd013100b6101800680270014009807d000a004c30780130082084c021820d042a034400281e1036a000c023802d02ee0b74101890308a611340078847020211ec2888060820326ac08f8272805b000c1068d3d12061134228802c80c3043c1a24047800605ec74f860d089a114423d8511021e0a0c1a240438026001430780470086004c5e5812b0009011e0218013008e01ec9d1404780262f2c0208043008e060416b806103ce0d6c024813a80c3004c5e580410086011c0c082d7000617dc0258bcb076e0d6c09d4047808e010c0098bcb037e0102023c04300260104002800303061de430685d3006a2c140394043800a0104009827f179501060218041008e004c002800300c203360a788be80c304ac3bc40438082011c0218013000a000c0dc814f0ef2183403081008083004c02081b90086011c1dd83b705b601ec1478091a6ae300a020c041008e053a020c0410026000c00287790d32183489e90ee80830104023814f008e004c4d88043013205c401a40418132011c0218013000600149bb86990c1a0f848818041002a000c0028043008e02649bb80130c1a1a641f09103008200d44d84041802e11ec2ab855d0d76024402040998026070a023c0050026011c03ec1e30c1d011e0098005028201f40098043019a05040a580990622083c02340998026010c0668141000a052c11a809905b6119c9a74099808603340a0801302960262007c43308a6114485a8ea7001e073a0a5c163013e0b6c01e4141819a004c0018227030e06e2066c013000600143bc86990c1a338c056c1b11205010e001800526be004c5df814f1796010c03ec2190c1d010e5df935f00e606c411a81e3019a01e410185b48027000c00c80030be602b40018141000a01f4001816d0c3a185c014861b26d2062c0c180430be2004c1e881d517b62fcc3748bee80fb000c2f980ad00fa000c0a0c08725ad01f60b68003000a187430b80290c1202b40f2861b0316060c2f8936d04c601f4995889681b703b43a240ad8006001430e80ad00f60c12056c0050c12000c2f9816d0be2185c30e80ad0306060470381ad03ce036c16982dd009e10c401c93bb07a20de4821943881b7000c30d85f302da18740c5857d12762584373895e815b000c00286170c3a053c2f9816d0be2186c0c5807b065a1824120936c80fb269c4d986e9135d0046049823a801b17340fb4005800a0044006807d015a012c04140ad8b9a05d4321407d801a012c006807d010743bc001407d80fa00dc006407d801a0044002800300fa05545e5808b010e1a7c426818302fe438c28085130a1e174c20d84530d760b8c886941080fb0034008800500fa020c045804b0c86173c00185f302da062c416857d12a22514242894a810701ec0f5828c80fb00340088005000617c42f9816d00fa022c04386430316173c2be83d10106052c11f81d303e6360c1f78fdd038242e2041c0030be605b4008800d00fa022c0c5857d000a021c0bf81e900ba020c168942306f1020e02e854112c21b9c49d407d80f607ac0a5400d801a493c008800d010601f47598065001a0044041807d033602ae03d88f08107066c00680ab0aee004400181550e361a7c426850f0106457c394810500cd020e006819b109a143c34f90e30e3600440aa8005010606040c180db00ce02b42af8167211902b60c180ad0301036e08280ad81f603541714083801a066c38d80050ba6020c0be803b0282066c05688fe810700340cd884d0a1e144c280871b002205540558083098e11b42ba86d301e649641a24083909a174c28785010d3e438c028841b0d7644341ef878d123624244b1892d267e22aa03ec35d03d101ae0418192801b0044002806b277a036c035819b0022001400193a300f608fc1dd8277059601cc0fa800d274606ec0e68073010601f4622824903a603cc7fa84cb098e11b420585630d562a5a06dc06b002200149de819b00d600440f4835b000a036c16b813ba55e2f2437292cc81b701ac00883ba815b004411f8005000605fc0c08017049201d61cd815680d7066c0e14011800a00441168229042a02b447f401180ea004400181b1046e036c035804f089a1144759890081b70014008807500d6000c06d813b043e013c2299043078249ac032413b843e04ec9d182490afa2572035c01100ea01aa06dc4cd000501d603a81df0e360014106800301b604ee228804e81b701d4008800504262f2c0ef820d0006036c0f6804f089a04ec69e847900cd07b65e580030bee114c82181ec801f003c85e41ed81da483c87f40db841a084c5e581df02f605e406d804f00ce46b427f851101c60d1206dc0ed21b6483c0ff40d19a7628e203ac0d1005e0014068821303da0d1406d91d708c201d206dc21302f605e417e80db00ea03cc89f41ed800a0344109820503da0d9c1b6807521fa03b4281851308ca1a42102c21302f207b41b3836d00ea43f407681ff88ca469a068c1ed000a084c0088bcb06e6) (ReplayFast.packedGroup 6 0x1bc9f7924b064601ac6968d7f1bbe36fc669864f07860624817406b858a196c03593df10ae1ed41ce81f319162104663406fa2260b1407683810ae6254c48d83f70a0614242c2856309061094035806f1a5a21046ef406fa7be0ac44278d1f08763402035cd751ad2464c6734067858a37346868d6d06564f7c158885712361ed49f7839d03e632ea023c891008e047c52089e90cb621049c4887280c31c1418c830700c21b8c1c080330f72444c37886690af616bc021883f16f214ac2a4869d10ae3afc3da85b90e4a0e743d3892480af045402b40618af61b8c0218047003a015e08f899c808f047c513404394ba007457a402d8de21c1437183210322006c0168b0f023e012c5204041822a2682016c319005a0b1408f804b007721cc50193df10a21fe401ccc1f13d100b6183802d006b0804567832b27be215c3da839d05722ac2016c04b12fd00a608c8a5c80371aa435985730a5a3ac45078585088a03d4631401781f2475200ac4270876213a009d3f121b500468e78584801f04544cf4007800e00840128aee800f28840138980800b0d544b440018002000e0098005000e18143038003002201a2001c003000a001c30e801300f6004430d800f02da062c303860510ca23bc24788ea8023004c00280070c0e000c30b861d00220054043814f00f62ee40d3803707362eda00ac01100de004c00280070c0a000c30d86170c3a005401485f10be605b49b4818b26da15f41cd8bf517f63ef47b18e8f090a015a00ac0150026001400386070006187430283b706be01b200ac005000e000c30e861b013500460098005000e181c001861b0c3a0044043803900f601240b6818b0afa13dc2908cb28023185c30e8182801f000c2f98007800e00d4001800f0baa09440a7809f03620042007c03b000600140098035000e00b40078015117e05ac00d857d067100562289333098e005c3058015008d003e0018013006a001c016800f019900ee01a80070006004c066802d836200bc119400f800a000c024804b1d3d001e01a80050006001c0d883ad000600140098035000e00ec0d8869f0aee003c0bd809300fe08dc0f086db0a02144c283850f0832013c8af80f325d600fa007c003000a004c01a8007007606c434f804100fe08dc0da860b005e07840b086db0a02143c04684210bee0bec007851f005a0522020c0070096000c0568004807706c404b8451098e182c11b402d883a07546c28dbd0dd636da003c0130d3e15dc00180070bea05b401681ad22be00ec0c180ab01da169a01dc007002615dc34f80030bea05b40028035005a06b48af86110d7602ac23b804b0076174c20f816118663ef47f981c520b21b5c89c8105040e47e201dc5770cc2463c34384d4805b000c00385f502da0014009869f0aee182c0d6915f005a060c01d8087192500ee0028035002600b400381e7009601f2016c0070006004c2bb869f0bea05b400281ad22be182c2298043005a07948c786db0ba614042878e5f0132324a016c0070026000c2fa816d006a010c0c581e706e601041a2857d00c2174c0b0803b005901861a2869f0d761a241648473237a0a8449d40418096001e002803500261a7c2bb8061000e01040c180ab0b4e03b423a8e3f11e221dc0fd893c80830014003861100c200d4009869f008615dc033847700ea107c0b080410b4e03b423a8e1b1c7e06dc004404180d6010203ac0130d3e15dc00280030ba2093c0bf803f01d638fc03a8e5280cf02ac003c061000a004c34f85770c16001c04181e50db6019c6498110810700d4009800503ce01f60c081830c160dcc36b83450076035406c80d30aaa03ea003c0050026182c0308003006a1a7c0218e9f032e001c0f286db0a26436c033400782a2079c1b9807d0ba205840b3800680fb0f445178fdf216a3e5c7768139203d0186030807d0306021c055406180de0014009804302a2182c03e8183010e00e4030905d1fbe42f4776839b0139010e00184510026001402184c72666182c05540438006001422880950086060a030cdb11b6e37142428dd0808304f482e403580c200d4020800307f600d400180130dba0e94759869f00c201042bb8005043e020c06881850b4e240c06281d1021a0ccc984915f0cde03cc0d2890a81a3020c01a821f0006004c0028eb300c2010474f82430ba6024603291028107004c759804100c2000c01a821f0dba0e9403f9043078201940588083021a0ccc0d28867120a046c44e408390ca23bc08d889a80c300d4001822326a500d60418061006a004c00180050d3e3acc2fa816d0d76062c1dd857d01224d7c0a78c0281231a2416d814f012102660c08e9302fd020e03080350026000c75985f502da020c0c583bb05ae15f49664083809601860018061000a02649af808300263acc0a786bf13610266041804100263acc04c81830b4e01ec062d38f13ad026600980050dba1b5c0208eb306b201842e9861107760b5c13b80c5111501f600180430009018601a80410026001403093bd00fa053c5dd8c030cf204fc82e407d8cc20eec344931c80c3004c0018005277a010c0a786f71d660242021c0491d3d00d60018451013201f40028041008600d499980608133000c228807d000a004c0208043006a131c265846b077609dc2978183081615dc34f934918c5))))) (q (q (q (ReplayFast.packedGroup 6 0x285a00dc873236e15bc32d86e713be26444b98075013e161c05a80a907d22822002d1b7000a444c8b792c500662ebc5c4865b006200e49ef885116ae3aec5d04005a36e15ec062800516ba4b1429582bf10e60104054864f0cb64ba401f4015802616248e580ed0a06042404580132396140c076810900a2042c1918535002e14b428b8589236e00d44398319002a253c4c18a1713da288c02387e10faa199c519847f0059005643980150dce277c4b98a0b1412284c02384a90fc216045064015802a027c03f40158cb621cc01f801512de006c4ba401590e615a432d8483058a1f3401d89dd13c212a49ef801513c900fe4f189fd155636ca01ac017064233da00dc2b92325005e00991b700264c6c18f801b002e004c9528a12802f004c8aa801b0026005c2c484b312fd005e00d8017006a00fa007c0410dce003a00bc01701b100fe00d80130b1212cc016c013239614b45208a3f0dce0b1418c803a8037004c00d802d254a2b7a016c02d006a005c02b40358d3e004c2c491cb01da111c27e402d803600b43bd8013006a4a94587403580261b9c9528b0c805b006c009830706320c840c8877b0b1212cc58780351619006e00d8017023e2e3200dc01321f616248e584b3093a14b429b801b026e246c05b811f1b5236146cb8d9d013a33d432e856d0e4d006e00991cb0a6e14b42c4849d096643ec08f8da91b5636146cb8d9d013a33d432d856f0152193c1f48319016e358c48d801b27de32b200dc65b03b5005e95280138e0200fc00d802d0e12005c0098055107212fc04786e30af6137c5c440558e0a2b7a01fc321009e006e00980170e121b8c00d8f89225e12d429b81010135006e37887010e0a004c00b87090dc60c6400d803f15be14e441c8843095e03f46d48a131b5636146b18cf51b3a365c2d785490a4e1ce432780550ce6213c429891b17ca17243ed8083271a02842a284da807f005c38487050642233435486b3005a15cc01f8839171203b40ee80ab01f20b0c00481990289004e03583190de21c0438280170e121b8c6d48dab1ac633d401982b11712246c9f7801280d7031c04a403fa26e00fa00bc02d0e12005c382808d00d61b8c0758033020a4ebc0478bae820b1bc4587406b822a005c41f808d0e0a1bc40354101802201743788319002503ae38086f11bcd0236378808c81b304544ce408d81b21c1400b808c81c7376c1bb40d986420254382801718f223f4055408d948204645d74017805a02349fe870501b2005c38080671619023e41c808f24910366361808d0e0a01ae18c806a811b005c384802d0ae61aa4382870106320c840c8808d012a14e441c80ab01b208ec0bb80f901ee505c16140d98c42023436180d906f203e407b82c301062c2c55f88c081b3390c41e40ab86421c14384920f249202ac066c1df046d02ae19081dd0d5203b441c86b30ae603e41618df91c7a09747234095864200b4055803e811b080451f408381820b4406f4017805a020c41c808d012a005a046c6b3285500e65a68b6f16e2464c5ba4017864206443828319002e1c24371808d087250049ef885102321fe401c8872811b02345bc80cd05722d5a066d3df10ae1ed49f5899c811b1b0c2d740838106444c0468709002e020c38286e300661ee4889865b00962d5c5c98ba123262e62041c0170e0a015a00bc02d0dc60c1c18c80171072483c92481dd0646023c38283212476020c0c840aba26e013a041c2b9007608041ce87ad0f6220443fc93df183e35d200bc3190d86005c382806b8106004e01680130e120ddc06193d6802f00b4371803f235e44dc35986a90642005c0c84013a2e6023c009402d8e020c7c035829f005a1c146d487890156033204fc09f12e5034e0898b4e81a315bc3e040cd813a2b7a062c9e3003a262a056ca0513ea0ac44f540ab8a72497a04fc9df057e285204ecda9057e33d2035c6f100d5026e5288ae081331a743a1406b86320264016831f0e0a36ac3718d630d3a03e41cb8adf0d661aa43808a0f1b5233d46ce896b0cb60ac4327884112361b1c6c693ef00d626a204cc31f005a1c145c4802d063e1c146d586e30af61c0418c8da91ac633d400e94091b1a214400d87f9183e3672046c6b300361f4a041d08500ba04a4008407f942e27e44ef8a1510e615248bc8c1e80fb025c11b407b96ba285203aca1510e6193c4ef404380862c32037c115173101865878115175d015e030805714b9018608a811912fd00b601687050dc61acc38083190642018407c839680c34ebc03083811bce2ebc01984ba80c350ac41c8483275e14e418380611f1212ac03780c115ca037407180a1053e01d45d68b5717422e642b489ee80eb444c1c080331bba372c6de8dd30f0e109c1ec92e080df0e049d785af28560de448d806f006635f41978d2a80c350ac03080c101f20372030c3810b5e0de448d806100df2eb45ab8ba116ce193c84840618176046451f943d13d100b601687050dc60c1c03087010de20c64190806f0322379c3cf8d7d1a561a7415882b712364fbc27c81f3073a047c3d68a3f102242147958dd280df1c14380806680d7210c21780f709f9019e08a8bac80c300b43828701161900b601687050dc61acc35486f10642064400b8060808f14aca24401786320c1c44880472226005c0339113079e) (ReplayFast.packedGroup 6 0x8c13b82cb020e0134951805501022ec45bd8a5f17522da403f82b0810302049678ba701064ea434e812114aa159c07f4081931e26844b480730562263202ad2af00aa046c6bb891b013e043202ac073013625ec96492cf0a46045c4c18c0f020225da011c057009a015406992a322da4c543848535082602041e68725133a008c1858eb481a701545d38067009a015402b808307024abc04ec3db17310156026805700aa0274951916d262a1c2429a841301021e6c1e680eb0226009657a8b0115da00942de8542813b015c0338055009a046c04e809f822602aa02ac057013e4a8c8b69315009a21cc29a848300aa26c205ac87300ab28fc4bf89e90c9e015204fc06700ae01340a3809b81a628ea03bc3db144d019e02b80670e1e01dc4ce93a7115101de033835900ae0f7416c942d06361c3c36e83a500e24b3c03b8d5125a101de08d934f013e29d41b24071828e21d2033c3dd285a1b741ac805705ca435c62192cf00ce246443a88a9255e4cfc0898ac080cf019c08d93a680cf051c4ce4057863649c4a1682cd27c20b6c1c0809b00ae0e941d7820f0d1a0134082806700e2246c0c6823d21261a849d14071923608f40388083048e04cc8494071847a0cec08d80732125015e04d831b27c20b6ca168381009a015c033c06716aa349c68592cb0039019e03380b507b6343202bc2db059a4f840828057021e03544af891b047a034c5d3933f00e201dc746410f9236378411e80d3021e00c45d3933f00ee3d7c1358f14821f2e9c086cdfd04f1034e039827d1335015e16d82cd27c2041414f810d014202bc48d823d00ae043c069811b0105034e3e480d31741043e03987c910e50436783864912360a7c11e810d00af015c08d8bac80af01cc5218057133e197c19e89a4821b148c086811b0106442441b881123b22eba086c073221220dc3c88811261a47644d04105a38e35da04dc31b285a4f8416d927d020a4af404d8d2509e227a204dc3dd05ae1b741d282db0de60b349f08fb30062026c48d823d1472043458d8bb900a62e52086d3b5013e09ac7af409b859a246c16b86dd074a1bcc1ee93e11f6600c443b811b163a2d1c0fc809a820b4f84a16934507ba0c6ca1682d70dba0e9437982cd27c2471c5eb8d33193e027c000809b8286026a080c56716c103fe2918a6114aa293495a849510950276089809c81df08f414340eb82262c3202aca27143e16f4013805481b34e9c4ce40b5816a27aa069c73907c5032e97b828a814b1a7432f80a4818b00c484540b582362d62056c6b1076d027e04f8cca8157032c58340a38156028c8e0815c8157028c73981531d01028e74b91c11ee5027e0fc8a38813b2c2452d801d15e5026e7d28f3a812b0f6c57a408f868e1dd2046c1431fb1020e5d7807f8dca2eb203dc5fb25e901d62f78d808087010c852406f8cae3c1a035c5d5100d019e2bd92e280af015c5214061987a30ec33a8c3880af28148ec89f480ab15a46a2404784be0692021c3a3127d01060028d42807f22c411588cc80771bfc2df4039861209d201ac3091a31000e001906680631b8c0014017831207cc00b402d8c1225c200dc0bf07ed005e2fd906b1e55005608d886c802703c4490400f822e228a002c31f00264b1400780050026005c00a877b003500a60178236803746dc56f916b003636345c48da9016a161c67a857101460afc8db8a131b3a00b46c293270c9e0fa46cb866b01fd006e8b58113171100560078005002e45ac00991b70af6482c37c91af0ef6005456b8aa712e62b8456a8ad915b6147424983c30075005600a8a09141628344c8887300f601d450a80b5007203fa00ac01b022600545c18b7f17162e144fb84890a5200ea00ac1131701003e00992c5000a004c00b8015001e00a48aa916b236e15ec57a897f22264c9c2c486cf090617e45868aed1602010c0188afc805346dc905885a801f00540078005002e45ac00991b70051003e00a8005002e45ac00991b70df246bc3bd800f023200d201dc64f24d100d652f8a5714b216445368a4b0c9e03ba00ac11f006a04540028015002e45ac5d08013002e00148b5801500762d5c05486cf0bf22674993850a807745ac0374015800a005c8b5801324161be443980150ef61a7c08a84cf133e265c4c9898b0c9e011c2b683d90c9a1f8430185f921c6263201cc66b158500d600985868037006c4ef40318786146c1ec8848805b33d46ce80a915bd006e0698aa6800b004c8aa8004802b04544ca400f82322952002c017002600148db8319063e003c8b791cb264e4b142818b0d1bce37746958dcb0152444c6d48dd31b7a116c08a85fb175a334414283f6801f004c00b8035000a0c7c00a8a29142a28fc8d78a210ece28fc4f591b7130202a40078d5f0b12472c3f084a90a061f5441a8a30802b004c00b8005236e00548b791cb264e140c18c831f1bce2c348898dcb1b52019c6e98dbd1afa03b41fb858f0132334200ac013002e00d400291b71452290c4c0831906420c7c50280ad0322285408a899f239603b42c7852d0a6a0f3c4ec887313fe2882002c31f006a005c00991b7002a0c64002801b222645bc99392c5005a01846d5402d8cb61b9c5c48adf1b3a36346c28cf51b2e02d43278ac28037004c00b8035002a0c6400292c5236e006c4d08983022a)) (q (ReplayFast.packedGroup 6 0x2ec074867101c9027601f89bd02da47644288795067a00b44da808f09c622c44db82a3028603ba03cc16d23b221443fc884f0b920efc2b28519007e046c0908079188e2cbc542853d03ba1d2452480a118ca027426d4079877e159428c865f02da0cf45b08495007e234446788d9077e159428c865f02da0cf45b080790242046c8ec8853232a03ac33a85f90fce138c03b88b123362c8a075c6750bf21f9c53c919b013f135c458407798a2138c03b408f92da0ac44db4057a1a214947d9403f91b200dc1df803f01fe00fc04f8101077d00fe047809f11b20e041df85190aca134c0b680ed1bda015c4b68a7d092e15fc3fe880110221fe48ec8c0114fe22c401f831306a20ec202bc3bf02420efc0b6808f0cb6015c4db408f813e0efc0b680d9020a03b46f6808f024226e44db82b1060226ea047c8d9013e0364075810501da37b43868381077e14642b2816d12da29f424b857f0ffa20448ec8a7f18920d3c1a8803f011e29e2082caa5077d04067158a4681ff045c71140eb81b2027c68783be81b300dc46c40d3a5ca0efa04fc8d9006e027c055cd07077d027e04f80ab016b21843618288815700dc4c3409f8d86027c05587e9166d02ae04f83bf0aca05b428c84970afe02ac59388010ff2292459240ab813e0efc2b2816d092e0e0416680ab06260d348b283b5007e2c9438683eb166d02ae1df8b29182a2cdc54183b91645027e1df856502da146424b857f0ffa20440768ded27c623240b691d91195027616d8649063e095a04dc117077d025615889ba811b421402e8011097e04a2041c661282501fe728869f05fd01de8cd88b080e709dc8854071901e1264458406b835206cc4664047a47a011c7d581a31eb9011e0cf81ab20710116092811d10b9008e057878c803f1ac47d94007803e0f9c8ae8e6e80070124011870f000e0f040018867120a04844414003863a001c011870f00620f0400182570caa02c4013c085004b011c130824b1df5008e0018985063a001c371804d000601c403593e10b124a8c2c38023076a120c3f783cf004a01148b1828f004e0b1c55982bb19b9009e8a18143004e3f146b4823d1a01011602285db00e628fc04182bb255901ce02285db058e020c05a4025808a176c4bf8025161901ae18e80070dc6000c936806b000e01dc055807f27464b8c03986e3063a000c1dd8023255e04848b18de50e8e355203bc0070dc60c7400183bb0c6201dc9f3865680ff001c03592e300e601c4371831d00060234055852b012a458c99d8023076a028419181211aee354c958928f00fd0256003806b02760236003806b25c60c74001807727ce195c12b4077800e1b8c001831d07760ed4035807106fe2b440d884ea80d70c7450380070dc601aa038c0070dc60c5418e806b80064f3a02bc5650f99001e18e8003130a01c4003877b0e060ed4035805706ae2e9a02bc003063a001c38183bb041e1dec03588ef00ae008c038863714b62d94157808c80d7015c001831d000e1c0c1dd86370006261403880d900af000c18e80070e060eec10780230ef601c44c28c1500ae23bc03593e303ba24ac900891a80d71dec4544057800e000c18e87030776008c4c2942d00ae3acc62881d722861d1c9008d7e80af000c18e8703077650b460a83b5041e027c1bf400780e2000c03b805700d602542b98b7d22da4c543848587043e1a3427d85010a06100c02280071d463b0c0b78e72812b01ac5d48b0922c63acc18082f880d74f844af405780ee015c0018985012a15cc5be916d262a4f8438492a30b0e087c34684fb0a02140c201804d008a0f3c012806b058e450c04140958702026a03bc0570006261403b933b12c601342bd8381013a048404a409d8af60e041ed914301424f9c4a487c91a1901de03888ad0af6000c4c28381009a027202bc07700e2000c4c2831d01a6450c51c93e10e124a8c2c3805712fd034e0018985133901c60018985063a03f406980eb0ef61c0c1dd83b5041e01c4a16837f182a046c966407181fa034c075831d00061c0c1da83bb041e1dec4c2942d06fe305403840eb8006261407f8101023637849f080ea820303fc0018985147d03fe00189850202041407f801d009a044c57a40ffa7c203fa082c101003a000c4c2804d144d040608d80778af601da04dc04d013503fe00e804d129501de00189850702013403b40d38de6000c18e83bb013f06c4503407780ee28fa04dc3db1b89020e0108ea102261c92035c0c70636000c2c3806b0045015e02b8a1e810314b41408eb1090610f203fc0b72581009e0a882af004e050c0228e7880d7054415780210881015e00180230fde0abc01384408047000c34683ba8007012418d802300ae1c0c04086c10be6015c16c831b0046458c38180810d8206c4989828f285a1c3c0358a39139a000c03f892b04720d9203fcbc5029a01fa040c2db01da1954872406b80ae0b6ca0f887680af0c6c938805704ee4a8c035895c80ff3d7c136904880d750b401191631d66015c13b810705ae4a8ca0f807300cf216c434887b056221aa02bc02322c60b940118eb326760c6c90793e727c2077406a83a7074a195c868806b177d008e18d9271004501562b385651291008e02b80230e1e0154454887d0242217202ac0230e1e015c55e811b028d008e0338057285a) (q (ReplayFast.packedGroup 6 0x10c48288fb000a0e12021c043000a24ec4b080f905dd010e1c282fb1242250c11e833d0ca641dc12f8f7880070c7c001403d9f0640540cc904a804306747ae40198b9a0602001c07b0006015c00c8021061a00f40378042807b000c02b83a9007a06a2010c019004201ea01bc77b27a100860108036807b0e9c0484037a84624b2010c00300ae00dc03f8707007a010c01b800300ae08ac1d280210496094c7a781a325ae3e32010c707006e000c02b92d72786281c45c892b126204bc01081a31efd010e001805700623e8484590290b6e09340cc83a5008500f601b80030079006603d82fb00e60064023806f1255011e0398707006e01ec0018057061a0e44018803d9826013a00cc7070006015c2bd8019061a00c41c84019803215ec383819480330bec01b86dd1262006496b8021806e21ac383800300ae06a4023822b0dca22e4497812f0782221c01e80211cd1006617d800300ae068c0cf801903523e8c7a3821b038a238a039c2fb00e624b2037c07b0e121c3c951868500dd01ce03d800300ae0c34045808f00e63ddc0d0900f0bee114498a803107220ebc048c6b104ad01ce047807b0006015c18682f10ca63e4c1d7825900e61a14798408f80f6000c02b830d200e3d441268259202e3c441d783910d0a00c2045c07b0006015c18681a90116401c7a8825b015a409a045d34105e23d940cc8f9280f7242403d942311f101ee0018057006e01ec46f821b00ff4b5c0d4407b806e219c0018057036a06240fa807b113a0194029833f1dba3b5c764822b074a200c45a407b806e219c38381dd2676220c3428121120901e6002878c80ef15dc34f80250caa2be42248321014d01ce01890b280c30b4412b403f80b6411c12e8f7080730c84005402d88a2162a005c16d077e002c463802d007215e40768057119a00fc092920f249202fc4e4836b06e20dcc4dd89b9047a01844e3853f0cc21bb403f4061877e015c4668125005a00e400589c9007e483c1b989b506e226e41b589bb064603b42bc88c702da148c34f805f11aa02bc299923e80bf0a8411e83090c9e2924277885880af002c46e8eb300732264055802d805a015c01683bf05123acc466812310fd00b646383bf02da00b44668061014202bc46a856500e603b49248289120e1034920805f0d3e232446582a10f9200e446d86490a7e198492786ed0d721a4430b861080e70efc01694191199018603088c70c9250ac46a864f077e00b4466811d11324fb446d4061877e00b4466811d001601cc0308d39285614cc35988dd113247f43c04061a2a60efc01688cd023a15ec030889901da49248d48e652482012c02f808b0cae42b4234909680e70efc01688cd023a1e3444c402d801623743b983530de60d641ee88c7063e01cc46a802d0fc21d040b688cb215a226446488c51fa240540e38d9880e70c7c463800b02da02bc7d986f311b9018600588dc80af308c1df402d877e05b43798056804b1a7c3768442801700943618289077e30340054025877e002c0908117005a23340b68987136e03b46f68301012a26e2005c87f005a233400588d5077e4f9c012811b1131009600588d5005a233456888c9005a233400588d523e22b440308e11017601cc4dd80e902da26ec8ec88510f2a197c00588d5015e26dc11e876305160c1c01240738cbe00b4466800b11aa47c456880af02da04c445888c7215a232c15180ca805b0efc0918125023a1b0c01680619132002c46a80af285614cc361857901da008c14486ad247d00fe46683bf024604944b6402d948e0a244b6400b805a226400588cd077e049405a402d8016233408e83be8017002c016803f077e018408d89bc80c3002c01f80371899002e016800b077e05b403082cd01824a7429e81af01be22c40508073253201dc08d89c70cb60af475c4077801601840d7802d0e620efa039c00b00c206bc0169219077d018600580610cc60b3c94080731515018601683bf022e018401683bf09a605b453d807716b629fa03bc65b0a321a7407483432812213c42887a10b921fe451b917f04de4a42039c09b00590186069802d8016458c59a800b22c600fc5959299166e01844c383bf00e61ffc2e4802d22c60efc16680c10a7a037c0508a37164901ce8b18987077e05b44228495091e2cb459787e7012101860059163006e2cd2016c121148d002ea1680d9007e0efc0b688c90cbe002c6208c391376046c5948079187a00b439b807b092a30ec03091030bf201443668853232a01dc039407b877e14642b2816d25ea17e440440798cbe0efc28c856502da123c03c834700f501e61df811b16523144039c12114fd002e464865f077e14642b284cf0ad605b48ec833d10a2214c42a8b610f2a1f6c03c848f090e27144df809d130e03b400580b300e631440474073807e26f4269809f12da02fc039409f807e26f4610809e80e701cc4db88b1054620c2059c0b309ea0424085805118560a3a005c3bf0aca1464464865f02da0cf45b08079091e15ac26791d910aa02744c3803f137a218c428838109a6116421680d10fda25b409380b3017a02e4628874d00e626dc00588b1047a04d40a18f3c813b1c7c05d80e9020611743e14079877e159428c865f02da0cf45b0848323b2213c34e803f099e15ac03c89c5138226f41f0809d130e) (ReplayFast.packedGroup 6 0x1a7c214892b120a0014027802d0dda008444782c9047a0314190800b007e22f416e807f006e401201fc1fd025e3d7c7a68037805e06244774021803e1bb40088905000a013c0638021006200940588fb28043000c00f80050022241406386ed0d3e10a4495802d0642002c08a88a901da48543b088ef123207cc0c4823d200a3fbc16f811f02ee21d4742822d019201dc0588f0e8023007c378803700810016001800510da24ec00f93af1112044c00188a300f21bc43424005800624ec002801f0042228c793801121e201aa010c00311f624ec00f804b004224d43aa86e30121008600292c500ae1a14783401f8042001400f86e3236e4b1402190fe803f000c030801f004200fc023807311f60014a118052804f009c04240539146014c032886d010224d408988890a722d4449e4081803a1dec4a04065843a24f2029c92111460014472837b00a6012c8898033126a24cc4a080990a6e351c49b405391ca228c436806500a6072c76782531dc901ce00180790d0a24f431d8839050202c2030c01f004200fc0238061000a07bc0398081011a21f48db8701011d023604688aa811f22b4a11806711410236382916f023e2172040c11500421dec0398047007e0084002801f03de020441c889300ce508c443408180e60084023803f003e07bc08c8097000a21e4033942310d501ce00f8021008e0184001889d0ef6242c37380331149018603081dd1106004408f886680cf1b9c18482b923da4f7a030c00500f203b4008868500ce015c87f806104ae20e4924920f05a218ec8ac40678022019c039407b85a60a62039c281000a008c29680790d0a03b42b980030ef601cc63186a504ae3ac4171844f24961c441fe83d080e70a040028023088e10c423690fd018621a408f888480cf0014001827b002201e407686850dc60184011877b227e0b8c033825706d2047c443406181da001400190ff2492483c0ef913f06ed004604480970021011e0108005003e000c486806100e603b4023913f1261011e4a1891f000a0ba401a837703be0234924804680e7247c0018943121a0014039893106f200d2039c005284501860018021003e01844578943022a22548db8ddb0dc6259c019811910f501860018943121a00149f780c300f203b496390fd0d0a011c41c8023037a015c030404790f6047c44a403f80420014001832305f600fc4868943126200d4194891f249622ba01fc021000a0c8c17d8003007e248419e83410686244447293ef114500fe002832305f60cd419b83310656238c45093ef121d0086001893b12c200844828003127600b44b0801f03de011c027803f00e612b41ce407384f624ec027896100620c8418c895d001624ac19788a901da01cc44791e72492077c1bb4073847a197c3ec87930f420bcc0c4811f11de087443a403f920a000c49d801f03de25840278919007e00c437383210632257c4ae800b12560b24331888f022a22a49f780c311de0a640c482d3117a08c409780d712a2185402dc5fb1eb1013e1838309284624aa01fc047005a0e743d687d5102200fa023c69b0d3a10a4495403f92324f744af82c9111e047c08a887511520a1406190fd11de498c028854d12a100b615080471231008619b8331065622a448c83631255007e027801f004203e40374021800624ec48280f901e644fc495830900421ac404a808f001608040fe81f310ea22f44ae88ef0c3218a40f580870305008601885b7011e002a00fc04f120a000c49d915312560c2400f83210016258401680f7004200fc02d86b5007a05cc79b8f0880b7013c48280031276454c4958309003e0c84005802d12c203dc010803f0d5e1b8c373895f12ba139c4ab92d700b6223c08a80a9115215e406b91a3028a37fc12d8dfa80b724ac4b0893b05921cf400d832f1151008635686b70d66411c02d825900421b9c1cd895f12ba382c70486890ac6191431f844725a900860108f72803f01bc7838031003d013e002806f009e03cc34286a700e6114422684fd0b0901ce002806f005a013c342870521e21a9c37180f3227e01ec3bd80a1053e000c039809b016207740408943126a32a44a0409b8ae6318c25187d281031dec4b1800500de43c42f28081023e25944a688910cb648ec9618958810321ac43d886f0cb64f7c961884f10e61f3c0404095a0823d8c12d906480e7000c4558073126a024600e894080e7046443b404f800a01bc00180790ef603ec02186b11e0e243447d890b113a44a400188a511f5010e0028037225900b6048800500de00b412b86b1006d009e0138208805b0244039800500de010c47b89ad012a00b42fb920b009d00b600188fb005a1144380883912160b144414095800a4bfc4844073800a11cc00592ff12120014037825700e60212048c0430006241449d8919008e022c190808fa5fe2572045c00b08e61c7407c86b70e45011e15c82b712be376c44740438006011c021800512760a8403fc00506420c64005892b047a1f12021c06f008e095c021827b000601fc49d82a108e6002c2f9895c80ff000c06d807b81f601ce358868480df06cc0d4800a80af1dec32b40478086000c48288fb008e0aac15688830d06242a023c005000609ec06d8473001601244338047227e23e2023c00304f623ec174837903ba047c44140438006)))) (q (q (ReplayFast.packedGroup 6 0xb8c27440458012000401a8d930aa2002c377801f000e001400180230cae356409682e1024a011411e82b30079011601b891710d207cc327822d20e500d600080090aa2002c34f86ef003e00b4003887d006a011432b903d2136062411e889b0c6a227a022c001003e1bbc003800509a214cc0578271008a01062bb8461000620b43ef912503e203848df40358c92193c0274009803e0ae40028523005a001c01a800910fa22bc32d93df10a21fe48bf80470fe5002600f8005000e00b401a83090572000401c8041112a008c32b895b0c9e049443d8009009223d400581f303122ad47db90011eb608b40ac88c2808300e400f82b9000a148c003865b00ce4f7c09288510ff245fc3f986490082216ca158872808307bc076801f00060124005808b03e60104995836d120e0b8a01ac2b908c215ec45088871262008c32d89290aca193c5d186e1024a028443591a90096118a00fc005006a007a027d42b114d011ea1788a680832204a1588ec80730c8c1928327065600dc9078894806f47fc44292dd11c100b608e80048003000401b402b8e461acc138400180560014000802c80530494434400180520004002800300720ba44b18ddb0036049443b4029800a00e405f80050af6000400186690e260ba42bc8007241e492419180230cae04b4868832100521564092887700360174931829305a207c403882330146019c4614029a1a20c840059249241e03b42bc86b90bee012c066803d02e603e4700915e8047492407680bf0af2134429984e5285602bc01186ad01ba0c8404385a28003001400185770d3e0004014811d115647fc0768c63024601044484043824a216a020c0bf015e28d4a0893fe807f04944354029805200ae230892c8053000432b80050052148c003890912b2193c08e88ab23fe246c192823d00be42441b988f08053258c000c005249e00fc308800108c2049408e812310d6228428688868003010401f8007000a000c014890906120002014d24f0c221bb4190800b03e6062480180290466481c02583d10bee40c481c807d0112024c81a8edf1d16048c01540258dda139c02180248083493c01f861100820012021c0f500ed0106092811d0246219444d850d1101000637680050af6000201fd215006f001408e88aa800f0e6c0034011860e0c3c996800a800f001437586e9000e004401b8461126100de230869f125a34c44974011800e001400186eb0dd200444b3896323c6047445640118dd2004408e8123112a485443e401185d2376c374811d024a002445788ab0cc24492004c0ed25ba241c43d4007800a1bac37486e30006002447a88f311be23c42bb869f0cc2493c2308551232e238c005801123fe2384150823d0246220492486f500d222cc0978f751c1a001c7af40118cc2226c88e81151bb62202004c0050dd20024008811d115d004600882e90012001437586e300061a7c08e8123115622b443e86611bb6447200fc11d11390046004800508c204744504009800a1bac3748461006e002447c801f003a24bc2a882a10cc2493c8cb800b007e23e42bc86e3000a492492a80691172050c0978f3f1e76380c003c1f10c46189c2be800680130014016803723fe00440768579000a1bac371857b061208f4018891d12360c8433091970d3e002c0c480092346010437a812311090106004800b000622dc15a812f1e9e3d2c79c82df0d1208c40f88f5502ca39a201bc011000a1ba42308303121a24c411e891f1bb6082a008c0050dd211842bd800300220c0c486893106120c9c0188321001606248048f4d06ee04bc061866300f6230a008c011000a1ba423086eb006e007c00e892f028622e437a803f8246221a01bc0050af600d41848031064e1bac0018321001606247f7803712c600a411983d70073048c4484037800a15ec018832100163d340978fef23fe1bac01b891d116e493c8cb822d0c4e2454434848f201500de7f79009000a15ec01891ff0dd61b8c00182a1200a04942be900b0c4e493c42691ef10f203e43ef4035800a00b60ee81231105004600286e908c23ec4008890d121223e42a880218312002a00ec93123fe243a008cfb1000a1ba4008801d003f2594078892c803b00147d88f3d072a3ee42bd80310afa3f2c3198fcf034200e2008c57b0612062401c8030800b00444828005003e00844af801d123219948ff88a9005a0a6408a888f05a222f401a80e7023221d201ac69f085224ac01a836f11de47fc454804f0dc600c4871832112ba002c3028189025e254403680591d9100b600f80050022007448c91ff005a22a201ad1ff1152199414e802d8182286a00ec0110042257c001801f0d3e10a44958905000a013c016827b047a00dc0058321009a154401890071f8e422c83a803512961cd4171801d210e22a40e492dd11dd00de00889050006007c34f8429125608f413d8021000a00b401f8037117a0b8425c403f80222414001801f0d3e10a4495823d04f600844af8005005a1f14171803f11de07cc0c48fee807f08f4823819725ba22a499f811900a221d40f5804b0c0e17da01bc037042e257201bc1ef12560c9411e827b12be013c01688ef031227cc985900505e647bc1ba817902ee1e8c3d287a1249240343c591950f5e01441ce81d90dc619b42fc882f156e1b62010c011003e) (ReplayFast.packedGroup 5 0x376c6b7400986460d0c8c78942800f00040028003000e222400780010006001400486e5128619a449e88fb000e222415f91ff0026478c48882e311ca154411e8021200900260008003000a23ec00388890012045c64d88a308c2248415f8669024221b4024800b00222444171823d025a3dd480281a120f61ad412b40118006000447d91ff018600442c7894324c6239449b8615031217ec808825b1eb10026000800308c224840038889000a1924004800f0023000c00088fb000e222415f80050a4619a48ff89430cb61a743f986c7106e17e440886c925260c8c472829503d20b9c10b893c80131924001800111f6001c44482bf000a148c334891105c62b4c11e9005106e41fc3c886b325620bb483a40078cd2000c00088fb000a001c00480110046195a008d42b1272483c1918461124200444a1865b0a92213c42885c90ff228dc8bf80a104d20a7c015401188c22484a1589390c9e47fc96e891111ca1f2411e82552112404c19080208013000c0008005000e19a447d86e5127a250c6c991e300261544011891111ca002c49c8657047a06243279012800f00040018005000e1b944a18669127a228c0048657002a14cc05784d108c2000c3ef8041231a4492004c00100060014003893d0dca250c2a8800b08c22484451869f0dc6148c47d942b1ab21ae449c80550c9e15f408d886d0012244489282a70fbe02843b44009a1c61f2c30d88e5031240ca003c0030002228c00280330029000600081230009000600f8001000e000c01680090dfe004443e84611bb6228444f8325047a424c1bc808306e9004600080090dfe007c00380110106364c00b801d0aa2002a00ec01d025e00a437a8881096e2212014c8b3096e22da00ecf831eba08f40c48036802f020c07886c30dfe007444388e30aa21bd400588b9028604bc7a4401180120014001801108c2221c6ed801b007d004601c801f06120ba400080090dfe001c002800301da004400580170086225400f8001000e035c4468029110218544e54029a6560db410e8885047a00f200bc00b05d249249078ddb06ee006c0ef803d047a00a2008c0010dfe007c00380030be60c8485990d100de195410880e321fd0026016801f0002001c0028461001224bc4568893007200444b38017001601240928878802f1a7492480510002001c002812510f2035c4698955002e23ca008c461125e1bbc2a891e31b26002c47984b712390026230802d003e000400380050a46002436186ef0d3e1544008800b006a2284443801d23c6483c01188e3064624a40f9864f10b100d600080090dde007c15c8007000600d46c98045110a)) (q (ReplayFast.packedGroup 4 0x5611e82a32402050c06a8f3d050e39dc0b487770f2d002e47280bf0f1a399419091a90cee002c45d82310f39004e00280030002004449c85190012228c64d800f122223ec2308921047a001c4a0888901620a940548f0f1e1637ec78d82df00261984376921511ca071c0c48ec5001601343f54013922202dc1528921047a250c32f833d05163c7c3cc8377127a063c2e6821725fa033a008c003000200142308921001e2444003894111f6195469c84e71112004c4a182b100221b8c183830d127a1b042f9800a8027000c0008007128214c469c8655001e33bc01240118af60ac407c8030801300040018461001e001c4a088fb000a002449c8d391add0026490800901d203f4488823d00260054008894306f21a740528f7905ee099c03a401592420c3400580490029004e07e8911124208f405080a91112004c183825504d6009c34493651e7a3df416e837506f222ec017815f1ebd004e490800901fa244411e801112860de412280a4802303f42bd918f0cc21bb41ba9125018a00bc190800b0236411c9a9886c801f000c000800f08c22482007c0010006001c4a08ddb1112198c47d8005001e228c8ff80c305320a74169836d11760044090886c802323944a1804924c6002c49b8615031204bc02d400f800a000400180071282) (q (ReplayFast.packedGroup 2 0x2c4a1801b06ee197c43681e500c6077c49b848f16c224f4371800d052e1a04344803b1c9a4682006c0010006001c4a080130012228c907924908c2003c47d89111242002c1bb81df127a005445d801b0a7e4914006815a802b0b7400c400ba4920144907832325ba493c47285f90016005445d86f51279) (ReplayFast.packedGroup 1 0xc0008007128223ec002800f12221184490823d0012228c2bc8011127214642b280130a7e02fc90792490646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33044 : (runProg 6 (evenMask 217) (s33044,get4 s33044 0) p33044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h90 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u62 := (R u126 Z3158 126)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s33044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7576 u85 85),(R u1 Z3 1)⟩,⟨Z1215,Z4854,Z1215,Z1215⟩,⟨Z1867,(R Z5404 u56 56),Z1867,Z1867⟩,⟨(R Z2811 u56 56),Z6230,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z372,(R u81 Z4066 81),(R Z7697 u89 89),Z372⟩,⟨Z1371,Z4957,Z1371,Z1371⟩,⟨Z2048,(R Z5511 u90 90),Z2048,Z2048⟩,⟨Z3087,(R Z6805 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u16 Z732 16),(R (R u81 Z4442 81) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1516 u85 85),(R Z5043 u56 56),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u107 Z2229 107),(R (R Z5621 u56 56) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3302 126),(R Z7194 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4748,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1625,Z5269,Z1625,Z1625⟩,⟨Z2478,Z5754,Z2478,Z2478⟩,⟨Z3553,(R (R Z7442 u82 82) u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3811,(R Z7600 u85 85),Z158⟩,⟨Z1240,Z4873,Z1240,Z1240⟩,⟨Z1888,(R Z5432 u90 90),Z1888,Z1888⟩,⟨Z2872,(R Z6402 u85 85),Z2872,Z2872⟩⟩,⟨⟨Z459,(R u81 Z4210 81),Z7737,Z459⟩,⟨Z1414,Z4978,Z1414,Z1414⟩,⟨Z2079,(R Z5538 u56 56),Z2079,Z2079⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6843,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u16 Z795 16),(R u81 Z4514 81),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5207,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u43 Z2247 43),(R Z5640 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3328,(R Z7242 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1102,Z4783,Z1102,Z1102⟩,⟨Z1653,(R Z5299 u56 56),Z1653,Z1653⟩,⟨(R u49 Z2526 49),Z5778,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z7460 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3863,(R Z7634 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨Z1267,(R Z4900 u56 56),Z1267,Z1267⟩,⟨(R Z1968 u6 6),(R Z5460 u56 56),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2890,Z6460,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z548 107),(R u81 Z4302 81),Z7784,(R u107 Z548 107)⟩,⟨Z1430,Z5001,Z1430,Z1430⟩,⟨Z2096,(R Z5568 u56 56),Z2096,Z2096⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6873,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z908 u17 17),(R u81 Z4578 81),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1587,Z5225,Z1587,Z1587⟩,⟨(R u45 Z2297 45),(R Z5668 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3460,(R (R Z7402 u82 82) u83 83),Z3460,Z3460⟩⟩,⟨⟨Z1155,Z4806,Z1155,Z1155⟩,⟨Z1731,(R Z5343 u90 90),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R Z5819 u56 56),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3644,(R Z7507 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z336,(R u81 Z3990 81),Z7656,Z336⟩,⟨Z1319,Z4936,Z1319,Z1319⟩,⟨Z2017,Z5489,Z2017,Z2017⟩,⟨(R u107 Z3031 107),Z6739,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z615,(R u81 Z4374 81),Z615,Z615⟩,⟨(R Z1461 u90 90),Z5018,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2201,(R Z5598 u90 90),Z2201,Z2201⟩,⟨Z3263,Z7109,Z3263,Z3263⟩⟩,⟨⟨Z997,(R u81 Z4706 81),Z997,Z997⟩,⟨Z1609,Z5250,Z1609,Z1609⟩,⟨(R u109 Z2327 109),Z5712,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3501,(R Z7424 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z1183,(R Z4829 u90 90),Z1183,Z1183⟩,⟨(R u107 Z1815 107),Z5376,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),(R Z5863 u56 56),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3707,(R Z7534 u83 83),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R (R Z7580 u85 85) u89 89),(R u1 Z9 1)⟩,⟨(R Z1226 u56 56),Z4859,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1875,(R Z5412 u56 56),Z1875,Z1875⟩,⟨Z2823,(R Z6302 u82 82),Z2823,Z2823⟩⟩,⟨⟨(R u70 Z382 70),(R u81 Z4082 81),(R Z7703 u89 89),(R u70 Z382 70)⟩,⟨Z1382,Z4961,Z1382,Z1382⟩,⟨Z2053,(R Z5516 u90 90),Z2053,Z2053⟩,⟨Z3093,(R Z6812 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R Z772 u80 80),(R (R u81 (R Z4454 u56 56) 81) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1520,Z5048,Z1520,Z1520⟩,⟨(R u107 Z2234 107),(R Z5626 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3306 126),(R Z7201 u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1044,Z4770,Z1044,Z1044⟩,⟨(R u16 Z1631 16),(R Z5273 u56 56),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2485 u80 80) u110 110),Z5762,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3564,(R Z7447 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z162,Z3820,(R Z7604 u85 85),Z162⟩,⟨Z1244,Z4880,Z1244,Z1244⟩,⟨(R u45 Z1898 45),(R Z5437 u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2877,(R Z6414 u85 85),Z2877,Z2877⟩⟩,⟨⟨Z475,(R u81 Z4234 81),Z7768,Z475⟩,⟨Z1418,(R Z4982 u90 90),Z1418,Z1418⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨(R u126 Z3188 126),Z6851,(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R u81 Z4530 81),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1575,Z5211,Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R Z5646 u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3353,Z7249,Z3353,Z3353⟩⟩,⟨⟨Z1110,Z4790,Z1110,Z1110⟩,⟨Z1660,Z5304,Z1660,Z1660⟩,⟨(R u49 Z2531 49),(R Z5783 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3599,(R Z7484 u82 82),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z3875,(R Z7641 u89 89),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1279 u17 17),Z4923,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨Z2946,Z6490,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z576 16),(R u81 Z4322 81),Z7790,(R u16 Z576 16)⟩,⟨Z1434,Z5005,Z1434,Z1434⟩,⟨Z2100,Z5576,Z2100,Z2100⟩,⟨Z3234,(R (R Z7069 u82 82) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R Z958 u17 17),(R u81 Z4626 81),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1591,Z5232,Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R Z5676 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,(R (R Z7410 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z1161,Z4812,Z1161,Z1161⟩,⟨Z1756,(R Z5349 u90 90),Z1756,Z1756⟩,⟨(R Z2654 u56 56),Z5831,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3654,(R (R Z7514 u83 83) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 Z4002 81),Z7667,(R (R Z349 u67 67) u69 69)⟩,⟨Z1323,Z4943,Z1323,Z1323⟩,⟨Z2022,Z5494,Z2022,Z2022⟩,⟨Z3052,(R (R Z6780 u82 82) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z634 45),(R u81 Z4390 81),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z5023,Z1466,Z1466⟩,⟨(R Z2206 u110 110),(R Z5607 u90 90),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3274,Z7137,Z3274,Z3274⟩⟩,⟨⟨Z1001,Z4734,Z1001,Z1001⟩,⟨Z1613,Z5255,Z1613,Z1613⟩,⟨(R u45 Z2334 45),(R Z5721 u56 56),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3519,(R Z7428 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z4834 u56 56) u90 90),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1841,Z5381,Z1841,Z1841⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z5903 u85 85),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,⟨Z3715,(R Z7545 u83 83),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7585 u85 85) u89 89),(R u1 Z43 1)⟩,⟨Z1231,Z4863,Z1231,Z1231⟩,⟨Z1879,Z5420,Z1879,Z1879⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6316 u82 82),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z389,(R u81 (R Z4106 u56 56) 81),(R Z7710 u89 89),Z389⟩,⟨Z1392,(R Z4966 u90 90),Z1392,Z1392⟩,⟨Z2060,Z5521,Z2060,Z2060⟩,⟨Z3099,Z6823,Z3099,Z3099⟩⟩,⟨⟨Z776,(R u81 Z4474 81),Z776,Z776⟩,⟨(R (R Z1543 u14 14) u62 62),Z5194,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2239 107),(R Z5631 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3310,(R Z7218 u85 85),Z3310,Z3310⟩⟩,⟨⟨(R Z1064 u17 17),Z4774,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u16 Z1637 16),Z5280,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2492 49),Z5767,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3572,(R Z7452 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z166,Z3830,(R Z7617 u85 85),Z166⟩,⟨Z1248,Z4886,Z1248,Z1248⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),(R Z5442 u90 90),(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,⟨Z2881,(R Z6426 u85 85),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u81 Z4254 81),Z7773,(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1422,(R (R Z4987 u56 56) u90 90),Z1422,Z1422⟩,⟨Z2087,Z5550,Z2087,Z2087⟩,⟨(R u126 Z3195 126),Z6857,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z895,(R u81 Z4550 81),Z895,Z895⟩,⟨Z1579,Z5216,Z1579,Z1579⟩,⟨(R u107 Z2271 107),Z5653,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3395,Z7257,Z3395,Z3395⟩⟩,⟨⟨(R u70 Z1137 70),(R Z4795 u56 56),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1672 u80 80),Z5311,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2579 49),(R Z5798 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,(R (R (R Z7490 u83 83) u85 85) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z300,Z3883,Z7647,Z300⟩,⟨Z1311,Z4927,Z1311,Z1311⟩,⟨(R u70 Z1985 70),Z5480,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2968 u62 62),(R Z6530 u89 89),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z594,(R u81 Z4338 81),Z7796,Z594⟩,⟨Z1447,Z5009,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5581 u56 56),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3246,(R (R Z7082 u83 83) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z989,(R u81 Z4654 81),Z989,Z989⟩,⟨Z1601,(R Z5238 u90 90),Z1601,Z1601⟩,⟨(R u45 Z2312 45),(R Z5694 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,(R (R Z7414 u82 82) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1165,Z4817,Z1165,Z1165⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),Z5358,(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨Z2674,(R Z5843 u56 56),Z2674,Z2674⟩,⟨Z3674,(R (R Z7521 u83 83) u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u16 Z358 16),(R u81 Z4022 81),Z7683,(R u16 Z358 16)⟩,⟨Z1327,Z4947,Z1327,Z1327⟩,⟨Z2032,(R Z5499 u56 56),Z2032,Z2032⟩,⟨Z3073,(R Z6788 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u109 Z660 109),(R u81 (R Z4406 u56 56) 81),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5028,Z1477,Z1477⟩,⟨(R u43 Z2214 43),(R Z5611 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3293 126),Z7141,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1005,Z4740,Z1005,Z1005⟩,⟨Z1617,Z5260,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5734 u56 56),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3536,(R Z7432 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z1202,Z4844,Z1202,Z1202⟩,⟨Z1853,(R Z5386 u56 56),Z1853,Z1853⟩,⟨(R u126 Z2774 126),Z6134,(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z3721,(R Z7568 u85 85),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3797,(R Z7593 u85 85),(R u1 Z91 1)⟩,⟨Z1235,Z4869,Z1235,Z1235⟩,⟨Z1884,Z5425,Z1884,Z1884⟩,⟨Z2868,(R Z6354 u83 83),Z2868,Z2868⟩⟩,⟨⟨Z398,(R u81 Z4194 81),(R Z7726 u89 89),Z398⟩,⟨(R (R Z1410 u83 83) u89 89),Z4971,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2074 u56 56),Z5531,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z3104,(R Z6833 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u16 Z785 16),(R u81 Z4494 81),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5202,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u43 Z2243 43),(R Z5635 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3322,Z7234,Z3322,Z3322⟩⟩,⟨⟨Z1096,Z4778,Z1096,Z1096⟩,⟨(R u16 Z1644 16),(R Z5288 u56 56),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 (R Z2505 u17 17) 49),Z5773,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩,⟨Z3578,(R Z7456 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z186,Z3859,(R Z7629 u85 85),Z186⟩,⟨Z1252,(R Z4894 u56 56),Z1252,Z1252⟩,⟨Z1964,Z5455,Z1964,Z1964⟩,⟨Z2885,(R Z6442 u85 85),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z528 43),(R u81 Z4270 81),Z7779,(R u43 Z528 43)⟩,⟨Z1426,Z4996,Z1426,Z1426⟩,⟨Z2092,Z5561,Z2092,Z2092⟩,⟨(R u126 (R Z3205 u110 110) 126),Z6869,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R Z904 u17 17),(R u81 Z4566 81),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1583,Z5221,Z1583,Z1583⟩,⟨(R u107 Z2275 107),Z5663,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3434,(R (R (R Z7398 u82 82) u83 83) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z1151,Z4801,Z1151,Z1151⟩,⟨(R Z1676 u80 80),Z5335,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2628,Z5808,Z2628,Z2628⟩,⟨Z3633,(R (R Z7501 u83 83) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z320,(R u81 Z3955 81),Z7652,Z320⟩,⟨Z1315,Z4931,Z1315,Z1315⟩,⟨Z1997,(R Z5484 u56 56),Z1997,Z1997⟩,⟨Z2999,Z6598,Z2999,Z2999⟩⟩,⟨⟨Z611,(R u81 (R Z4354 u56 56) 81),Z611,Z611⟩,⟨Z1457,Z5014,Z1457,Z1457⟩,⟨Z2177,(R Z5593 u90 90),Z2177,Z2177⟩,⟨Z3258,(R Z7097 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z993,(R u81 (R Z4678 u56 56) 81),Z993,Z993⟩,⟨Z1605,(R Z5244 u90 90),Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R Z5704 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3495,(R (R Z7420 u82 82) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z1172,Z4823,Z1172,Z1172⟩,⟨(R u43 Z1789 43),Z5372,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2678 u114 114) u115 115),Z5854,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3683,(R Z7530 u83 83),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),(R u81 Z4038 81),(R Z7691 u89 89),(R u16 Z362 16)⟩,⟨Z1333,Z4952,Z1333,Z1333⟩,⟨Z2043,(R Z5505 u56 56),Z2043,Z2043⟩,⟨Z3077,(R Z6796 u83 83),Z3077,Z3077⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R u81 Z4426 81) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1490,Z5035,Z1490,Z1490⟩,⟨(R u43 Z2225 43),(R Z5616 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3298,(R Z7190 u82 82),Z3298,Z3298⟩⟩,⟨⟨Z1033,Z4744,Z1033,Z1033⟩,⟨Z1621,(R Z5264 u56 56),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5744,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3542,(R (R Z7436 u82 82) u89 89),Z3542,Z3542⟩⟩,⟨⟨Z1207,Z4849,Z1207,Z1207⟩,⟨Z1862,Z5396,Z1862,Z1862⟩,⟨Z2787,Z6186,Z2787,Z2787⟩,⟨Z3739,(R Z7572 u85 85),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7577 u85 85),(R u1 Z4 1)⟩,⟨Z1218,(R Z4855 u56 56),Z1218,Z1218⟩,⟨Z1869,(R Z5408 u56 56),Z1869,Z1869⟩,⟨(R Z2812 u56 56),(R (R Z6294 u82 82) u83 83),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R u81 Z4070 81) u90 90),(R Z7700 u89 89),(R u16 Z373 16)⟩,⟨Z1374,Z4958,Z1374,Z1374⟩,⟨Z2049,(R Z5512 u90 90),Z2049,Z2049⟩,⟨Z3089,(R Z6806 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z750,(R (R u81 Z4446 81) u90 90),Z750,Z750⟩,⟨(R (R Z1517 u85 85) u89 89),Z5044,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u107 Z2230 107),(R Z5622 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3303 126),(R Z7196 u82 82),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4750,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1627,Z5270,Z1627,Z1627⟩,⟨(R Z2482 u110 110),Z5756,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3557,(R (R Z7443 u82 82) u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z159,Z3813,(R Z7601 u85 85),Z159⟩,⟨Z1241,Z4875,Z1241,Z1241⟩,⟨Z1889,(R Z5434 u90 90),Z1889,Z1889⟩,⟨Z2873,(R Z6404 u85 85),Z2873,Z2873⟩⟩,⟨⟨Z463,(R u81 Z4214 81),Z7739,Z463⟩,⟨Z1415,(R Z4979 u90 90),Z1415,Z1415⟩,⟨Z2080,Z5539,Z2080,Z2080⟩,⟨(R u109 Z3147 109),Z6847,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z796 16),(R u81 Z4518 81),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1572,Z5208,Z1572,Z1572⟩,⟨(R u43 Z2248 43),(R Z5642 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3335,(R Z7246 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1104,Z4787,Z1104,Z1104⟩,⟨Z1655,Z5300,Z1655,Z1655⟩,⟨(R u49 Z2528 49),(R Z5779 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,(R Z7464 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3864,(R Z7635 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1275 u17 17),Z4902,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R Z1969 u6 6),Z5461,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2891,Z6462,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z557 107),(R u81 Z4310 81),Z7786,(R u107 Z557 107)⟩,⟨Z1431,Z5002,Z1431,Z1431⟩,⟨Z2097,Z5571,Z2097,Z2097⟩,⟨Z3211,Z6877,Z3211,Z3211⟩⟩,⟨⟨Z941,(R u81 Z4586 81),Z941,Z941⟩,⟨Z1588,Z5226,Z1588,Z1588⟩,⟨(R u45 Z2298 45),Z5669,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3462,(R (R Z7405 u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨Z1158,Z4808,Z1158,Z1158⟩,⟨Z1742,(R Z5344 u90 90),Z1742,Z1742⟩,⟨(R Z2651 u56 56),Z5823,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3645,(R Z7511 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z346,Z3991,Z7657,Z346⟩,⟨Z1320,Z4938,Z1320,Z1320⟩,⟨Z2018,(R Z5490 u56 56),Z2018,Z2018⟩,⟨(R u107 Z3035 107),Z6742,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z616 u80 80),(R u81 Z4378 81),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u90 90),Z5020,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R Z2202 u110 110),(R Z5601 u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3264,(R Z7118 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z998,(R u81 (R Z4710 u56 56) 81),Z998,Z998⟩,⟨Z1610,Z5252,Z1610,Z1610⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5713 u56 56),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3503,(R Z7425 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z1184,(R Z4830 u90 90),Z1184,Z1184⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),Z5377,(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2700 49),(R Z5865 u56 56),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3708,(R Z7535 u83 83),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3767,(R (R Z7582 u85 85) u89 89),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1227 u56 56),Z4860,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1876,(R Z5414 u56 56),Z1876,Z1876⟩,⟨Z2833,(R Z6304 u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u70 Z383 70),(R u81 Z4086 81),(R Z7704 u89 89),(R u70 Z383 70)⟩,⟨Z1383,(R Z4962 u56 56),Z1383,Z1383⟩,⟨Z2054,(R (R Z5517 u56 56) u90 90),Z2054,Z2054⟩,⟨Z3094,(R Z6817 u85 85),Z3094,Z3094⟩⟩,⟨⟨(R Z773 u80 80),(R (R u81 Z4458 81) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1521,Z5050,Z1521,Z1521⟩,⟨(R u107 Z2235 107),(R Z5627 u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3307,(R (R Z7204 u83 83) u89 89),Z3307,Z3307⟩⟩,⟨⟨Z1050,(R Z4771 u90 90),Z1050,Z1050⟩,⟨Z1632,Z5274,Z1632,Z1632⟩,⟨(R Z2486 u80 80),Z5763,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3566,(R Z7448 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,Z3821,(R Z7607 u85 85),Z163⟩,⟨Z1245,Z4882,Z1245,Z1245⟩,⟨(R u45 Z1899 45),(R Z5438 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2878,(R Z6416 u85 85),Z2878,Z2878⟩⟩,⟨⟨(R Z484 u14 14),(R u81 (R Z4238 u56 56) 81),Z7770,(R Z484 u14 14)⟩,⟨Z1419,(R Z4983 u90 90),Z1419,Z1419⟩,⟨Z2084,Z5546,Z2084,Z2084⟩,⟨(R u126 Z3189 126),Z6852,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R u81 Z4534 81),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1576,Z5213,Z1576,Z1576⟩,⟨(R u43 Z2252 43),(R (R Z5647 u56 56) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3357,Z7251,Z3357,Z3357⟩⟩,⟨⟨Z1113,Z4792,Z1113,Z1113⟩,⟨Z1662,Z5306,Z1662,Z1662⟩,⟨(R u49 Z2532 49),(R Z5785 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R Z7485 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z3880,(R Z7642 u89 89),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1308,(R Z4924 u90 90),Z1308,Z1308⟩,⟨(R u70 Z1976 70),Z5476,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2949,Z6492,Z2949,Z2949⟩⟩,⟨⟨(R u16 Z577 16),(R u81 Z4326 81),Z7791,(R u16 Z577 16)⟩,⟨Z1444,Z5006,Z1444,Z1444⟩,⟨Z2101,(R Z5577 u56 56),Z2101,Z2101⟩,⟨Z3235,(R Z7070 u82 82),Z3235,Z3235⟩⟩,⟨⟨(R Z959 u17 17),(R u81 Z4630 81),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1592,Z5234,Z1592,Z1592⟩,⟨(R u45 Z2307 45),Z5682,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3469,(R (R Z7411 u82 82) u85 85),Z3469,Z3469⟩⟩,⟨⟨Z1162,(R Z4813 u90 90),Z1162,Z1162⟩,⟨Z1768,(R Z5351 u90 90),Z1768,Z1768⟩,⟨Z2671,(R Z5832 u56 56),Z2671,Z2671⟩,⟨Z3656,(R (R Z7516 u83 83) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R u81 Z4006 81),Z7669,(R Z350 u69 69)⟩,⟨Z1324,Z4944,Z1324,Z1324⟩,⟨Z2025,(R Z5495 u56 56),Z2025,Z2025⟩,⟨Z3057,(R Z6781 u82 82),Z3057,Z3057⟩⟩,⟨⟨(R u45 Z638 45),(R u81 Z4394 81),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1467,Z5024,Z1467,Z1467⟩,⟨(R u43 Z2211 43),(R Z5608 u90 90),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3283,Z7138,Z3283,Z3283⟩⟩,⟨⟨Z1002,Z4735,Z1002,Z1002⟩,⟨Z1614,Z5257,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5727,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3521,(R Z7429 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4835 u90 90),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1847,Z5382,Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R Z5978 u85 85),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3716,(R Z7552 u83 83),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z7586 u85 85) u89 89),(R u1 Z44 1)⟩,⟨Z1232,(R Z4864 u56 56),Z1232,Z1232⟩,⟨Z1880,Z5422,Z1880,Z1880⟩,⟨(R Z2838 u115 115),(R Z6342 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u70 Z391 70),(R u81 Z4110 81),(R Z7711 u89 89),(R u70 Z391 70)⟩,⟨Z1393,Z4967,Z1393,Z1393⟩,⟨Z2062,Z5522,Z2062,Z2062⟩,⟨Z3100,Z6824,Z3100,Z3100⟩⟩,⟨⟨(R u16 Z782 16),(R u81 Z4478 81),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u78 Z1548 78),(R Z5195 u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2240 107),(R Z5632 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3315,(R Z7223 u85 85),Z3315,Z3315⟩⟩,⟨⟨(R Z1065 u17 17),Z4775,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u16 Z1639 16),(R Z5281 u56 56),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2495 49),Z5768,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3574,(R Z7453 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z167,Z3847,(R Z7621 u85 85),Z167⟩,⟨Z1249,Z4888,Z1249,Z1249⟩,⟨Z1943,Z5443,Z1943,Z1943⟩,⟨Z2882,(R Z6430 u85 85),Z2882,Z2882⟩⟩,⟨⟨Z512,(R u81 Z4258 81),Z7775,Z512⟩,⟨Z1423,(R Z4988 u90 90),Z1423,Z1423⟩,⟨Z2089,Z5554,Z2089,Z2089⟩,⟨(R u126 Z3197 126),Z6863,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z896,(R u81 Z4554 81),Z896,Z896⟩,⟨Z1580,Z5217,Z1580,Z1580⟩,⟨(R u107 Z2272 107),Z5658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3417,Z7263,Z3417,Z3417⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4798,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1673,Z5328,Z1673,Z1673⟩,⟨(R u49 Z2588 49),Z5802,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,(R (R Z7491 u83 83) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z308,Z3884,Z7648,Z308⟩,⟨Z1312,Z4928,Z1312,Z1312⟩,⟨(R u70 Z1988 70),Z5481,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2971 u62 62),Z6578,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z599,(R u81 Z4342 81),Z7826,Z599⟩,⟨Z1448,Z5011,Z1448,Z1448⟩,⟨Z2155,(R Z5583 u56 56),Z2155,Z2155⟩,⟨Z3250,(R Z7083 u83 83),Z3250,Z3250⟩⟩,⟨⟨Z990,(R u81 (R Z4658 u56 56) 81),Z990,Z990⟩,⟨Z1602,(R Z5239 u90 90),Z1602,Z1602⟩,⟨(R u109 Z2320 109),(R Z5698 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3489,(R (R Z7417 u82 82) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z1166,Z4818,Z1166,Z1166⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),Z5362,(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z5847 u56 56),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3675,(R Z7522 u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z359,(R u81 Z4026 81),Z7687,Z359⟩,⟨Z1328,(R Z4948 u56 56),Z1328,Z1328⟩,⟨Z2035,Z5500,Z2035,Z2035⟩,⟨Z3074,(R Z6792 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R u81 Z4410 81),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1487,Z5031,Z1487,Z1487⟩,⟨(R u43 Z2222 43),(R Z5612 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z3294 126),Z7142,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1007,Z4741,Z1007,Z1007⟩,⟨Z1618,Z5261,Z1618,Z1618⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5738,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3538,(R Z7433 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z1203,(R Z4845 u56 56),Z1203,Z1203⟩,⟨Z1856,Z5389,Z1856,Z1856⟩,⟨(R u126 Z2775 126),Z6136,(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3722,(R Z7569 u85 85),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3799,(R Z7597 u85 85),(R u1 Z100 1)⟩,⟨Z1236,Z4870,Z1236,Z1236⟩,⟨Z1885,Z5426,Z1885,Z1885⟩,⟨Z2869,(R Z6366 u83 83),Z2869,Z2869⟩⟩,⟨⟨(R Z404 u80 80),(R u81 Z4198 81),(R Z7732 u89 89),(R Z404 u80 80)⟩,⟨(R Z1411 u83 83),Z4974,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2076,Z5532,Z2076,Z2076⟩,⟨Z3105,(R Z6834 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z786 16),(R u81 (R Z4498 u56 56) 81),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u78 Z1559 78),Z5203,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2244 43),(R Z5637 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3325,(R Z7238 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z1097,Z4779,Z1097,Z1097⟩,⟨(R u16 Z1645 16),Z5293,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2523 49),Z5774,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,(R Z7457 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z3860,(R Z7631 u85 85),Z187⟩,⟨Z1253,Z4895,Z1253,Z1253⟩,⟨(R Z1965 u6 6),Z5456,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2886,(R Z6446 u85 85),Z2886,Z2886⟩⟩,⟨⟨(R u43 Z531 43),(R u81 Z4274 81),Z7781,(R u43 Z531 43)⟩,⟨Z1427,Z4997,Z1427,Z1427⟩,⟨Z2093,(R Z5562 u56 56),Z2093,Z2093⟩,⟨(R u126 (R Z3207 u110 110) 126),Z6870,(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨(R Z905 u17 17),(R u81 Z4570 81),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1584,(R Z5222 u90 90),Z1584,Z1584⟩,⟨(R u107 Z2276 107),Z5664,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3436,(R (R Z7399 u82 82) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z1152,Z4802,Z1152,Z1152⟩,⟨(R Z1677 u80 80),(R Z5336 u56 56),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2637,Z5810,Z2637,Z2637⟩,⟨Z3635,(R Z7502 u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z323,(R u81 Z3974 81),Z7653,Z323⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨Z2002,Z5485,Z2002,Z2002⟩,⟨(R u43 Z3005 43),Z6599,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z612 u80 80),(R u81 Z4358 81),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1458,Z5015,Z1458,Z1458⟩,⟨Z2178,(R (R Z5594 u56 56) u90 90),Z2178,Z2178⟩,⟨Z3260,(R Z7098 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z994,(R u81 Z4690 81),Z994,Z994⟩,⟨Z1606,(R Z5246 u90 90),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z5706,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3496,(R (R Z7421 u82 82) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1173,Z4825,Z1173,Z1173⟩,⟨(R u43 Z1792 43),Z5373,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2680 u114 114),Z5856,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3684,(R Z7531 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z363,(R u81 Z4046 81),(R Z7693 u89 89),Z363⟩,⟨Z1360,(R Z4953 u90 90),Z1360,Z1360⟩,⟨Z2044,Z5507,Z2044,Z2044⟩,⟨Z3078,(R Z6797 u83 83),Z3078,Z3078⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R u81 Z4430 81) u90 90),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5037,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u107 Z2226 107),(R Z5617 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3299,(R (R Z7191 u82 82) u89 89),Z3299,Z3299⟩⟩,⟨⟨Z1034,Z4745,Z1034,Z1034⟩,⟨Z1622,Z5265,Z1622,Z1622⟩,⟨Z2435,Z5746,Z2435,Z2435⟩,⟨Z3545,(R (R Z7438 u82 82) u89 89),Z3545,Z3545⟩⟩,⟨⟨Z1209,Z4850,Z1209,Z1209⟩,⟨Z1863,Z5398,Z1863,Z1863⟩,⟨Z2807,(R Z6190 u89 89),Z2807,Z2807⟩,⟨Z3756,(R Z7573 u85 85),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R (R Z7578 u85 85) u89 89),(R u1 Z7 1)⟩,⟨Z1222,Z4856,Z1222,Z1222⟩,⟨Z1870,Z5409,Z1870,Z1870⟩,⟨Z2821,(R (R Z6298 u82 82) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R Z376 u6 6),(R u81 Z4074 81),(R Z7701 u89 89),(R Z376 u6 6)⟩,⟨Z1375,Z4959,Z1375,Z1375⟩,⟨Z2050,(R Z5513 u90 90),Z2050,Z2050⟩,⟨Z3091,(R (R Z6807 u85 85) u89 89),Z3091,Z3091⟩⟩,⟨⟨Z764,(R (R u81 Z4450 81) u90 90),Z764,Z764⟩,⟨(R (R Z1518 u85 85) u89 89),Z5046,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u107 Z2232 107),(R Z5624 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3304 126),(R Z7198 u82 82),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4768,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u16 Z1628 16),Z5271,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5757 u56 56),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3559,(R Z7444 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z160,Z3817,(R Z7602 u85 85),Z160⟩,⟨Z1242,Z4878,Z1242,Z1242⟩,⟨Z1890,(R Z5435 u90 90),Z1890,Z1890⟩,⟨Z2875,(R (R Z6406 u85 85) u89 89),Z2875,Z2875⟩⟩,⟨⟨Z469,(R u81 Z4218 81),Z7740,Z469⟩,⟨Z1416,(R Z4980 u90 90),Z1416,Z1416⟩,⟨Z2081,Z5541,Z2081,Z2081⟩,⟨(R u126 Z3185 126),Z6849,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u16 Z797 16),(R u81 Z4522 81),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1573,(R Z5209 u90 90),Z1573,Z1573⟩,⟨(R u43 Z2249 43),(R (R Z5643 u56 56) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3337,(R Z7247 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1106,Z4788,Z1106,Z1106⟩,⟨Z1656,Z5302,Z1656,Z1656⟩,⟨(R u49 Z2529 49),Z5780,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3594,(R Z7474 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3866,(R Z7638 u89 89),(R Z192 u67 67)⟩,⟨(R Z1276 u17 17),Z4921,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1970,Z5473,Z1970,Z1970⟩,⟨Z2892,Z6474,Z2892,Z2892⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u81 Z4314 81),Z7787,(R (R Z559 u67 67) u73 73)⟩,⟨Z1432,Z5003,Z1432,Z1432⟩,⟨Z2098,Z5572,Z2098,Z2098⟩,⟨Z3220,(R Z7042 u89 89),Z3220,Z3220⟩⟩,⟨⟨Z944,(R u81 Z4602 81),Z944,Z944⟩,⟨Z1589,Z5230,Z1589,Z1589⟩,⟨(R u45 Z2299 45),Z5671,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R (R Z7406 u82 82) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z1159,(R Z4809 u56 56),Z1159,Z1159⟩,⟨Z1754,(R Z5347 u90 90),Z1754,Z1754⟩,⟨Z2652,(R Z5828 u56 56),Z2652,Z2652⟩,⟨Z3652,(R (R Z7512 u83 83) u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u81 Z3994 81),Z7658,(R (R Z347 u67 67) u69 69)⟩,⟨Z1321,(R Z4939 u90 90),Z1321,Z1321⟩,⟨Z2020,Z5491,Z2020,Z2020⟩,⟨(R u107 Z3044 107),Z6758,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z617 u80 80),(R u81 Z4382 81),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u90 90),Z5021,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R Z2203 u110 110),(R Z5603 u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3270,(R Z7120 u89 89),Z3270,Z3270⟩⟩,⟨⟨Z999,(R u81 (R Z4718 u56 56) 81),Z999,Z999⟩,⟨Z1611,Z5253,Z1611,Z1611⟩,⟨(R u45 Z2330 45),Z5716,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,(R Z7426 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z1194,(R Z4831 u90 90),Z1194,Z1194⟩,⟨Z1837,(R Z5378 u56 56),Z1837,Z1837⟩,⟨Z2734,Z5867,Z2734,Z2734⟩,⟨Z3712,(R Z7536 u83 83),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3769,(R (R Z7583 u85 85) u89 89),(R u1 Z38 1)⟩,⟨Z1228,Z4861,Z1228,Z1228⟩,⟨Z1877,(R Z5418 u90 90),Z1877,Z1877⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6306 u82 82) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z385,(R u81 Z4094 81),(R Z7707 u89 89),Z385⟩,⟨Z1385,Z4963,Z1385,Z1385⟩,⟨Z2056,(R Z5518 u90 90),Z2056,Z2056⟩,⟨Z3096,(R Z6818 u89 89),Z3096,Z3096⟩⟩,⟨⟨(R Z774 u80 80),(R (R u81 Z4466 81) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1524,(R Z5051 u56 56),Z1524,Z1524⟩,⟨(R u107 Z2237 107),(R (R Z5628 u56 56) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3308,(R Z7215 u85 85),Z3308,Z3308⟩⟩,⟨⟨Z1051,Z4772,Z1051,Z1051⟩,⟨(R u16 Z1633 16),Z5276,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2490 49),(R Z5764 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3569,(R Z7449 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7608 u85 85),Z164⟩,⟨Z1246,Z4884,Z1246,Z1246⟩,⟨(R u45 Z1905 45),(R (R Z5439 u56 56) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2879,(R Z6418 u85 85),Z2879,Z2879⟩⟩,⟨⟨(R Z485 u14 14),(R u81 Z4242 81),Z7771,(R Z485 u14 14)⟩,⟨Z1420,(R Z4985 u90 90),Z1420,Z1420⟩,⟨Z2085,(R Z5547 u56 56),Z2085,Z2085⟩,⟨(R u126 Z3191 126),Z6853,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R u81 (R Z4538 u56 56) 81),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1577,Z5214,Z1577,Z1577⟩,⟨(R u107 Z2269 107),(R (R Z5649 u56 56) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3359,Z7255,Z3359,Z3359⟩⟩,⟨⟨(R u70 Z1135 70),Z4793,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1666,(R Z5307 u56 56),Z1666,Z1666⟩,⟨(R u49 Z2576 49),(R Z5792 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,(R Z7488 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z3881,Z7643,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1309,Z4925,Z1309,Z1309⟩,⟨(R u70 Z1979 70),(R Z5477 u56 56),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2960,(R Z6510 u89 89),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z582 16),(R u81 Z4330 81),Z7793,(R u16 Z582 16)⟩,⟨Z1445,Z5007,Z1445,Z1445⟩,⟨Z2102,Z5578,Z2102,Z2102⟩,⟨Z3236,(R Z7073 u82 82),Z3236,Z3236⟩⟩,⟨⟨(R Z960 u17 17),(R u81 (R Z4634 u56 56) 81),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1599,(R Z5236 u90 90),Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R Z5683 u56 56),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3471,(R (R (R Z7412 u82 82) u85 85) u89 89),Z3471,Z3471⟩⟩,⟨⟨Z1163,Z4814,Z1163,Z1163⟩,⟨(R (R Z1778 u97 97) u114 114),Z5352,(R (R Z1778 u97 97) u114 114),(R (R Z1778 u97 97) u114 114)⟩,⟨Z2672,(R Z5834 u56 56),Z2672,Z2672⟩,⟨Z3671,(R (R Z7517 u83 83) u89 89),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R u81 Z4010 81),Z7672,(R (R Z352 u67 67) u69 69)⟩,⟨Z1325,Z4945,Z1325,Z1325⟩,⟨Z2026,Z5496,Z2026,Z2026⟩,⟨Z3063,(R Z6784 u82 82),Z3063,Z3063⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R u81 Z4398 81),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,(R Z5025 u56 56),Z1468,Z1468⟩,⟨(R u43 Z2212 43),(R Z5609 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3291 126),Z7139,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1003,Z4736,Z1003,Z1003⟩,⟨Z1615,Z5258,Z1615,Z1615⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5728 u56 56),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3522,(R Z7430 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z4837 u90 90),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1849,Z5383,Z1849,Z1849⟩,⟨(R Z2759 u62 62),Z6006,(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3718,(R Z7560 u83 83),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7587 u85 85) u89 89),(R u1 Z45 1)⟩,⟨Z1233,Z4865,Z1233,Z1233⟩,⟨Z1882,Z5423,Z1882,Z1882⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6348 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u70 Z392 70),(R u81 Z4118 81),(R Z7717 u89 89),(R u70 Z392 70)⟩,⟨(R (R Z1407 u83 83) u89 89),Z4968,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2064,Z5527,Z2064,Z2064⟩,⟨Z3101,Z6825,Z3101,Z3101⟩⟩,⟨⟨(R u16 Z783 16),(R u81 Z4486 81),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u126 Z1549 126),Z5197,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2241 107),(R Z5633 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3320,(R Z7227 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z1068 u17 17),Z4776,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u16 Z1641 16),Z5284,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2496 49),Z5769,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3575,(R Z7454 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z184,Z3854,(R Z7622 u85 85),Z184⟩,⟨Z1250,(R Z4890 u56 56),Z1250,Z1250⟩,⟨Z1944,Z5449,Z1944,Z1944⟩,⟨Z2883,(R Z6434 u85 85),Z2883,Z2883⟩⟩,⟨⟨(R u43 Z519 43),(R (R u81 Z4262 81) u90 90),Z7776,(R u43 Z519 43)⟩,⟨Z1424,(R Z4990 u90 90),Z1424,Z1424⟩,⟨Z2090,(R Z5555 u56 56),Z2090,Z2090⟩,⟨(R u126 Z3199 126),Z6864,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z897,(R u81 Z4558 81),Z897,Z897⟩,⟨Z1581,(R Z5218 u56 56),Z1581,Z1581⟩,⟨(R u107 Z2273 107),Z5660,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3418,Z7264,Z3418,Z3418⟩⟩,⟨⟨Z1148,Z4799,Z1148,Z1148⟩,⟨(R Z1674 u80 80),Z5329,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2590 49),(R Z5803 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,(R (R Z7492 u83 83) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z309,Z3885,Z7649,Z309⟩,⟨Z1313,Z4929,Z1313,Z1313⟩,⟨(R Z1990 u110 110),Z5482,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2984 126),Z6590,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z605,(R u81 Z4346 81),Z605,Z605⟩,⟨Z1449,Z5012,Z1449,Z1449⟩,⟨Z2175,Z5585,Z2175,Z2175⟩,⟨Z3252,(R Z7086 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z991,(R u81 Z4662 81),Z991,Z991⟩,⟨Z1603,(R Z5242 u90 90),Z1603,Z1603⟩,⟨(R u109 Z2321 109),Z5699,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3491,(R (R Z7418 u82 82) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1167,Z4821,Z1167,Z1167⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),Z5367,(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z5849 u56 56),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3680,(R Z7523 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z360,(R u81 Z4030 81),(R Z7688 u89 89),Z360⟩,⟨Z1330,Z4949,Z1330,Z1330⟩,⟨Z2038,Z5502,Z2038,Z2038⟩,⟨Z3075,(R Z6794 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z703 78),(R u81 Z4418 81),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1488,(R Z5032 u56 56),Z1488,Z1488⟩,⟨(R u43 Z2223 43),(R (R Z5613 u56 56) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3295,Z7144,Z3295,Z3295⟩⟩,⟨⟨Z1008,Z4742,Z1008,Z1008⟩,⟨Z1619,Z5262,Z1619,Z1619⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5739 u56 56),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3539,(R (R Z7434 u82 82) u89 89),Z3539,Z3539⟩⟩,⟨⟨Z1204,Z4846,Z1204,Z1204⟩,⟨Z1858,Z5392,Z1858,Z1858⟩,⟨(R u126 Z2780 126),(R Z6174 u82 82),(R u126 Z2780 126),(R u126 Z2780 126)⟩,⟨Z3724,(R Z7570 u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3800,(R Z7598 u85 85),(R u1 Z101 1)⟩,⟨Z1237,Z4871,Z1237,Z1237⟩,⟨Z1886,(R Z5427 u56 56),Z1886,Z1886⟩,⟨Z2870,(R Z6368 u83 83),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),(R (R u81 Z4202 81) u90 90),Z7733,(R u1 Z414 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z4975 u56 56),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2077,Z5536,Z2077,Z2077⟩,⟨(R u45 Z3121 45),Z6839,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z787 16),(R u81 Z4502 81),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u126 Z1560 126),(R Z5204 u56 56),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 Z2245 43),(R Z5638 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3326,(R Z7239 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z1099,(R Z4780 u56 56),Z1099,Z1099⟩,⟨Z1647,(R Z5294 u56 56),Z1647,Z1647⟩,⟨(R u49 Z2524 49),(R Z5775 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3585,(R Z7458 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3861,(R Z7632 u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,Z4897,Z1255,Z1255⟩,⟨(R Z1966 u6 6),Z5457,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2887,(R Z6450 u89 89),Z2887,Z2887⟩⟩,⟨⟨(R u43 Z532 43),(R u81 Z4294 81),Z7782,(R u43 Z532 43)⟩,⟨Z1428,(R Z4998 u56 56),Z1428,Z1428⟩,⟨Z2094,Z5565,Z2094,Z2094⟩,⟨(R u126 (R Z3208 u110 110) 126),Z6871,(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩,⟨⟨(R Z906 u17 17),(R u81 (R Z4574 u56 56) 81),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1585,Z5223,Z1585,Z1585⟩,⟨(R u107 Z2277 107),Z5666,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3437,(R (R (R Z7400 u82 82) u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1153,Z4804,Z1153,Z1153⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5339,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2648,(R Z5811 u56 56),Z2648,Z2648⟩,⟨Z3639,(R Z7503 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z334,(R u81 Z3982 81),Z7654,Z334⟩,⟨Z1317,(R Z4933 u56 56),Z1317,Z1317⟩,⟨Z2003,Z5487,Z2003,Z2003⟩,⟨(R u43 Z3009 43),Z6600,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z613 u80 80),(R u81 Z4366 81),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1459,Z5016,Z1459,Z1459⟩,⟨Z2179,(R Z5595 u90 90),Z2179,Z2179⟩,⟨Z3261,(R Z7099 u85 85),Z3261,Z3261⟩⟩,⟨⟨Z995,(R u81 (R Z4694 u56 56) 81),Z995,Z995⟩,⟨Z1607,Z5247,Z1607,Z1607⟩,⟨(R u109 Z2325 109),Z5709,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3498,(R (R Z7422 u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z1174,(R Z4827 u90 90),Z1174,Z1174⟩,⟨(R u43 Z1793 43),Z5374,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2682 49),(R Z5857 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3686,(R Z7532 u83 83),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u16 Z370 16),(R u81 Z4054 81),(R Z7695 u89 89),(R u16 Z370 16)⟩,⟨Z1362,Z4954,Z1362,Z1362⟩,⟨Z2046,(R Z5509 u90 90),Z2046,Z2046⟩,⟨Z3080,(R Z6800 u83 83),Z3080,Z3080⟩⟩,⟨⟨Z724,(R (R u81 Z4434 81) u90 90),Z724,Z724⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5038 u56 56),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2227 107),(R Z5618 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3300,(R Z7192 u82 82),Z3300,Z3300⟩⟩,⟨⟨Z1035,Z4746,Z1035,Z1035⟩,⟨Z1623,Z5267,Z1623,Z1623⟩,⟨(R u16 Z2455 16),(R Z5747 u56 56),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3546,(R (R Z7439 u82 82) u89 89),Z3546,Z3546⟩⟩,⟨⟨Z1212,Z4851,Z1212,Z1212⟩,⟨Z1864,(R Z5399 u56 56),Z1864,Z1864⟩,⟨(R Z2809 u56 56),(R Z6191 u89 89),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3758,(R Z7574 u85 85),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R (R Z7579 u85 85) u89 89),(R u1 Z8 1)⟩,⟨(R Z1224 u56 56),Z4858,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1873,Z5411,Z1873,Z1873⟩,⟨Z2822,(R (R Z6300 u82 82) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u70 Z380 70),(R u81 Z4078 81),(R Z7702 u89 89),(R u70 Z380 70)⟩,⟨Z1381,Z4960,Z1381,Z1381⟩,⟨Z2051,(R Z5515 u90 90),Z2051,Z2051⟩,⟨Z3092,(R Z6809 u85 85),Z3092,Z3092⟩⟩,⟨⟨Z767,(R Z4451 u90 90),Z767,Z767⟩,⟨Z1519,(R Z5047 u56 56),Z1519,Z1519⟩,⟨(R u107 Z2233 107),(R Z5625 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3305 126),(R Z7200 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z1041 u82 82),Z4769,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1630,Z5272,Z1630,Z1630⟩,⟨(R (R Z2484 u80 80) u110 110),Z5758,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3563,(R Z7445 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z161,Z3818,(R Z7603 u85 85),Z161⟩,⟨Z1243,(R Z4879 u56 56),Z1243,Z1243⟩,⟨(R u45 Z1892 45),(R Z5436 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2876,(R Z6410 u85 85),Z2876,Z2876⟩⟩,⟨⟨Z474,(R u81 Z4230 81),Z7753,Z474⟩,⟨Z1417,(R Z4981 u90 90),Z1417,Z1417⟩,⟨Z2082,Z5542,Z2082,Z2082⟩,⟨(R u126 Z3186 126),Z6850,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R u81 Z4526 81),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1574,Z5210,Z1574,Z1574⟩,⟨(R u43 Z2250 43),(R Z5644 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,Z7248,Z3339,Z3339⟩⟩,⟨⟨Z1108,Z4789,Z1108,Z1108⟩,⟨Z1658,(R Z5303 u56 56),Z1658,Z1658⟩,⟨(R u49 Z2530 49),Z5782,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R Z7482 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3868,(R Z7639 u89 89),(R u1 Z206 1)⟩,⟨(R Z1278 u17 17),Z4922,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u70 Z1973 70),Z5474,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2902 49),Z6486,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,(R (R u81 Z4318 81) u90 90),Z7788,Z565⟩,⟨Z1433,Z5004,Z1433,Z1433⟩,⟨Z2099,(R Z5573 u56 56),Z2099,Z2099⟩,⟨Z3232,(R (R Z7068 u82 82) u83 83),Z3232,Z3232⟩⟩,⟨⟨(R Z957 u17 17),(R u81 (R Z4606 u56 56) 81),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1590,(R Z5231 u56 56),Z1590,Z1590⟩,⟨(R u45 Z2300 45),Z5675,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3464,(R (R Z7407 u82 82) u83 83),Z3464,Z3464⟩⟩,⟨⟨Z1160,Z4810,Z1160,Z1160⟩,⟨Z1755,(R (R Z5348 u56 56) u90 90),Z1755,Z1755⟩,⟨(R Z2653 u56 56),Z5829,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3653,(R (R Z7513 u83 83) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R u81 Z3998 81) u90 90),Z7659,(R (R Z348 u67 67) u69 69)⟩,⟨Z1322,Z4941,Z1322,Z1322⟩,⟨Z2021,Z5493,Z2021,Z2021⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z6779 u82 82) u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z618,(R u81 Z4386 81),Z618,Z618⟩,⟨(R Z1465 u90 90),Z5022,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R Z2204 u110 110),(R (R Z5604 u56 56) u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3271,Z7128,Z3271,Z3271⟩⟩,⟨⟨Z1000,(R u81 Z4726 81),Z1000,Z1000⟩,⟨Z1612,(R Z5254 u56 56),Z1612,Z1612⟩,⟨(R u45 Z2331 45),Z5720,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3517,(R Z7427 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z4833 u90 90),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1840,Z5379,Z1840,Z1840⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z5870 u56 56),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,⟨Z3713,(R Z7538 u83 83),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R (R Z7584 u85 85) u89 89),(R u1 Z39 1)⟩,⟨Z1229,Z4862,Z1229,Z1229⟩,⟨Z1878,Z5419,Z1878,Z1878⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6314 u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z386,(R u81 Z4102 81),(R Z7708 u89 89),Z386⟩,⟨Z1386,Z4965,Z1386,Z1386⟩,⟨Z2058,(R Z5520 u90 90),Z2058,Z2058⟩,⟨Z3098,Z6820,Z3098,Z3098⟩⟩,⟨⟨(R Z775 u80 80),(R u81 Z4470 81),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1530,(R Z5053 u56 56),Z1530,Z1530⟩,⟨(R u107 Z2238 107),(R Z5629 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3309,(R (R Z7216 u85 85) u89 89),Z3309,Z3309⟩⟩,⟨⟨(R Z1063 u17 17),Z4773,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u16 Z1635 16),Z5279,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2491 49),Z5765,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3570,(R Z7451 u82 82),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z165,Z3825,(R Z7616 u85 85),Z165⟩,⟨Z1247,(R Z4885 u56 56),Z1247,Z1247⟩,⟨(R u109 Z1918 109),(R Z5440 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2880,(R Z6422 u85 85),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z498 78),(R u81 Z4250 81),Z7772,(R u78 Z498 78)⟩,⟨Z1421,(R Z4986 u90 90),Z1421,Z1421⟩,⟨Z2086,Z5548,Z2086,Z2086⟩,⟨(R u126 Z3193 126),Z6855,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z894,(R u81 Z4542 81),Z894,Z894⟩,⟨Z1578,Z5215,Z1578,Z1578⟩,⟨(R u107 Z2270 107),(R Z5651 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3390,Z7256,Z3390,Z3390⟩⟩,⟨⟨Z1136,Z4794,Z1136,Z1136⟩,⟨Z1669,(R Z5309 u56 56),Z1669,Z1669⟩,⟨(R u49 Z2578 49),Z5797,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,(R (R Z7489 u83 83) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3882,Z7644,(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1310,Z4926,Z1310,Z1310⟩,⟨(R u70 Z1982 70),Z5478,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2962,(R Z6529 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z589,(R u81 Z4334 81),Z7795,Z589⟩,⟨Z1446,(R Z5008 u56 56),Z1446,Z1446⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5580,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3237,(R Z7074 u82 82),Z3237,Z3237⟩⟩,⟨⟨(R Z962 u17 17),(R u81 Z4646 81),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1600,(R Z5237 u90 90),Z1600,Z1600⟩,⟨(R u45 Z2311 45),Z5693,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3473,(R (R Z7413 u82 82) u85 85),Z3473,Z3473⟩⟩,⟨⟨Z1164,Z4815,Z1164,Z1164⟩,⟨(R (R Z1779 u66 66) u97 97),Z5354,(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨Z2673,(R Z5839 u56 56),Z2673,Z2673⟩,⟨Z3672,(R (R Z7518 u83 83) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z353,(R u81 Z4018 81),Z7681,Z353⟩,⟨Z1326,Z4946,Z1326,Z1326⟩,⟨Z2029,Z5498,Z2029,Z2029⟩,⟨Z3070,(R Z6787 u82 82),Z3070,Z3070⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R u81 Z4402 81),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,Z5026,Z1471,Z1471⟩,⟨(R u43 Z2213 43),(R Z5610 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3292 126),Z7140,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1004,(R Z4738 u90 90),Z1004,Z1004⟩,⟨Z1616,Z5259,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5731,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3525,(R Z7431 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z1201,Z4838,Z1201,Z1201⟩,⟨Z1850,Z5385,Z1850,Z1850⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6118 u85 85),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,⟨Z3719,(R (R Z7567 u85 85) u89 89),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3795,(R Z7588 u85 85),(R u1 Z89 1)⟩,⟨Z1234,Z4867,Z1234,Z1234⟩,⟨Z1883,Z5424,Z1883,Z1883⟩,⟨Z2867,(R (R Z6350 u83 83) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z395 70),(R u81 Z4190 81),(R Z7721 u89 89),(R u70 Z395 70)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4970,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2067,Z5529,Z2067,Z2067⟩,⟨Z3103,Z6828,Z3103,Z3103⟩⟩,⟨⟨(R u16 Z784 16),(R u81 Z4490 81),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u126 Z1554 126),Z5199,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨Z2242,(R (R Z5634 u56 56) u90 90),Z2242,Z2242⟩,⟨Z3321,Z7229,Z3321,Z3321⟩⟩,⟨⟨Z1095,Z4777,Z1095,Z1095⟩,⟨(R u16 Z1642 16),Z5287,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2499 49),(R Z5770 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3577,(R Z7455 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z185,Z3858,(R Z7628 u85 85),Z185⟩,⟨Z1251,Z4893,Z1251,Z1251⟩,⟨Z1955,Z5451,Z1955,Z1955⟩,⟨Z2884,(R Z6438 u85 85),Z2884,Z2884⟩⟩,⟨⟨(R u43 Z522 43),(R u81 Z4266 81),Z7778,(R u43 Z522 43)⟩,⟨Z1425,Z4991,Z1425,Z1425⟩,⟨Z2091,Z5558,Z2091,Z2091⟩,⟨(R u126 Z3202 126),Z6868,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z898,(R u81 Z4562 81),Z898,Z898⟩,⟨Z1582,Z5219,Z1582,Z1582⟩,⟨(R u107 Z2274 107),Z5662,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3432,Z7292,Z3432,Z3432⟩⟩,⟨⟨Z1149,(R Z4800 u90 90),Z1149,Z1149⟩,⟨(R Z1675 u80 80),Z5330,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2591 49),(R Z5807 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R (R Z7499 u83 83) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z310,Z3886,Z7651,Z310⟩,⟨Z1314,Z4930,Z1314,Z1314⟩,⟨Z1996,Z5483,Z1996,Z1996⟩,⟨(R (R (R Z2996 u90 90) u114 114) u121 121),Z6597,(R (R (R Z2996 u90 90) u114 114) u121 121),(R (R (R Z2996 u90 90) u114 114) u121 121)⟩⟩,⟨⟨Z607,(R u81 Z4350 81),Z607,Z607⟩,⟨Z1456,Z5013,Z1456,Z1456⟩,⟨Z2176,(R Z5588 u90 90),Z2176,Z2176⟩,⟨Z3255,(R Z7095 u85 85),Z3255,Z3255⟩⟩,⟨⟨Z992,(R u81 Z4674 81),Z992,Z992⟩,⟨Z1604,(R (R Z5243 u56 56) u90 90),Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z5701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3493,(R (R Z7419 u82 82) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z1169,(R Z4822 u56 56),Z1169,Z1169⟩,⟨Z1784,Z5368,Z1784,Z1784⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z5853 u56 56),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3682,(R Z7526 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u16 Z361 16),(R u81 (R Z4034 u56 56) 81),(R Z7689 u89 89),(R u16 Z361 16)⟩,⟨Z1331,Z4951,Z1331,Z1331⟩,⟨Z2041,(R Z5503 u56 56),Z2041,Z2041⟩,⟨Z3076,(R (R Z6795 u83 83) u89 89),Z3076,Z3076⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R u81 Z4422 81) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1489,Z5033,Z1489,Z1489⟩,⟨(R u43 Z2224 43),(R Z5614 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3297,(R (R Z7189 u82 82) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z1032,Z4743,Z1032,Z1032⟩,⟨Z1620,Z5263,Z1620,Z1620⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5743 u56 56),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3540,(R (R Z7435 u82 82) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z1206,Z4848,Z1206,Z1206⟩,⟨Z1859,(R Z5393 u56 56),Z1859,Z1859⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6182 u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3735,(R Z7571 u85 85),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3810,(R Z7599 u85 85),Z141⟩,⟨Z1238,(R Z4872 u56 56),Z1238,Z1238⟩,⟨Z1887,Z5428,Z1887,Z1887⟩,⟨Z2871,(R Z6400 u83 83),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z420 1),(R u81 Z4206 81),Z7736,(R u1 Z420 1)⟩,⟨Z1413,Z4976,Z1413,Z1413⟩,⟨Z2078,Z5537,Z2078,Z2078⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6842,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u16 Z794 16),(R u81 Z4510 81),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5205,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u43 Z2246 43),(R (R Z5639 u56 56) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3327,(R Z7240 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z1100,Z4781,Z1100,Z1100⟩,⟨Z1652,Z5298,Z1652,Z1652⟩,⟨(R u49 Z2525 49),Z5776,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7459 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3862,(R Z7633 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z1266,(R Z4898 u56 56),Z1266,Z1266⟩,⟨(R Z1967 u6 6),Z5459,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2888,Z6458,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z545 107),(R u81 (R Z4298 u56 56) 81),Z7783,(R u107 Z545 107)⟩,⟨Z1429,Z4999,Z1429,Z1429⟩,⟨Z2095,Z5567,Z2095,Z2095⟩,⟨(R u126 (R Z3209 u110 110) 126),Z6872,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨(R Z907 u17 17),(R Z4575 u56 56),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1586,Z5224,Z1586,Z1586⟩,⟨(R u107 Z2278 107),Z5667,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3439,(R (R Z7401 u82 82) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z1154,Z4805,Z1154,Z1154⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5342 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2649 u56 56),(R Z5813 u56 56),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3641,(R Z7506 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z335,(R u81 Z3986 81),Z7655,Z335⟩,⟨Z1318,Z4934,Z1318,Z1318⟩,⟨Z2006,Z5488,Z2006,Z2006⟩,⟨(R u43 Z3018 43),Z6649,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z614 u80 80),(R (R u81 Z4370 81) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),(R Z5017 u56 56),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2197,(R Z5597 u90 90),Z2197,Z2197⟩,⟨Z3262,(R Z7106 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z996,(R u81 Z4698 81),Z996,Z996⟩,⟨Z1608,Z5248,Z1608,Z1608⟩,⟨(R u109 Z2326 109),Z5711,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3500,(R (R Z7423 u82 82) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1182,(R Z4828 u90 90),Z1182,Z1182⟩,⟨Z1807,Z5375,Z1807,Z1807⟩,⟨(R u49 Z2688 49),(R Z5859 u56 56),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3694,(R Z7533 u83 83),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u16 Z371 16),(R u81 Z4062 81),(R Z7696 u89 89),(R u16 Z371 16)⟩,⟨Z1365,Z4955,Z1365,Z1365⟩,⟨Z2047,(R Z5510 u90 90),Z2047,Z2047⟩,⟨Z3082,(R Z6801 u83 83),Z3082,Z3082⟩⟩,⟨⟨(R u16 Z729 16),(R (R u81 Z4438 81) u90 90),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1515 u89 89),Z5042,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u107 Z2228 107),(R Z5620 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3301 126),(R Z7193 u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z4747 u56 56),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1624,Z5268,Z1624,Z1624⟩,⟨Z2456,(R Z5749 u56 56),Z2456,Z2456⟩,⟨Z3547,(R (R Z7440 u82 82) u89 89),Z3547,Z3547⟩⟩,⟨⟨Z1213,Z4853,Z1213,Z1213⟩,⟨Z1866,Z5403,Z1866,Z1866⟩,⟨(R Z2810 u56 56),Z6226,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3759,(R Z7575 u85 85),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33044 ok33044)
