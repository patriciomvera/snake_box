import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 1044909887320457224) (lf 57349)) (node (lf 59926403964965) (lf 1080980469741125716) (lf 1044939574134423612) (lf 59926403964965)) (node (lf 57729796874309) (lf 92362466721822) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 900825483422728238) (lf 7449976939) (lf 7449976939))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6789140487533087719438) (lf 6198790635083801870468)) (node (lf 91882494649641645491159056) (lf 6715389541134645952528) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 44535523155985) (lf 136347495383070) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194345) (lf 1117005965339246644) (lf 16175194345) (lf 16175194345))) (node (node (lf 1745029) (lf 105564055535646) (lf 8781505953182282924068) (lf 1745029)) (node (lf 9076626847213796245654) (lf 8855355968876922372112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 1080956277062271016) (lf 1777815) (lf 1777815)) (node (lf 16712114393) (lf 1008922871206674490) (lf 16712114393) (lf 16712114393))) (node (node (lf 819747502366670982) (lf 136352529055796) (lf 9002812845468741419056) (lf 819747502366670982)) (node (lf 69823350956063) (lf 819738698689445912) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990819) (lf 954857684640104492) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 9150666036628746534988) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 792711602964119564) (lf 4630618117)) (node (lf 97318390292645) (lf 1144050657881211000) (lf 8560172060188781084734) (lf 97318390292645)) (node (lf 119310502109321) (lf 864785690750451742) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177933) (lf 1117005965339246638) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 878307490117713936) (lf 8560145012202737745934) (lf 1171471)) (node (lf 1080969475564830864) (lf 1008885487811018768) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62128917192721) (lf 1144024264971190302) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 1144014369366425654) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393353) (lf 139651063988254) (lf 7010564480006927826982) (lf 12416393353)) (node (lf 31339638497305) (lf 756688302966554648) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272277) (lf 1144006672785031208) (lf 15101272277) (lf 15101272277)) (node (lf 17114783935) (lf 7822338327135587500096) (lf 17114783935) (lf 17114783935))) (node (node (lf 31339370061861) (lf 123158389325882) (lf 7674701315354766327856) (lf 31339370061861)) (node (lf 139650863194294) (lf 8855256894083166552088) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906676933) (lf 1080958476085575724) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 9372063005305799114848) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 91263491948556) (lf 13355786375)) (node (lf 61027123601455) (lf 9371630615761105649680) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551661581) (lf 116553870065694) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 1144014369366392884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 107212584501272) (lf 7010528450110397169700) (lf 1187857)) (node (lf 64324987412517) (lf 7084369458605781860368) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579089) (lf 1144037459110920222) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114405) (lf 8855355989767643299894) (lf 16712114405) (lf 16712114405))) (node (node (lf 6510092305) (lf 927836092177694764) (lf 8781695105466144456742) (lf 6510092305)) (node (lf 136901614182553) (lf 756688303771942936) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007691) (lf 8265060171711282511912) (lf 1007691) (lf 1007691)) (node (lf 16712081633) (lf 9371954901322555981888) (lf 16712081633) (lf 16712081633))) (node (node (lf 101716705222821) (lf 1008911880586788928) (lf 8781478939281100046386) (lf 101716705222821)) (node (lf 565315) (lf 8265006119719660945432) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 7600977387255553949740) (lf 15503777959) (lf 15503777959)) (node (lf 3522869) (lf 6272631650169745866760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014209030) (lf 3228021) (lf 97860561813516) (lf 79791760605869320014209030)) (node (lf 62125695688749) (lf 6346436645261274316816) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 100059450884126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 918844280247222324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 1116982327987077144) (lf 7010591500505180471332) (lf 3288473609)) (node (lf 101717107957927) (lf 7527136352371890192400) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711230546) (lf 92362869424168) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577781943) (lf 1008911876090232890) (lf 16577781943) (lf 16577781943))) (node (node (lf 95119098552453) (lf 136352529055790) (lf 1044928579018129450) (lf 95119098552453)) (node (lf 35738222026797) (lf 7600833261072361553944) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 94561490026540) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 8855392028460266979400) (lf 3293449) (lf 3293449))) (node (node (lf 58827831894059) (lf 1117002671837872200) (lf 7674701319752812838968) (lf 58827831894059)) (node (lf 8412670172895966150788) (lf 8265069170114444247064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 9372062976718496792620) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440961) (lf 7231889363602151653384) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 7674701293364533772296) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 1144030862041055267) (lf 936856480001851452) (lf 33538393350181)) (node (lf 99135754527527676485877828) (lf 900812289282998302) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 1008911876090232878) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399558) (lf 734170311808974864) (lf 747675607495917582) (lf 7379454317793767399558)) (node (lf 132503030833321) (lf 7527046280379342618640) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 927847081589604382) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 1117009263874179124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691192343) (lf 112161125400606) (lf 8707800041680603316260) (lf 3691192343)) (node (lf 35737953558581) (lf 8265069165716397735952) (lf 35737953558581) (lf 35737953558581)) (node (lf 135254427353238) (lf 7084369471799921393704) (lf 135254427353238) (lf 135254427353238)) (node (lf 9187586568371679461560) (lf 1117015860944044090) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1035927981061849222) (lf 878307492667850806) (lf 7674674293757002055728) (lf 1035927981061849222)) (node (lf 34638576082975) (lf 918817891967991832) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852597349) (lf 819749694074175532) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 9371900865823608832078) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 765702099425329164) (lf 13221568645)) (node (lf 96768634470564) (lf 684626311284719632) (lf 8781695118660283990078) (lf 96768634470564)) (node (lf 7969930299079227113608) (lf 954857684640038942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676909) (lf 1144037459110920238) (lf 15906676909) (lf 15906676909))) (node (node (lf 43432789794827) (lf 954852740864573456) (lf 8781695092272004923406) (lf 43432789794827)) (node (lf 32439150206995) (lf 819734300642934800) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912858316945) (lf 1117004865827602462) (lf 114912858316945) (lf 114912858316945)) (node (lf 135256306770098) (lf 7822284278442500816950) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 2080563215) (lf 864783498371137576) (lf 8560118003799113007142) (lf 2080563215)) (node (lf 66524816023593) (lf 819738698689265688) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 7822284270745919422504) (lf 15101272265) (lf 15101272265)) (node (lf 2089201) (lf 9371864829330008408128) (lf 2089201) (lf 2089201))) (node (node (lf 57727112224777) (lf 136352529055802) (lf 9002866888664269963312) (lf 57727112224777)) (node (lf 4362592313) (lf 900803493190123544) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 7600923344060025405484) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 792708304429219848) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 828755793682972684) (lf 11208417415)) (node (lf 61026049810471) (lf 79168327106576) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 139646432821278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735759) (lf 113254932627508) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898509) (lf 107212584681496) (lf 8781415881189735350308) (lf 44531361898509)) (node (lf 64325524299813) (lf 8855256889685120040976) (lf 64325524299813) (lf 64325524299813)) (node (lf 132506252353681) (lf 774711498374479912) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 8265096208204882935862) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 1144008874291871788) (lf 8707655929791062081578) (lf 417827)) (node (lf 1116994424628641944) (lf 7379454317788934766616) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6241820749) (lf 8855364989270316662824) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 7600977402648716738632) (lf 3162371) (lf 3162371))) (node (node (lf 128105521160357) (lf 1080969471201927232) (lf 1071954575231516722) (lf 128105521160357)) (node (lf 46734412161093) (lf 7527172385566955733016) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 8855364991469339918380) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506487) (lf 7231862342004387381256) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 104457765879820) (lf 110510650499207)) (node (lf 62126769446959) (lf 756683906128085008) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858267791) (lf 954863182198259742) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 1080973869248479284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015049) (lf 92369915805726) (lf 8781478931584518651940) (lf 97316511015049)) (node (lf 105015777091735) (lf 8855301925681393827856) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416773) (lf 954855485616799784) (lf 16443416773) (lf 16443416773)) (node (lf 13872496543863466164312) (lf 918844280247222330) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412490009117514285188) (lf 105564055535668) (lf 8560145027595900534826) (lf 8412490009117514285188)) (node (lf 1423171021246464044) (lf 9150359763266782461976) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1925349) (lf 900814488306303020) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 9371954905720602493000) (lf 3244301) (lf 3244301))) (node (node (lf 90068884532266470469812234) (lf 1008918477656555596) (lf 9002866893062316474424) (lf 90068884532266470469812234)) (node (lf 13893181639) (lf 8265096191712208519192) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899561) (lf 112155286732846) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178821) (lf 792708305234821128) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 7674728314962298044424) (lf 1335431)) (node (lf 59927477755949) (lf 1080987068958376032) (lf 1044949469739221052) (lf 59927477755949)) (node (lf 114912455614661) (lf 1008898681950502942) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429734148749317144620) (lf 927851479636181038) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885804043) (lf 756694357259911184) (lf 7010555459613533536270) (lf 2885804043)) (node (lf 106114751733905) (lf 8855211853688846254096) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843418185) (lf 1116998268757737502) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177905) (lf 1144037459110920244) (lf 16175177905) (lf 16175177905))) (node (node (lf 12282159239) (lf 116561319460894) (lf 9003074047650059616292) (lf 12282159239)) (node (lf 35737953558569) (lf 9150539902853831098384) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 9371765736944066543656) (lf 8120901717) (lf 8120901717)) (node (lf 2007277) (lf 7527172407557188288576) (lf 2007277) (lf 2007277))) (node (node (lf 22542605918217) (lf 1080963977066709046) (lf 9002839867066505691184) (lf 22542605918217)) (node (lf 69823216672815) (lf 1080947480969248792) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 7822239236948668891180) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 9150666037728258162766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3490145) (lf 90163980304396) (lf 1105927)) (node (lf 129754184655012) (lf 7084234350616960499728) (lf 9003083069142965534782) (lf 129754184655012)) (node (lf 8560262142083443753096) (lf 1144008871808172062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 864791188308672564) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 1008885487811190800) (lf 7010510435711887654948) (lf 81605370651179753903570950)) (node (lf 133053122240674) (lf 918813493921480720) (lf 133053122240674) (lf 133053122240674)) (node (lf 132506252353743) (lf 1117005965339246622) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528306045013) (lf 9371810780636921724982) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 4362330137) (lf 1116999921246863400) (lf 1044926379994873894) (lf 4362330137)) (node (lf 106115288719513) (lf 918817891967811608) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 9371810772940340330536) (lf 14564270233) (lf 14564270233)) (node (lf 17114800353) (lf 9150512907644345892928) (lf 17114800353) (lf 17114800353))) (node (node (lf 57728185999369) (lf 900825483422752832) (lf 8707908134668730171440) (lf 57728185999369)) (node (lf 4362575921) (lf 1008889885857628184) (lf 4362575921) (lf 4362575921)) (node (lf 7449927719) (lf 9150449846254446313516) (lf 7449927719) (lf 7449927719)) (node (lf 3178801) (lf 882780298318807048) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134925950981) (lf 3342703) (lf 1044928579017981964) (lf 40134925950981)) (node (lf 34637770711055) (lf 900799095143383056) (lf 34637770711055) (lf 34637770711055)) (node (lf 13960323268) (lf 109955995041822) (lf 13960323268) (lf 13960323268)) (node (lf 1144046262788374758) (lf 900825483422728244) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3288473615) (lf 878307490654584856) (lf 8560081973902582349860) (lf 3288473615)) (node (lf 1499191) (lf 900799095143612432) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 7379472340983537303592) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130803) (lf 9150593966940080570422) (lf 16712130803) (lf 16712130803))) (node (node (lf 1466531) (lf 10939220014) (lf 828755793951522858) (lf 1466531)) (node (lf 34638710399019) (lf 9371702677753190219800) (lf 34638710399019) (lf 34638710399019)) (node (lf 778271) (lf 9150539916047970631720) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 9150503904843137646664) (lf 3293443) (lf 3293443))) (node (node (lf 128104984289417) (lf 1144019869408149568) (lf 855785088431390776) (lf 128104984289417)) (node (lf 125907840344261) (lf 8855337958876459368472) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 8855392013067104190508) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 6494001586253917896712) (lf 3522875) (lf 3522875)))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 129749620326412) (lf 84122371432581)) (node (lf 62126769446957) (lf 7600815242275805528080) (lf 62126769446957) (lf 62126769446957)) (node (lf 114363102445710) (lf 1144014369366392862) (lf 114363102445710) (lf 114363102445710)) (node (lf 13577312605488510992432) (lf 954875276826345524) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96766755192968) (lf 10939121694) (lf 936838887815741476) (lf 96766755192968)) (node (lf 105015642841255) (lf 7600959357463881646096) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1144006672784932904) (lf 974937) (lf 974937)) (node (lf 13872496543862660726840) (lf 1117002666804314170) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88858040197222780681601030) (lf 112161125400628) (lf 8707800044979138199594) (lf 88858040197222780681601030)) (node (lf 35738356244527) (lf 864774695634190360) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925351) (lf 1008900880973807660) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 8855365009061525962828) (lf 3244303) (lf 3244303))) (node (node (lf 15704875170) (lf 1117004870861127756) (lf 8707800052675719594040) (lf 15704875170)) (node (lf 13893165191) (lf 8855446045267516456984) (lf 13893165191) (lf 13893165191)) (node (lf 136904835670185) (lf 136347495333934) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 7674647250169005228040) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 8781587002582412951560) (lf 872488965)) (node (lf 59926403915789) (lf 1144037463741677664) (lf 1071984262045827132) (lf 59926403915789)) (node (lf 128106595147913) (lf 94561087356958) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148748914294828) (lf 1144024264971190318) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 81000834017446539126980612) (lf 878301992559493136) (lf 8781478919489890746382) (lf 81000834017446539126980612)) (node (lf 864788446778294416) (lf 819734300642885648) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843418129) (lf 954873077803057182) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 864791188308705334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988168) (lf 131954482479134) (lf 6789194543922755797030) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 9371954874934276915216) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 954855485616898088) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 8855337980866691924032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128487) (lf 105564055535674) (lf 1044931877553012784) (lf 57727649128487)) (node (lf 12886466742) (lf 7527091320773662916632) (lf 12886466742) (lf 12886466742)) (node (lf 15906709733) (lf 864785690750566444) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 9150666041026793046100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 1044925280483049484) (lf 4764852231)) (node (lf 61026184060971) (lf 7822104113566684741648) (lf 9003056057440805912656) (lf 61026184060971)) (node (lf 44535388921925) (lf 105557411610654) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574799) (lf 954863182198259764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113259362508934) (lf 1116999919636250640) (lf 6494019616045590200356) (lf 113259362508934)) (node (lf 31339638579237) (lf 1080943082922737680) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 1117009263874179102) (lf 132505178579145) (lf 132505178579145)) (node (lf 13724904574675183108148) (lf 8855337975369133785142) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6510092319) (lf 878301994438541356) (lf 8560145025396877279270) (lf 6510092319)) (node (lf 136901614297241) (lf 1080947480969068568) (lf 136901614297241) (lf 136901614297241)) (node (lf 761931) (lf 8265042157312772997160) (lf 761931) (lf 761931)) (node (lf 2040001) (lf 9150539929242110165056) (lf 2040001) (lf 2040001))) (node (node (lf 128104447402149) (lf 927847087293972544) (lf 9003083061446384140336) (lf 128104447402149)) (node (lf 12953575609) (lf 7379562404179991855128) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 8265042159511796252716) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 7010402333927667777544) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 96761050169356) (lf 79790579942186610048679940)) (node (lf 91277957943850287122169870) (lf 1008885487810887696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129756332400836) (lf 123151745187870) (lf 129756332400836) (lf 129756332400836)) (node (lf 1974385) (lf 1008911876090232884) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 1008895936929988632) (lf 7010564478907416199204) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 1080943082922786832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 8264916056523206393896) (lf 679955) (lf 679955)) (node (lf 17114783987) (lf 900825483422728250) (lf 17114783987) (lf 17114783987))) (node (node (lf 88253503491431971867082756) (lf 112163272884270) (lf 9002839863767970807850) (lf 88253503491431971867082756)) (node (lf 11585104751533025091634) (lf 774702702684110872) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101264080) (lf 9371954888128416448552) (lf 15101264080) (lf 15101264080)) (node (lf 3547567) (lf 8855365006862502707272) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034123400) (lf 954873085252239432) (lf 1062950674377441336) (lf 8560118009301034123400)) (node (lf 8412670172896167502018) (lf 8265060162915189489688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807456308923179341512744) (lf 9150593961442522431532) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211583) (lf 7674593206973476683784) (lf 3211583) (lf 3211583)))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 1044942872669356044) (lf 92919001391241)) (node (lf 62126769446929) (lf 9150341744470226436112) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 113254932627486) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 1144026463994478644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114361021636744) (lf 100066497314846) (lf 1098968476816998436) (lf 114361021636744)) (node (lf 135802505322663) (lf 9371846788543219826704) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 918826688061014056) (lf 974871) (lf 974871)) (node (lf 16712130793) (lf 1008918473160097850) (lf 16712130793) (lf 16712130793))) (node (node (lf 88859811120685952352403462) (lf 123158389325876) (lf 6789203556619568693296) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 1008889885857529880) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 94561892728876) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 9371900864724097204300) (lf 3424537) (lf 3424537))) (node (node (lf 26941055131661) (lf 1117005968225271886) (lf 9003056044246666379320) (lf 26941055131661)) (node (lf 57729259987013) (lf 9372026936926361485336) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 1116992771199516718) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457353) (lf 8560117987306438590472) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 1062924286098374664) (lf 90117)) (node (lf 33538124898317) (lf 1080980471888609364) (lf 1062953972912341052) (lf 33538124898317)) (node (lf 44535120437257) (lf 819747494782369822) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 918839882200645678) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 738668408241160206) (lf 7379382255801213173892)) (node (lf 91882494649641645356941328) (lf 774698304637599760) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53331750412361) (lf 139646432919582) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074449) (lf 1144027563506122804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14228324484) (lf 107215269134366) (lf 9002866882067200196644) (lf 14228324484)) (node (lf 9076653869361651826838) (lf 9150503874056812068880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 1116985074618105896) (lf 2023623) (lf 2023623)) (node (lf 16712114361) (lf 1080980466318344250) (lf 16712114361) (lf 16712114361))) (node (node (lf 1035927981128999074) (lf 139648916504628) (lf 828759092486406192) (lf 1035927981128999074)) (node (lf 34638576148527) (lf 83566776451096) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 1008900880973856812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 9372026965513663807564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 78069352218636) (lf 4630814725)) (node (lf 130304007577771) (lf 684626310210977808) (lf 8781532989073698357310) (lf 130304007577771)) (node (lf 128106595131529) (lf 900814488306286622) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 1008922871206674478) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603766799) (lf 900827137522073616) (lf 8781505941087655018510) (lf 25840603766799)) (node (lf 1466419) (lf 1080943082922688528) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 954875276826345502) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577896691) (lf 7379562420672666271798) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563877001) (lf 774711505823563816) (lf 828753594928267302) (lf 14563877001)) (node (lf 66524279119913) (lf 774702701744472088) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564368585) (lf 7379562412976084877352) (lf 14564368585) (lf 14564368585)) (node (lf 17114718399) (lf 8265060184905422045248) (lf 17114718399) (lf 17114718399))) (node (node (lf 57727649128485) (lf 131952334995514) (lf 8560145030894435418160) (lf 57727649128485)) (node (lf 17047216310) (lf 9150404799263056248856) (lf 17047216310) (lf 17047216310)) (node (lf 15906676901) (lf 1116987273641410604) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 9372063014101892137072) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 1044926379994693644) (lf 10134610055)) (node (lf 61026184060943) (lf 756683904920043536) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 123151745138718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361578709332567834670) (lf 105557411708980) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9346855575561) (lf 774708756306296856) (lf 7674611236765148987428) (lf 9346855575561)) (node (lf 33538930286629) (lf 7527091316375616405520) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353737) (lf 1117024657037197342) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114389) (lf 9371864823832450269238) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 1008900885470511148) (lf 792726996932493354) (lf 303139)) (node (lf 864792845495894168) (lf 6715371531134182948888) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12765696389844770111562) (lf 8855355982071061905448) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16712081601) (lf 9150666030031676768320) (lf 16712081601) (lf 16712081601))) (node (node (lf 97318121808009) (lf 1008913531800387648) (lf 9002839868166017318962) (lf 97318121808009)) (node (lf 1614019) (lf 8855301930079440338968) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 8265060173910305767468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 6789140484234552836104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014209028) (lf 3342709) (lf 101159096745996) (lf 79791760605869320014209028)) (node (lf 35737416622121) (lf 756683905322778640) (lf 35737416622121) (lf 35737416622121)) (node (lf 100948774286038799349235726) (lf 864791188308672542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 927851479636181044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 1116999920173121560) (lf 7674674287159932289060) (lf 5435957257)) (node (lf 101717107957911) (lf 7600923328666862616592) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063486623812) (lf 864783491727212584) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9372063017957968363702) (lf 1080969471201902650) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125905692598437) (lf 139651063988270) (lf 1062942977796046890) (lf 125905692598437)) (node (lf 33539064504365) (lf 7822194189957278826520) (lf 33539064504365) (lf 33539064504365)) (node (lf 876611) (lf 819749693805674540) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 9371900862525073948744) (lf 3326217) (lf 3326217))) (node (node (lf 90067113590792198824411146) (lf 927853686511222860) (lf 8560145035292481929272) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 8855364980474223640600) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 100059182432302) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473729) (lf 7674611221371986198536) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 8560145008904202862600) (lf 1106053)) (node (lf 26941055082509) (lf 1144030862041055299) (lf 1044942872669356092) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 918826688060915742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 1080969471201902638) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793767399556) (lf 878285499884830736) (lf 765690006005432334) (lf 7379454317793767399556)) (node (lf 106114751766673) (lf 7600833256674315042832) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412305) (lf 954868679756480542) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177961) (lf 1144030862041055284) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691241495) (lf 112163272884254) (lf 9002947946860493013028) (lf 3691241495)) (node (lf 31339772813353) (lf 9371873810140984098832) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 7822239234749645635624) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 1144037459110920250) (lf 8523833459) (lf 8523833459))) (node (node (lf 1384489) (lf 954870335600754742) (lf 8560118009296671146032) (lf 1384489)) (node (lf 69823216705583) (lf 927825091356950552) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258181) (lf 7084369473998944649260) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 8855446074954330406990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3408225) (lf 792723697592205324) (lf 1351813)) (node (lf 1062946280693907620) (lf 684626311687372816) (lf 9003056047545201262654) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 1008900880973791262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 1117024657037197358) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 954870333050617872) (lf 6494001601647080685604) (lf 43432789794823)) (node (lf 63225878454323) (lf 79168729939984) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709085573321) (lf 1144026463994478622) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 8265006136212335362102) (lf 2007157) (lf 2007157))) (node (node (lf 4228112399) (lf 1008898686447255592) (lf 855775192826740774) (lf 4228112399)) (node (lf 66524816023577) (lf 83566776270872) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 8265006128515753967656) (lf 16711950553) (lf 16711950553)) (node (lf 2089185) (lf 7822347334334842257472) (lf 2089185) (lf 2089185))) (node (node (lf 31339370061833) (lf 139648916504634) (lf 8560226095687728234544) (lf 31339370061833)) (node (lf 4362592305) (lf 918817891968040984) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 7822284272944942678060) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 828737101985054728) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 93462515236876) (lf 13356032135)) (node (lf 34637770743823) (lf 819734300642754576) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114897932) (lf 100059182432286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485263) (lf 116553870164020) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140973577) (lf 89620398686232) (lf 6789194542823244169252) (lf 1140973577)) (node (lf 11363716799950966136882) (lf 9150404794865009737744) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8855446076609906966728) (lf 6715389554328785485864) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523817079) (lf 8855392018564662329398) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351843) (lf 1144021519279570988) (lf 9002803834970951778346) (lf 1351843)) (node (lf 9150449853405433495704) (lf 8264898033328603856920) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 794719) (lf 9150512894450206359592) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 7822338331533634011208) (lf 3187075) (lf 3187075))) (node (node (lf 128104447385737) (lf 1080971125838446656) (lf 1098976173398392882) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 7600959361861928157208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 9150512896649229615148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 7674584199774221926408) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 107756703416332) (lf 92919001325703)) (node (lf 62125695688721) (lf 7084306408210998558736) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405666967695) (lf 1008906378532012062) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 1117002666804314164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697059465) (lf 107213658325022) (lf 9002839860469435924516) (lf 114908697059465)) (node (lf 135802505339063) (lf 9150449830861283524624) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154915848388) (lf 1008898681950552104) (lf 134154915848388) (lf 134154915848388)) (node (lf 13872496543863466164280) (lf 954873077803057210) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026913085091496068) (lf 107215269134388) (lf 8781505956480817807402) (lf 1026913085091496068)) (node (lf 1423172670715232300) (lf 9371720692151699734552) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1990885) (lf 918828887084220460) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 9150666034429723279432) (lf 3293453) (lf 3293453))) (node (node (lf 11544125602) (lf 1008918479804039244) (lf 7674728341350577111096) (lf 11544125602)) (node (lf 15503794375) (lf 8855392002071987912728) (lf 15503794375) (lf 15503794375)) (node (lf 128108474212521) (lf 113254932578350) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195205) (lf 7010555456314998652936) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 8707745983091911983112) (lf 1597575)) (node (lf 59926672416781) (lf 1117015863829921888) (lf 1062963868517138492) (lf 59926672416781)) (node (lf 128106595147973) (lf 1080956277062172702) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 1008916274136809518) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 878294295977984016) (lf 7674638246268285353998) (lf 42334217707533)) (node (lf 132504104607913) (lf 9150359758868735950864) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535388905489) (lf 1144019866924613662) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057660081) (lf 1117024657037197364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 123156241842206) (lf 765703200144965670) (lf 1253401)) (node (lf 35737953558553) (lf 9371900831738748370960) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 864783491727310888) (lf 5973385241) (lf 5973385241)) (node (lf 1999084) (lf 7600959383852160712768) (lf 1999084) (lf 1999084))) (node (node (lf 57727112241189) (lf 1080971125167358006) (lf 855780690384879664) (lf 57727112241189)) (node (lf 69823216672799) (lf 1116976278525083672) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 8264961094718503436332) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8855446078252865290324) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 855774093314916364) (lf 1006706695)) (node (lf 26941189349415) (lf 7379382255796850196496) (lf 8560226106682844512324) (lf 26941189349415)) (node (lf 5302231115) (lf 3490037790) (lf 5302231115) (lf 5302231115)) (node (lf 62129856929871) (lf 900819985864507444) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723237347941498886) (lf 1008913528579162128) (lf 7674593222366639472676) (lf 81605370723237347941498886)) (node (lf 16241811618) (lf 927820693310439440) (lf 16241811618) (lf 16241811618)) (node (lf 123709085573265) (lf 1144027563506122782) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306044981) (lf 7527172402059630149686) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6509813785) (lf 107213926809644) (lf 1062940778772791334) (lf 6509813785)) (node (lf 136902151184567) (lf 927825091356770328) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711884953) (lf 7527172394363048755240) (lf 16711884953) (lf 16711884953)) (node (lf 17114734785) (lf 9371873836529263165504) (lf 17114734785) (lf 17114734785))) (node (node (lf 97318121824421) (lf 900827140743299136) (lf 8781695110963702595632) (lf 97318121824421)) (node (lf 4362543153) (lf 1080947480969297944) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 9371810775139363586092) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 936823494652559368) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 1062942977795899404) (lf 40133852274697)) (node (lf 61027123585063) (lf 918813493921300496) (lf 61027123585063) (lf 61027123585063)) (node (lf 129756332400836) (lf 112155286732830) (lf 129756332400836) (lf 129756332400836)) (node (lf 1080995317913796814) (lf 918839882200645684) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398543) (lf 900827138058944536) (lf 8707655926492527198244) (lf 44533509398543)) (node (lf 31339772796967) (lf 918813493921529872) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 7527046293573482151976) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114800375) (lf 9371954895824997842998) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351717) (lf 105564055535662) (lf 7010591503803715354666) (lf 1351717)) (node (lf 33539064487979) (lf 774702701878804504) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 9371900844932887904296) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9371864833728054919240) (lf 3350935) (lf 3350935))) (node (node (lf 6789194545579406164104) (lf 1144021520621748288) (lf 882806686598266936) (lf 6789194545579406164104)) (node (lf 112713432342661) (lf 9150485864056349065240) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129453998121) (lf 9150539918246993887276) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178813) (lf 6789149491433807593480) (lf 3178813) (lf 3178813)))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 130849266171916) (lf 92918464454789)) (node (lf 62125695672337) (lf 7822176171160722800656) (lf 62125695672337) (lf 62125695672337)) (node (lf 130855844044942) (lf 105557411708958) (lf 130855844044942) (lf 130855844044942)) (node (lf 13577312605488510795824) (lf 1008918473160097844) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114358941237384) (lf 13086605342) (lf 1044925280483246116) (lf 114358941237384)) (node (lf 105015642841239) (lf 7822320286348798918672) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 92362869473320) (lf 729111) (lf 729111)) (node (lf 13872496542763149099064) (lf 1144024264971190330) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120685952419553314) (lf 112163272884276) (lf 8707908131370195288106) (lf 88859811120685952419553314)) (node (lf 35738356244511) (lf 900803493190025240) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 1080958476085477420) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 8265096220299510841420) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 1144026468625399884) (lf 8781587028970692018232) (lf 1417261)) (node (lf 15503777927) (lf 9150593950447406153752) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063176) (lf 139646432870446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375433) (lf 828737102253850632) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 9002947931467330224136) (lf 2483101701)) (node (lf 59927477723149) (lf 1117024659922944112) (lf 1071986461069115452) (lf 59927477723149)) (node (lf 119311039013061) (lf 94561490010142) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726093) (lf 1008918473160097838) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887797121270329483274) (lf 89619861815312) (lf 855761998687207438) (lf 9887797121270329483274)) (node (lf 1080969475564863656) (lf 79168729890832) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192777) (lf 1008916274136809502) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174948529) (lf 918834384642457654) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 136350381572126) (lf 7010555472807673069606) (lf 10268893321)) (node (lf 35737953542185) (lf 9150666003643397701648) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901705) (lf 1008898681950650408) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544365527102) (lf 9150485886046581620800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31338833174537) (lf 107215269134394) (lf 1062946276330930224) (lf 31338833174537)) (node (lf 139650863194294) (lf 7600878297068635340824) (lf 139650863194294) (lf 139650863194294)) (node (lf 16443580645) (lf 900814488306401324) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 9372026969911710318676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 1062939679260966924) (lf 9597689991)) (node (lf 34637904994343) (lf 8264825971336519286800) (lf 8781713142954398154832) (lf 34637904994343)) (node (lf 59928551710789) (lf 109955994992670) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 1008906378532012084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113259362508934) (lf 1144003925214478352) (lf 6567806592340562624548) (lf 113259362508934)) (node (lf 64325255864371) (lf 1116971880478572560) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 1144030862041055262) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724918087123332661300) (lf 9371846809433940754486) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 4362280977) (lf 864785697394393132) (lf 8781505954281794551846) (lf 4362280977)) (node (lf 106115288604825) (lf 1116976278524903448) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007709) (lf 9150485872852442087464) (lf 1007709) (lf 1007709)) (node (lf 1974497) (lf 9371900858127027437632) (lf 1974497) (lf 1974497))) (node (node (lf 101716705222823) (lf 927848738507571264) (lf 828760191998033970) (lf 101716705222823)) (node (lf 12953575601) (lf 7527136356769936703512) (lf 12953575601) (lf 12953575601)) (node (lf 16040911047) (lf 8855337969871575646252) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 7674485120582419595272) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 855780690384781324) (lf 79791760533807327459983364)) (node (lf 91277957943850287122137102) (lf 1080943082922557456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 131948911951902) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1080969471201902644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473613) (lf 1008913529116033048) (lf 8781451909986754379812) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 1116971880478621712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 8855211866882985787432) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 918839882200645690) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044227608610) (lf 116561319460910) (lf 855777391849996330) (lf 88255274414894044227608610)) (node (lf 11585104751533025091626) (lf 7084324427007554584600) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 843877) (lf 9150666016837537234984) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 9150512912042392404040) (lf 3178761) (lf 3178761))) (node (node (lf 8560118009301034107016) (lf 1008916278633300040) (lf 1071957873766400056) (lf 8560118009301034107016)) (node (lf 7822338331541218279556) (lf 8855355973274968883224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 9371954890327439704108) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 8560036922513145774088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 1062963868517138444) (lf 110511187435657)) (node (lf 91880723694654925561987088) (lf 9371702673355143708688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535523156041) (lf 116553870163998) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194349) (lf 954876376337989684) (lf 16175194349) (lf 16175194349))) (node (node (lf 1234031381231878163) (lf 107214597963806) (lf 7674701308757696561188) (lf 1234031381231878163)) (node (lf 7010591510958326464662) (lf 7600977371862391160848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 927833887449972776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130745) (lf 1080976068271767610) (lf 16712130745) (lf 16712130745))) (node (node (lf 100616656707719) (lf 131952334995508) (lf 801737494722134064) (lf 100616656707719)) (node (lf 69823350956087) (lf 1080947480969199640) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 864785690750517292) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 8855446073854818779212) (lf 3490073) (lf 3490073))) (node (node (lf 59926672416811) (lf 1117005970372755534) (lf 9003074058645175894072) (lf 59926672416811)) (node (lf 40136939708425) (lf 9372062965723380514840) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579047833768) (lf 105557411708974) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490121) (lf 855758700152324104) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 1071931485487333384) (lf 90119)) (node (lf 59927477723179) (lf 1117009266760155220) (lf 1071961172301299772) (lf 59927477723179)) (node (lf 57729259970569) (lf 92362869375006) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 927847081589604398) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7010501416418004992014) (lf 7379454313395251101828)) (node (lf 106114751766697) (lf 7084324422609508073488) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434569) (lf 900825483422728222) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194321) (lf 1008922871206674484) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 109962102112286) (lf 8560172045895129923620) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9371864802941729341456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 1144006672784982056) (lf 1630359) (lf 1630359)) (node (lf 16712016089) (lf 1144030862041055290) (lf 16712016089) (lf 16712016089))) (node (node (lf 1035920284480454790) (lf 139651063988276) (lf 7010591507102250238000) (lf 1035920284480454790)) (node (lf 34638576148511) (lf 864774695634239512) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1080958476085526572) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 9372062994310682837068) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122437) (lf 3490139) (lf 855761998686830604) (lf 1122437)) (node (lf 130303739125925) (lf 6198790635077291409424) (lf 8560226103384309628990) (lf 130303739125925)) (node (lf 128107132035209) (lf 918828887084204062) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057627309) (lf 1080987063388209198) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789811215) (lf 918841536031588368) (lf 7674728318260832927758) (lf 43432789811215)) (node (lf 32439284441139) (lf 1116971880478523408) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858317001) (lf 1008918473160097822) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 7527136373262611120182) (lf 16443662515) (lf 16443662515))) (node (node (lf 14564139161) (lf 878296496611885096) (lf 7010591501604692099110) (lf 14564139161)) (node (lf 66524279119897) (lf 83565970964504) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885013) (lf 7527136365566029725736) (lf 16711885013) (lf 16711885013)) (node (lf 140204243271870) (lf 8855355995265201438784) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 31338833158153) (lf 131954482479162) (lf 8707718983484380266544) (lf 31338833158153)) (node (lf 1581121) (lf 9371765728147973521432) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 7379562415175108132908) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 639585914816921608) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 792726996127137804) (lf 11208351879)) (node (lf 34637770743847) (lf 774698303697960976) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344237589254090412032012) (lf 131948911902750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110620845065368920025317422) (lf 109955995090996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973581) (lf 878296495538143256) (lf 8560054952304818077732) (lf 1140973581)) (node (lf 64325524332597) (lf 7822239221555506102288) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709085524113) (lf 1144046255204073502) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 7822347328837284118582) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 1008913530458210348) (lf 7010555475006696325162) (lf 319523)) (node (lf 1116998273120780456) (lf 756688304174596120) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321749) (lf 9150503887250951602216) (lf 6510321749) (lf 6510321749)) (node (lf 16711950529) (lf 9372026958916594040896) (lf 16711950529) (lf 16711950529))) (node (node (lf 128104984289445) (lf 1080969471201902627) (lf 855781789896507442) (lf 128104984289445)) (node (lf 1630403) (lf 9150449835259330035736) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8855355984270085161004) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 738665109706276872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 855785088431357964) (lf 84122371432583)) (node (lf 62125695688745) (lf 756683905725431824) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 900819985864507422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 954873077803057204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398537) (lf 1144003925751349272) (lf 8560118002699601379364) (lf 44533509398537)) (node (lf 135802102669491) (lf 7822284257551779889168) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368581) (lf 918826688060964904) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 1116998268757737530) (lf 2039929) (lf 2039929))) (node (node (lf 774711505958748292) (lf 107214597963828) (lf 1071950177185005610) (lf 774711505958748292)) (node (lf 35738221977645) (lf 8264916047727113371672) (lf 35738221977645) (lf 35738221977645)) (node (lf 106994141370981130044981282) (lf 94561892679724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 8855446071655795523656) (lf 3178765) (lf 3178765))) (node (node (lf 90068884532267570048622626) (lf 954875282128011340) (lf 8707718987882426777656) (lf 90068884532267570048622626)) (node (lf 5302198343) (lf 9150512885654113337368) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 3892740142) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 8560054936911655288840) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 8707718961494147710984) (lf 1335429)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 1062957271447273532) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 927833887449874462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 1116998268757737518) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 89619861585936) (lf 8560054940210190172174) (lf 1006739467)) (node (lf 132504104607917) (lf 7822194185559232315408) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434513) (lf 1008911876090232862) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 1080987063388209204) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893319) (lf 113262784528414) (lf 8707908128071660404772) (lf 10268893319)) (node (lf 31339772813337) (lf 8265096187314162008080) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288981) (lf 8264961092519480180776) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 1117024657037197370) (lf 8523833451) (lf 8523833451))) (node (node (lf 26940786663461) (lf 1008906383028650038) (lf 8707691961886615994416) (lf 26940786663461)) (node (lf 69823216705567) (lf 954846689523826712) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258149) (lf 7379517379178834346028) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 9150593980134220103758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3440993) (lf 801730896981164044) (lf 1613957)) (node (lf 129754184655018) (lf 6715299469142098378768) (lf 8781713133058793504830) (lf 129754184655018)) (node (lf 8560262138234951729288) (lf 1080958476085461022) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 1144050653250650158) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 1008885487810928656) (lf 6789149506826970382372) (lf 43433863667727)) (node (lf 92487031319406406334308386) (lf 864770297587728400) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 132505178595529) (lf 1008919572671741982) (lf 132505178595529) (lf 132505178595529)) (node (lf 66528306159701) (lf 8855301946572114755638) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777367054) (lf 1008913530189774888) (lf 882796790993616934) (lf 10551960982613777367054)) (node (lf 66524279021593) (lf 864774695634059288) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272217) (lf 8855301938875533361192) (lf 15101272217) (lf 15101272217)) (node (lf 2089153) (lf 8265069192104676802624) (lf 2089153) (lf 2089153))) (node (node (lf 57728186064937) (lf 900825483422728227) (lf 8707800048277673082928) (lf 57728186064937)) (node (lf 35738222010417) (lf 927825091356999704) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 8265006130714777223212) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 74770817318920) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 855777391849848844) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 79168729759760) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323589) (lf 3892740126) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452495) (lf 123151745237044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854089) (lf 107212584730648) (lf 792723698397610020) (lf 26939175854089)) (node (lf 11363716797751741530148) (lf 9371765723749927010320) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8265082710607389065360) (lf 774711498777133096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 9371900852629469298742) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368227) (lf 10939170862) (lf 801734196187250730) (lf 1368227)) (node (lf 1116998273120665752) (lf 8855193843688383250456) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 778319) (lf 8265096200508301541416) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 8265060189303468556360) (lf 3219847) (lf 3219847))) (node (node (lf 101716705222793) (lf 1116998271643877440) (lf 7674701316454277955634) (lf 101716705222793)) (node (lf 97926681115941660810297348) (lf 7822320290746845429784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 9371873825534146887724) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 8560027915313891016712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 114354578489356) (lf 110511187370119)) (node (lf 35737416605737) (lf 7379454313390888255504) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532684431) (lf 1080963973643681822) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 1144024264971190324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114910844559503) (lf 94568939094046) (lf 855774093315112996) (lf 114910844559503)) (node (lf 101717107859607) (lf 9371810759746200797200) (lf 101717107859607) (lf 101717107859607)) (node (lf 778329) (lf 1080956277062221864) (lf 778329) (lf 778329)) (node (lf 13872496543863466033208) (lf 1008916274136809530) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026915284114751620) (lf 109962102112308) (lf 9002866885365735079978) (lf 1026915284114751620)) (node (lf 1564735) (lf 83566373748760) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 927836086473179180) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 9372026963314640552008) (lf 3162383) (lf 3162383))) (node (node (lf 128654404575394) (lf 1080976073842098252) (lf 8560172056890246201400) (lf 128654404575394)) (node (lf 13490512007) (lf 9150539907251877609496) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803273) (lf 123151745187886) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 7674638242969750470664) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 106663500628100) (lf 3490133) (lf 8560226073697495678984) (lf 106663500628100)) (node (lf 33538124849165) (lf 1117015865977405536) (lf 1071971067906097212) (lf 33538124849165)) (node (lf 110514274869385) (lf 1116985074618007582) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749316948012) (lf 1080973869248479278) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 9887652990688889487364) (lf 89619861766160) (lf 7010564466812788293646) (lf 9887652990688889487364)) (node (lf 132503030800529) (lf 9371720687753653223440) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192781) (lf 918844280247222302) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145169) (lf 1144046255204073524) (lf 16175145169) (lf 16175145169))) (node (node (lf 1677910025) (lf 123158389325854) (lf 7010528451209908797478) (lf 1677910025)) (node (lf 66524816023607) (lf 8855446040869469945872) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288969) (lf 900812289283145768) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 7822320312737077985344) (lf 2089087) (lf 2089087))) (node (node (lf 31339370061863) (lf 1116999922186387510) (lf 882802288551755824) (lf 31339370061863)) (node (lf 69823216607263) (lf 1143997876691959832) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 9150404810258172526636) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 9150593983432754987092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 882795691481792524) (lf 2617319431)) (node (lf 34637904994347) (lf 7526956208386795044880) (lf 8707908152260916215888) (lf 34637904994347)) (node (lf 7181279307) (lf 100059182383134) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574823) (lf 918834384642424884) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113809185431687) (lf 1080971122617221136) (lf 8560036937906308562980) (lf 113809185431687)) (node (lf 133053122240674) (lf 954842291477315600) (lf 133053122240674) (lf 133053122240674)) (node (lf 132505178595473) (lf 1008922871206674462) (lf 132505178595473) (lf 132505178595473)) (node (lf 66528305913909) (lf 7822320307239519846454) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4362330129) (lf 107213926858796) (lf 1071947978161750054) (lf 4362330129)) (node (lf 101717107875993) (lf 954846689523646488) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 7600959370658021179432) (lf 778333) (lf 778333)) (node (lf 2040049) (lf 8265096213702441074752) (lf 2040049) (lf 2040049))) (node (node (lf 101716168335525) (lf 918839888039215168) (lf 8781713125362212110384) (lf 101716168335525)) (node (lf 11806208975238779568176) (lf 1116976278525132824) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 7527172396562072010796) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 6493893499862860808200) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 1071950177184858124) (lf 40134926016521)) (node (lf 61026049777679) (lf 927820693310259216) (lf 61026049777679) (lf 61026049777679)) (node (lf 15839396045) (lf 113254932578334) (lf 15839396045) (lf 15839396045)) (node (lf 1144046262788374734) (lf 927847081589604404) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1140957193) (lf 918841536568459288) (lf 6789203550022498926628) (lf 1140957193)) (node (lf 34638307680295) (lf 954842291477364752) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609772716176) (lf 7600833269868454576168) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712130791) (lf 9150666024534118629430) (lf 16712130791) (lf 16712130791))) (node (node (lf 29140078370853) (lf 107215269134382) (lf 7674674290458467172394) (lf 29140078370853)) (node (lf 34638576115755) (lf 774702702281457688) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 8855446054063609479208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 7822347338732888768584) (lf 3482023) (lf 3482023))) (node (node (lf 8560081976655523119240) (lf 918844288233209928) (lf 936849882932019256) (lf 8560081976655523119240)) (node (lf 125908377215173) (lf 9371846792941266337816) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 9371900847131911159852) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244349) (lf 747672308961034248) (lf 3244349) (lf 3244349)))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 134148203708428) (lf 110510650499205)) (node (lf 62126769446953) (lf 8264898028930557345808) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071971074416623758) (lf 109955995090974) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488242360368) (lf 1080976068271767604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936845489248256136) (lf 10939170846) (lf 1062939679261163556) (lf 936845489248256136)) (node (lf 135802505322675) (lf 8265042144118633463824) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 864783491727261736) (lf 974919) (lf 974919)) (node (lf 16712130805) (lf 927853678659469370) (lf 16712130805) (lf 16712130805))) (node (node (lf 88859811084653856798556166) (lf 116561319460916) (lf 8781695107665167712298) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 927825091356901400) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 1116987273641312300) (lf 1892547) (lf 1892547)) (node (lf 3358995) (lf 8855392030659290234956) (lf 3358995) (lf 3358995))) (node (node (lf 26941055131685) (lf 954876383787122766) (lf 9002947957855609290808) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 9371954879332323426328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063144) (lf 100059450884142) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408201) (lf 7231952413996934955016) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 4630585349) (lf 3473751) (lf 8707908112678497615880) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 1117024662070427760) (lf 1099008059235991612) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 819749693805658142) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 1117004865827602478) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887797121270128132100) (lf 107212047859728) (lf 1062927584633257998) (lf 9887797121270128132100)) (node (lf 1080961228892078224) (lf 864770297587679248) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53331750363153) (lf 1080973869248479262) (lf 53331750363153) (lf 53331750363153)) (node (lf 8892402629997261095088) (lf 954863182198292534) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 136352529055774) (lf 8560081975002093977638) (lf 12416393367)) (node (lf 35737953542169) (lf 9372026932528314974224) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 1080956277062320168) (lf 5973286937) (lf 5973286937)) (node (lf 14093884494345342271550) (lf 9371846814931498893376) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57728185999399) (lf 116561319460922) (lf 1098975073886765104) (lf 57728185999399)) (node (lf 139650863194294) (lf 7822239225953552613400) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241477) (lf 954857684640153644) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 9150666047623862812768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 1071946878649925644) (lf 10134560903)) (node (lf 26941189316623) (lf 8855121781696298680336) (lf 8781713156148537688168) (lf 26941189316623)) (node (lf 44535388872717) (lf 112155286683678) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 1080963973643681844) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13825605775) (lf 1144021517400522768) (lf 6789167521225479897124) (lf 13825605775)) (node (lf 33538661834789) (lf 1143993478645448720) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353741) (lf 1080987063388209182) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114419) (lf 7822338321638029361206) (lf 16712114419) (lf 16712114419))) (node (node (lf 6509764625) (lf 878307491996762156) (lf 8560226090190170095654) (lf 6509764625)) (node (lf 136902151184553) (lf 1143997876691779608) (lf 136902151184553) (lf 136902151184553)) (node (lf 680011) (lf 9371846801737359360040) (lf 680011) (lf 680011)) (node (lf 1974465) (lf 8855446067257749012544) (lf 1974465) (lf 1974465))) (node (node (lf 97318121824393) (lf 954868685058244672) (lf 7010591508201761865778) (lf 97318121824393)) (node (lf 12953526449) (lf 7600923333064909127704) (lf 12953526449) (lf 12953526449)) (node (lf 16040911015) (lf 9150485875051465343020) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 8781289765007005958152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 936845484885409804) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 1116971880478392336) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 136347495333918) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946257) (lf 1116998268757737524) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957261) (lf 1080953530968047640) (lf 9002812838871671652388) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 1143993478645497872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 9150359772062875484200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 927847081589604410) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 123158389325870) (lf 882798990016872490) (lf 88255274378863047984037892)) (node (lf 11585104751532957909034) (lf 7379472332187444281368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 876645) (lf 9372026945722454507560) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 9371873840927309676616) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 1008916280780783688) (lf 1098979471933276216) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9150503878454858579992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487591464) (lf 9150666019036560490540) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375425) (lf 8781397851398063046664) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 1062977062656868364) (lf 110512261177481)) (node (lf 91882494649641645491191848) (lf 774698303832293392) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750412365) (lf 123151745237022) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107217) (lf 1008919572671742004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253509) (lf 10939219998) (lf 8560145024297365651492) (lf 1253509)) (node (lf 9076653869361651925158) (lf 7822338300747308433424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 954855485616848936) (lf 1777863) (lf 1777863)) (node (lf 136905775456441) (lf 1144026463994478650) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005875314855) (lf 131954482479156) (lf 7010564485504485965872) (lf 127005875314855)) (node (lf 35738356146207) (lf 1116976278525034520) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 900814488306352172) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 9150593979034708475980) (lf 3522841) (lf 3522841))) (node (node (lf 33538124898341) (lf 1008922875703066708) (lf 882809985133166652) (lf 33538124898341)) (node (lf 44535120453641) (lf 774711497837576222) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052578913616040) (lf 123151745237038) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 882780298319200264) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 7231979435594699227144) (lf 548871)) (node (lf 59926403964941) (lf 1117009268907638868) (lf 1098982770468175932) (lf 59926403964941)) (node (lf 57729796874249) (lf 864783491727163422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 954868679756480558) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 8781388847497343172622) (lf 7379454317793297612932)) (node (lf 97318390276241) (lf 7379472327789397770256) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523123217) (lf 918839882200645662) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194289) (lf 1080980466318344244) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080579607) (lf 109964249595934) (lf 8560226089090658467876) (lf 2080579607)) (node (lf 1515577) (lf 7822347307946563190800) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 819747495050919976) (lf 2023575) (lf 2023575)) (node (lf 16712016057) (lf 1080987063388209210) (lf 16712016057) (lf 16712016057))) (node (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 7231952435987167510576) (lf 8486322021408760414342)) (node (lf 69823216705591) (lf 900803493190074392) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 1144008871808237612) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 8265096221399022469198) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 936826793187459084) (lf 11074084997)) (node (lf 130304007577765) (lf 6346364587667236257808) (lf 8781587032269226901566) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 927836086473162782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676941) (lf 1117015860944044078) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863553039) (lf 927848735286345744) (lf 8560226076996030562318) (lf 43433863553039)) (node (lf 63225610018867) (lf 1143993478645399568) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709085573325) (lf 1080976068271767582) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880243) (lf 7600923349557583544374) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667656) (lf 107213658423336) (lf 7674674288259443916838) (lf 972878684850667656)) (node (lf 35737953443865) (lf 83566373617688) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 7600923341861002149928) (lf 14564368537) (lf 14564368537)) (node (lf 2089209) (lf 9150503900445091135552) (lf 2089209) (lf 2089209))) (node (node (lf 57728185999397) (lf 136350381572154) (lf 8781505959779352690736) (lf 57728185999397)) (node (lf 4362592317) (lf 864774695634288664) (lf 4362592317) (lf 4362592317)) (node (lf 16443547813) (lf 7527136367765052981292) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 738665108095467528) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 801734195516096524) (lf 13355835527)) (node (lf 25841409253391) (lf 79167924453392) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 136347495284766) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090831) (lf 112155286782004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 89620398637080) (lf 8707628904894762926116) (lf 26939175854093)) (node (lf 64325255864357) (lf 8264961079325340647440) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178546321) (lf 1144050653250650142) (lf 132505178546321) (lf 132505178546321)) (node (lf 1117027414004498644) (lf 8265069186607118663734) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 352291) (lf 1080971124496269356) (lf 8560081977201117233194) (lf 352291)) (node (lf 1116998273120780440) (lf 7084306412609045069848) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321741) (lf 9371864816135868874792) (lf 6510321741) (lf 6510321741)) (node (lf 1144050660901912768) (lf 9372062987713613070400) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 101716168319113) (lf 1080969474624847936) (lf 1062947375842558002) (lf 101716168319113)) (node (lf 1613893) (lf 9371810764144247308312) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 9150503889449974857772) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 7010501413119470108680) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 1044936275599491084) (lf 92918464454791)) (node (lf 35737416622097) (lf 6715371526736136437776) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929432590) (lf 918834384642424862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 1008916274136809524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219409) (lf 1144021517937393688) (lf 8707691955289546227748) (lf 5436219409)) (node (lf 105015777091751) (lf 8265006115321614434320) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449557) (lf 927833887449923624) (lf 16443449557) (lf 16443449557)) (node (lf 66528306077753) (lf 1144019866924613690) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026915284316102818) (lf 13086703668) (lf 1098971775351881770) (lf 1026915284316102818)) (node (lf 11658630518499585720364) (lf 8855211858086892765208) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1892581) (lf 864785690750468140) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 9150593976835685220424) (lf 3195149) (lf 3195149))) (node (node (lf 90068884478223274941366282) (lf 954875284275494988) (lf 8781505964177399201848) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 9371873814539030609944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 105557411659822) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 6789194527430081380360) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 8781505937789120135176) (lf 1597573)) (node (lf 33538393350157) (lf 1080987066810892384) (lf 1071964470836232252) (lf 33538393350157)) (node (lf 99135754527527676485861384) (lf 954855485616750622) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 1144019866924613678) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885787659) (lf 107212047630352) (lf 792711603769704462) (lf 2885787659)) (node (lf 132503030833297) (lf 8264916043329066860560) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 1080969471201902622) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177937) (lf 1117015860944044084) (lf 16175177937) (lf 16175177937))) (node (node (lf 12282175639) (lf 116559171977246) (lf 8781695104366632828964) (lf 12282175639)) (node (lf 66524279136309) (lf 8855391997673941401616) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 9150404808059149271080) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 1144046255204073530) (lf 8523833403) (lf 8523833403))) (node (node (lf 31338833174565) (lf 1008913531129298998) (lf 8781478938181588418608) (lf 31338833174565)) (node (lf 34638307647519) (lf 1008889885857579032) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 7600878308063751618604) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 9371954909019137376334) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 828752495148040204) (lf 13221798021)) (node (lf 129753983303844) (lf 684626312090026000) (lf 9003074061943710777406) (lf 129753983303844)) (node (lf 8560262142083443769480) (lf 1116987273641295902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855504637150434525356) (lf 100059450884148) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81604190059559036492267526) (lf 1008895936393117712) (lf 747687702123823140) (lf 81604190059559036492267526)) (node (lf 12215279778) (lf 900799095143563280) (lf 12215279778) (lf 12215279778)) (node (lf 114912858284177) (lf 1080977167783411742) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306159669) (lf 9150449851752004452406) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080579601) (lf 1116985077504344104) (lf 936839987327369254) (lf 2080579601)) (node (lf 106115288719529) (lf 900803493189894168) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711885001) (lf 9150449844055423057960) (lf 16711885001) (lf 16711885001)) (node (lf 17114800369) (lf 8855365002464456196160) (lf 17114800369) (lf 17114800369))) (node (node (lf 57727649128457) (lf 900825489529700416) (lf 8781587024572645507120) (lf 57727649128457)) (node (lf 4362575929) (lf 954846689523875864) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 8855301941074556616748) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 855758700151930888) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3342701) (lf 936842186350477324) (lf 1122313)) (node (lf 61026049810447) (lf 864770297587548176) (lf 61026049810447) (lf 61026049810447)) (node (lf 129756332400836) (lf 105557411659806) (lf 129756332400836) (lf 129756332400836)) (node (lf 9372026984762366017742) (lf 131948912001076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361898505) (lf 864780748853870616) (lf 7010555471708161441828) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 864770297587777552) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8855378520966094717072) (lf 7084324435803647606824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800631) (lf 8855446061760190873654) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400995) (lf 13086654510) (lf 8781451913285289263146) (lf 1400995)) (node (lf 34638710399027) (lf 9150341748868272947224) (lf 34638710399027) (lf 34638710399027)) (node (lf 1040479) (lf 8855392010868080934952) (lf 1040479) (lf 1040479)) (node (lf 3252619) (lf 8855355999663247949896) (lf 3252619) (lf 3252619))) (node (node (lf 128105521225897) (lf 1116999922857476160) (lf 9002866889763781591090) (lf 128105521225897)) (node (lf 117111747322053) (lf 8265042148516679974936) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 8265096202707324796972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 8781388844198808289288) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 127550328635404) (lf 110512261111943)) (node (lf 62125695672361) (lf 7527028265980833103888) (lf 62125695672361) (lf 62125695672361)) (node (lf 130855844044998) (lf 1116992771199516702) (lf 130855844044998) (lf 130855844044998)) (node (lf 13577312605488510992464) (lf 927853678659469364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114910844559497) (lf 107213926793246) (lf 882795691481989156) (lf 114910844559497)) (node (lf 135802102669479) (lf 7527172381168909221904) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 1116985074618056744) (lf 729159) (lf 729159)) (node (lf 113643491687329514818043960) (lf 1080973869248479290) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 30239724216359) (lf 109964249595956) (lf 8560172049193664806954) (lf 30239724216359)) (node (lf 35738356244535) (lf 819738698689396760) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876131) (lf 954857684640055340) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 8265069198701746569292) (lf 3211535) (lf 3211535))) (node (node (lf 128654404575394) (lf 1117004868713644108) (lf 8560226100085774745656) (lf 128654404575394)) (node (lf 15503843527) (lf 9371900836136794882072) (lf 15503843527) (lf 15503843527)) (node (lf 132506789159081) (lf 131948911951918) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342661) (lf 8560081958509419560968) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 8707800026287440527368) (lf 1089541)) (node (lf 59927477723173) (lf 1144037461594194016) (lf 1062977062656868412) (lf 59927477723173)) (node (lf 114912455614601) (lf 1144006672784883742) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 1117002666804314158) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9887797105876965343236) (lf 107212047810576) (lf 8560117990604973473806) (lf 9887797105876965343236)) (node (lf 132504104607889) (lf 79168327237648) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395921) (lf 927851479636181022) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175145137) (lf 1144050653250650164) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825410057) (lf 131952334995486) (lf 8560054953404329705510) (lf 3825410057)) (node (lf 66524279136297) (lf 9150593946049359642640) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 918826688061063208) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529118) (lf 8265042170506912530496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663433) (lf 1144014371850010678) (lf 936845484885508144) (lf 26940786663433)) (node (lf 96114251527134608856891438) (lf 7084369463003828371480) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6778560549) (lf 9371765739143089799212) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 9371954912317672259668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 936838887815544844) (lf 2617368583)) (node (lf 26941189349391) (lf 7600743184681767469072) (lf 8781695128555888640080) (lf 26941189349391)) (node (lf 1679437) (lf 3892690974) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 927841584031383604) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9664848006) (lf 1116982327450206224) (lf 8781397866791225835556) (lf 9664848006)) (node (lf 33538930286643) (lf 1008885487811067920) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085556937) (lf 1080980466318344222) (lf 123709085556937) (lf 123709085556937)) (node (lf 64328208916533) (lf 8265042165009354391606) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 6509813777) (lf 819749701120606252) (lf 7231979452087373643814) (lf 6509813777)) (node (lf 136901614297257) (lf 1008889885857398808) (lf 136901614297257) (lf 136901614297257)) (node (lf 761939) (lf 7822320299542938452008) (lf 761939) (lf 761939)) (node (lf 2040033) (lf 8855392024062220468288) (lf 2040033) (lf 2040033))) (node (node (lf 92919941079177) (lf 918841539252813888) (lf 9003074054247129382960) (lf 92919941079177)) (node (lf 106115691389105) (lf 1143997876692008984) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257863) (lf 7822320301741961707564) (lf 15638257863) (lf 15638257863)) (node (lf 3309873) (lf 639585917903945736) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 828759092217905164) (lf 40134926082057)) (node (lf 61027123585039) (lf 954842291477135376) (lf 61027123585039) (lf 61027123585039)) (node (lf 15839371460) (lf 116553870114846) (lf 15839371460) (lf 15839371460)) (node (lf 1144046262788341966) (lf 954868679756480564) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 26939175837705) (lf 927848735823216664) (lf 801730897652367396) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 1008885487811117072) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696403) (lf 7822194198753371848744) (lf 696403) (lf 696403)) (node (lf 16712130743) (lf 9372026953419035902006) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528894341157) (lf 109964249595950) (lf 8560118005998136262698) (lf 55528894341157)) (node (lf 11584834534455804051498) (lf 6715389545532692463640) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272273) (lf 9150593959243499175976) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 8265069196502723313736) (lf 3514795) (lf 3514795))) (node (node (lf 8560118005452542083208) (lf 927851487487967304) (lf 1044936275599523896) (lf 8560118005452542083208)) (node (lf 117111747289221) (lf 7822338305145354944536) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751488355205487820840) (lf 8855446056262632734764) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326269) (lf 7010510420318724866056) (lf 3326269) (lf 3326269)))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 1071961172301299724) (lf 110511187370117)) (node (lf 62125695639569) (lf 8855193839290336739344) (lf 62125695639569) (lf 62125695639569)) (node (lf 130855776862350) (lf 112155286781982) (lf 130855776862350) (lf 130855776862350)) (node (lf 13577312604388730732592) (lf 1117004865827602484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936845489248256136) (lf 13086654494) (lf 1071946878650122276) (lf 936845489248256136)) (node (lf 105015642742935) (lf 8855337954478412857360) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 900812289283096616) (lf 581655) (lf 581655)) (node (lf 136905775554745) (lf 954875276826345530) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88859811120682653817520134) (lf 123156241842228) (lf 9003083058147849257002) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 954846689523777560) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892515) (lf 1144008871808188460) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 9150539935839179931724) (lf 3375385) (lf 3375385))) (node (node (lf 33538393350187) (lf 1008919579315667022) (lf 8781695115361749106744) (lf 33538393350187)) (node (lf 1646665) (lf 9150666008041444212760) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 864791188308672558) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424585) (lf 7674674271766769500168) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 2483134469) (lf 3490135) (lf 8781695088973470040072) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 1144050655733727352) (lf 7674728344649111994430) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 94561892663326) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823949) (lf 1008919572671741998) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270329483268) (lf 864780748316999696) (lf 1071934784022216718) (lf 9887797121270329483268)) (node (lf 1080969475564863632) (lf 918813493921431568) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843385361) (lf 1117002666804314142) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 1008906378532044854) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 139648916504606) (lf 6789203551122010554406) (lf 101715094462601)) (node (lf 66524816023605) (lf 9372062961325334003728) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901657) (lf 1116985074618155048) (lf 8120901657) (lf 8120901657)) (node (lf 115457101795695841518534718) (lf 7600977398250670227520) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112241161) (lf 123156241842234) (lf 7231979457584931782704) (lf 57727112241161)) (node (lf 17047224511) (lf 8264961083723387158552) (lf 17047224511) (lf 17047224511)) (node (lf 15638241445) (lf 1008900880973905964) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 9372026976508780085344) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 828753594659684364) (lf 11208302727)) (node (lf 61026184060967) (lf 9150269686876188377104) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 113254932529182) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 1116992771199516724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13825597574) (lf 89620398456856) (lf 765702100633337892) (lf 13825597574)) (node (lf 64325524299827) (lf 819734300911386640) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709085556881) (lf 1117015860944044062) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 8265060179407863906358) (lf 16443662549) (lf 16443662549))) (node (node (lf 6510092313) (lf 918828892922937388) (lf 8707908129171172032550) (lf 6510092313)) (node (lf 136902151184537) (lf 6346436649659320827928) (lf 136902151184537) (lf 136902151184537)) (node (lf 1007699) (lf 7600977385056530694184) (lf 1007699) (lf 1007699)) (node (lf 1843393) (lf 9150593972437638709312) (lf 1843393) (lf 1843393))) (node (node (lf 128104984289447) (lf 954870336271843392) (lf 7674674294856513683506) (lf 128104984289447)) (node (lf 106115624272048) (lf 7822284261949826400280) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781927) (lf 9371846803936382615596) (lf 16577781927) (lf 16577781927)) (node (lf 3506485) (lf 6125057697579801018376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605869319544422404) (lf 3195253) (lf 1062946276330831884) (lf 79791760605869319544422404)) (node (lf 35737416622125) (lf 1143993478645268496) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 139646432870430) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946225) (lf 1144019866924613684) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398541) (lf 1080971123154092056) (lf 828752495416639524) (lf 44533509398541)) (node (lf 105015777091763) (lf 7379562399781945344016) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544200349672429731908) (lf 9371720700947792756776) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783927) (lf 954868679756480570) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414891845003001860) (lf 131954482479150) (lf 936842186350624810) (lf 88255274414891845003001860)) (node (lf 35738222026805) (lf 7527046284777389129752) (lf 35738222026805) (lf 35738222026805)) (node (lf 876647) (lf 9372062974519473537064) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 8265096218100487585864) (lf 3227913) (lf 3227913))) (node (node (lf 32438747504683) (lf 1080973874818842696) (lf 7231979461982978293816) (lf 32438747504683)) (node (lf 8412670170696942895236) (lf 9371864807339775852568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 9372026947921477763116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 765686707470549000) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 6125057700878335901710) (lf 110512261243017)) (node (lf 91882494582086001678942224) (lf 774698304234946576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434573) (lf 131948912001054) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 1080977167783411764) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1745049) (lf 13086703646) (lf 8707718976887310499876) (lf 1745049)) (node (lf 9076653869361651925142) (lf 8265060158517142978576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 1008898681950601256) (lf 2023641) (lf 2023641)) (node (lf 16712114409) (lf 954876376337989690) (lf 16712114409) (lf 16712114409))) (node (node (lf 127004935774343) (lf 136350381572148) (lf 8560090987698906873904) (lf 127004935774343)) (node (lf 69823350956079) (lf 1143997876691910680) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 918828887084269612) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 9371954907919625748556) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 1008922877850550356) (lf 936853181466918972) (lf 24741897609229)) (node (lf 57729259986953) (lf 92362064068638) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 139646432919598) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 936823494652952584) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p35829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x524003814b0b0e3f8c4278ff1127e3fdc7ff8ce586a2402416f82ae927f213c7f8814b127d213e0a48587000e3f8c3ccc3531ffd161e0b081f303160524003809d1fda089480b8fff1f661e647f892c5259e0afc1528ff7203606d40e492d11fb240542d781730b0e19a43ce86190ea6213a3ccc149000e0d7c0c5809d1fda052c94f82af20360b441628ff7036a072416f8fd9202a40242d7866904761e6413e483d90ea1e520a4c14b028a05247ec8ff1107a06d47fb893f9ffe0b1494f901a909300ac961483d828e3f8c0a585630b4608940b34007800e052c41e85a30b0920f60038562906f052c01785a902d505960a5802b02c9158e308901b202e02747f6814b1ffe3ecc16282bf1fee3fc4015816b0ad6167c2d482b1202a404422c82e105be11047ec8563201118460a585a70b0b00ac0b54563833208ec67242a78b661bfc2fa4007a53a3fc496392c9253a3fc40c5809d1fda06d40e48fd9202a16bc95b858502c220f41128fff202e0afc2c3866920360a9c41b80070782158c0ba90110f2a49bc3a584371092184a153c561054e05cc3ca874b1092184241bc09d1fda072480a90170cd23ffc0da8fd90b5e062c41b81730f2a1d2c49f4837813a3fb40e49015202e19a42c38fff036a3f642d7818b05a20b54804893f0e9620dc2b28601259a406249fc7b1257d20f695b81c9202a06d47ec85af25924a747f8818b1fc64ac43ec82a70f421d343cb8175000e24fc80b8587107924fe94e8ff11ffe0afc959458580564adc0e49015036a3f642d792c9253a3fc40a5816d0b0a168c2d485a7202e404480d83c10d4220f449f8fe28f331ed40b9874f8e9e1e6249fc14b02da16a480885a3202e3ecc22c8441127d20f696086030f4a15943a9883ca537052c015929aa5a7052c15d92cb20354b2694e8ff1013a4b3c964927ea5a310dc220926f20214b3e04e8fed02964b147fb81b51fb208fc32b9018a59b0ee439183a0a59700ac2d3816c88db0f14023846d0b760fd2964c1b5258f3fdc962c2b71ffd4a760a5802b253a4b0e0b6856b05654b0630181e4a57f0ec413e52af8cb21c8c32847d9813a4abc7f643978f661f6413e83970cb219a43318715202e40643038650a57b3f8c95f8feca53b4af40a5929f055e406c16892b1253a3fda95fd27f046a0bc480452b1a5623f8a95ec14b044a4a7c38952bb8f2a21d43d852b982220c0a95bcfb3013a3fb41078ffea56b1ec413f52b38e22406a958c18b013a3fb40da81c91fb249fc80a85af02e61e5c3a687a1255f3ecc04781f903c54ab63cb92ab90ee1e8294cc1b302964aa494c8168a553002c0c2857103d935fe0a5816c90c3185c3b2485f878600bc2d483dc90971c8c3a34841878600bc2d483de8d77052c2cf81668c2f21d43cf409d813a052c0158617202e168c0b646179f66185c10d8ffe8c2f00ac04e92a91fee052c0b685a90b4e404480d84411ffe183416284591afd02760a581f3044e088480b8fff1fc6180c015809d20220f0c2d4816b031606cc0e081c51fb23fdc80a85af0c2e0f7c3f6884c8c2f161c1e184db09d2406c16286e70d76217c430874d0e9e210442585db0c2e0fdc21b83dc909b0f0c00a47ed87da040c298842e8ed7213434fc8270ed5163e3b488650fd902767d98227202e11042c78fff04423f8c015808f0c06051c0f9814b013a05ac2b5861710921d2c3cf81e906a64aaa04ecfb30042089c80b844104423f8c04781f3029606cc0e28fd9202a16bc34f874b01391a7e80b8fb30b1e0f040478603028e3ffc3cf883703d215941a9869f25570acc7f852a980560704953c14b02c94a960a5802f0b5205a2951c84b254321943c7529f8d4a0aca94ec2c51ffd24fe49f929b82da4a662b481ec813b1d9404e5297847e406430581eca52b14842ac5293828e00dc12381748eff21f43bf52918b6617ca947c15105654a3624885cf24694a2e01a85af02e94a2666e85d31b794a1e0a88014a50b07640e9859f0be549de30481f08ff321ac43687e08eaf49dc6048c9f0ba232723aac86f10e21d543ab87f90ef6103427b8118a50721bc940c85b0ff149fe7ec8fed04663f8a93ec529098a156293dcb2f1672173c59d527998a231742e78c5aa4ef49dc60a85cf182549de2e985d5198517f634a85fb8bfa159c2fd52758d360a82939c5210a1149c625384708863182c32942b5856a15e40f8442b886213f4215526f878613a42d283e0a4db052c2d4816ca4d71c843a3526981462c940538b32a4cf14c409352659056177e43c88108bbb177c2ad85dc90131d5c404526387d21294238526187d211d27e8cfd11fce06747f746578c1607c232ac6570ae2195292fc33924bb14cc093525b8f0e20cc442480d8fd621dc40652598b5a181432252578b3617ca92ac61b0c4e160a929c61d0c52160a928c30906de493e15282daa49b01fc216524b854a0d7c1654981930225fc2c152498a3e0c6437652478cc2197490b5245a48a491c65f8135162d491e09c814114b949166488f3f026e2baa29ac53519223cfc0998bc48a6b491465f813117e513b626b84ed0a6a138271fd2471c7e3abc1868e5ca48f2f145d18309172538fe18e83131c7d491609f81391675490e80c90170cbe3fb2920c02b02d948fe0a1815ca06b40d400f801b1f6140d681a80191f91) (ReplayFast.packedGroup 6 0x336e2a786cb19b53f460a781ee99bb0e446644cdb8c7619d438e926f10a50b7627984f105b901562ea851b00aa0f94243840c99b319d442cc85b10b1335e2e886f099a70f542754cd18f8620a2667d11d03623f423d7c7e70f5d33260b782dc97fb12b49304b3f91061eae42d87aa94c3204437642fd8b9e103217dc2fb0a0e0bf2492c46b0179248e03d92668f8f2ff43e38b3f0266336409889248f8f1f1c66c8923124b1cfc66749238f8e3364296855917fa3fc466e813514c249f426484bf19a2336c669851b0b9e3fc466e80ff1992335c18f86b509ae152437984e11023177c43447c78f8e149c66b85450a6233445fe8139199e154439e8cdb259e20ac43c88110a8a3fc466e92d725611f1e5fe8139199e1f1c198813714c2043c49189252596049a96dc31f25b31ad4376529b85b6337e1ac87c50f9f21e43e74cd589ae0f2426e47c390fa1f0a666c2a523791f1e66a872d0f8d332e376929b0f851f1e6658ff119ba337c5fe810b072633343879241110221b43e3924f1991206693788668dbb21f440c84fa8db31b6436e8582a5af1ad466447e58fce1f9266acccb1fe2337466783150d9a2ff42a8810b026204d409c8b3f14c23364296855924fa13242598cd119b6335428d85cf07ca1bc4433887d103213ec26b80ff19ad4b56441880790b6201a969c62125a3130422a524f8d9a0c3c92752c98a36173c3784ff1a5923fc294fc54f072a4a7a964c73925914b3e28a849b0aa94b362dc85f6a5934b2466752cb804a019400a52c982722ff2963c4b508e9114e26b850d0aaa137c23c83c708a51e263f38788a58b12fc2ac52c385b64b0643687c68ef321b43bc52bf8daa1b442c1525ba4b649020aec15d10f54af61e784eaa56f12a42284831906620c23d0c6070cf21e82045c3ed0a110226044800b01154ace3188674a56303fc66b84d70a1a1382957c2a523894a7e31d871aa53b0c3416d47cb8fce1f2a49fc93f102149fe414926f90fa21ea921c54f0d9e0dec38c52418a9e1b3c1c98718a03303f400a4ff18e6e33627f6c3e9085d3f8e15282ca9fb3103c3fac81110f21fd27d9c2a506b124fe43c887e8f0f20cc3c34863906220cc438415d90fa1f72011c02302b91f6602e87958f2a21d43ad47d58b8216fc28443978c1619420f0c14d03c20bbc28485c1072d07860a68183068a1b540f042b38af215f4159477b90661dea3dcc5990be91e862cc862e8f1f1f543c7479f8a5e14223ccc151253d1df6303822e8e9b1814127809103cd1d2e2dc81bf0555180e02185088ac316cc32843ad8122091c0f34397809606121b3c83d0f150ac62b5862e855f0fac21742ad83263f6213ec151055d09ee1f6801483d3054415841e58a4614220f0c5c10a110276016926e800f052c04e8fed0efa062c95b893f1fc6051c92081b503723fdc80a80071ffe0eb40f0900906a21f643cf87a10e961d343d8827d04f6198c80c85bd1f66031c7dd804503120b441cb41e1813a3fb43be9241036a3fdc7ff83ad000e07840dc9015127e4adc0c5822d03ca1e7c3a587b104fa198c80c85bd0c0e4aba0f2c0072482052c9218ff105e20aba003c93f1fc6027493f92bd1fe21e640f2809d127e49fc95e8ff11fc60b440a392b7000e07a42b082ad0f721d2c1b38ffe83d3079449f8fe3028e4adc0038fff1f66023c30181e883cb02747f6877d248206d41d98ff683c324fc7f192b7000e07946b081e11af11d4e3a9886283cb07947ff484390ca210a93fd241127e3f8c04e8fed029649fa0f2c93f1fc64adc00381e51fe20d4c6bc41e5813a3fb43be9241036a3fdc1d6893f1fc6051c95b8007253a402411a83510c06079294ed241127e3f8c95b8007013a3fb40a58d6105e249fe11c823720323eec2de8045031149067d9893f013a49fc00392411fd91d9e43b8766a53721f44335243927e3f8c0a387990fb1405e2bc86508e931d2400450118e9a1d9c04a4ce5818e09ea49fd011256e1df4003809d029633947ec81b903da18243059243127d404604e8fed1f66089480b877d000e052c8088fd903724054334929b1f7603d40638ab90cae1a7294dc09d20223f6402280f9016d40468088ff71ffe08940a58657013a3fb41d680072032490c11f8def0e7a379a94bc79510ea1ec413d41ef8c1207ba920c0f901b62a5a808c77d036a3f640a58ce5044a195c04e8fed0efa072480a90170cd206d47ec800720321a7411f8dee8fab21943ea4ce5a56e001c04e8fed02964a5c6b0493f8d3a3612427d2bb050121260a592408efb00ac42447598eb21df20b5c14b0b3e05aa424c14b106e05ac2cf85a3202a10ac4248fff000e02747f687350e7a0ec467a8e5d0baa3942424d017013a3fb433480071cd234042ea8e930e723ffc003809d1fda0ec472d48398b461f4e0a5816a8c071e7c3a583678fa60d9a1f0c3c307c1161e02585088b0b16cc2fb45638b6617d2155c045030905ce3b388770f6505b60c1857103e1059e0a585848293052c0b34007800e052c2c280070b46158a003c14b0b0e001c7fb92d310923fc2003c58702964b2c2c38149000e052c80d816d1fe23ffc672929b1fc505b60e490150b1206d47ec85af0b0e062c0a48007013a052c15582a5005605b42d185a9202e40441e0929b1fc649fc30181730aca1e5c43b88388b0f)) (q (ReplayFast.packedGroup 6 0x20a4400849b256e36a41f2910b08ce02b46b3510b8c721c9c6d9501b88ce033433a493d814203349598476927717bc26382950856076c419c02d0b520f823a8c7511b5a045449d893d26be36ac88588328a0f141c09348339276045480d85ef1b5620cc6d385310e6a10bc6d883e91b5211f498b4833897220ca9b1c807105d406e08a8dab0a8a14343e3936301fa35ec953901b221711e439a9358a03736ac2a2850d0e6a36c419186b509c2177c434901b0b8a1bca80dcda7022a14c4217842b07d202746d4847d2036442c0d49238a6c71f1c6d5893b097235ec41985c50bda36c435a832309c2177c43486f2906710ac3f68832a6c30f1c21647518ea236aa9afc07700da00523a8cdad0ea24d76610813715094d6e08680149b330fa426847519b5e1d446cc93599b624c5e28693169b33045403d925f1b1636bc3a885450a1a1554414926f0e4e36646d953578c0e18ba6ccd2e31b311d4608a893b127a12243a88da926ab02d480c5353878e1aac2754fd9900e220c38e4b5b879215247ec84de822b2d6c08a8a85025e30829a8ca6109c14cf699e8882a69f118496a8716a69b21fc2ef84e08bd317c42f483dca697201c3c2408b8086022a9a4c51926254d1e31d871aa68b13e4376534388c24d062a08716a67f160c323846ea67b201c232533ba482206492453398eb2221a3fac7f509b94cde3068672a66b1c3c999c6cb0e314b7e18c92dea65f0fa423852fd87ca118a08ac11525fa4cbc6d3927d1b4a1cec2488daea663044400a532fa5fa04545ad873b258a14ac6d8847909fa4bc46d28daf090a36a4938846f014218c46108d67020e1cac6d986cb072a1c74996c88526571e1c0965301a57a0f3c9805329852a03e4039c06700e60052993c07d01f1499693284dc822b2d6c08a92fd097e131426484b31b4e36946d78da90a3a0f9421993271b62173c3958db30d9618e4230880510424b9c378811708194c9e39b92fca64b4b5423047ff8792137c22187ff10254c4e2a29312a5f34be42305315a62a137a979c54925e5150e387854310e14bce1e492f309bd4c8e2a188849013202442e411596b6045497e931b1b620c946bd5321814203ca08acb5b25fa4a546d58513263636c408a927d1b4a1cec3958daf1b66173c36587550de14c7e40884dc822b4bf45ad92951b56144c98d8db109ae045493e85591b4a13f439d872b1b5e36cc2e7854f0d961bc4433886924de1b742ef83fb07ca137c6d4853b0e2e18c4237531d8c7a119a98dc52b0ab14c5e2a29316a633163491f53179af64c4e35a9312a62b177c4158554a627155493284e0a5f320044148554a5730a5407c52a98142118a945c0090ac90f9e1f38564a4db1e043c185df0fe2137c1f192f8a49716741ee4cdd82f64ae243cc8790dd121f6017926c90f313d420448778b9e1bca43ac43308c121b6400846090d700b41ee48658c760e4438e485b8c721182428c59d07b121361f48426908f044441dc0410a11114e2a58452906700b442647558a3a1d523f6c00b0fd9209e3678cdc856b054415a48258612492a011c597004507be0a681ee82db053c0b643ad828a0eb2411c19f25151f9e0a792a882e305140b84175828a05d20bcc14502f1079e0a381e683c7051c0f143cb87820f2a1e6c3c10799138e26b84e282b7050c0ad44638a9a118a26ec4d709b915562a585548e33153c38c412d8aa204b238dc54f0e351c5e2a787168e3f153c38f44678a9a119a230c54d08c111962a6846482bf050c0af4159828605623e8c7e70fa11f063f387c08a8720cc2a1477590661dd23fdc8330ff51d7e432875e8fd721dc3f5478d90ee1e323ffc85b0ffd1ea642d87a88fe321b43f8482190da21aa40dc87910351ff643c87fc8f7b21e43de47a790f21e9a40ec87d103903ee43e80fa8f9b21f43e647db8fb6214240fc7db108d1fbe3ed87ee87cf209c1f34773904e1dca3b0c8270ec11d2643a87488edb21d43b64565907615922a1c8250a85207641085429037208c2a144fb903a13ea3f8c81b09f51dd640f84fa87cf1fc41f340fb8eea03ea988c5af02ef05140bb52cf8a964b3a95ec52325791c762a7871ca4931b34924474d828e1d32155c14d055549de0a79276a61f16f42184657829e195a1ecc3c307b10f7e1e183de82d3052c0b44187829a061a0c4c14d031107ae0a781ea830b05340c24183829a060a0c0c14d03010f6e1e183da87bb0f0c1ee43f5878a0fd20f8c14f03e107b60a781ec9f97001c7e5525f821e497a978c52925e11d2e0a6874aa533088494c530d87a61142985c02908a14c261f58508a60f0fa4257842ea60b0094081530390321bb2980c71108b1334e3628cd2a5ff1ad46bd52fd9b5a2d6c0998c20a5f70fa428452f9878e10a297bc4ab0ab14bd613b86749fe319d43fbcff10fed4bce3fa8408a5e312dc2ac52ef8a0a10ba976c4a7089d1fe63fc83b4a5d7126c33a52e982ba0ed2973c86d0fed4b96378886710f721f42a7887b0e314b8e387854f070e1b3c38c52e1862e4b7e36686f089bf135c26f52dd89d64af41ea862ea5af17442ea8dbaa5630f942064ff190da215a7eec3c908111d4624a849b0912369c6d292631b51002600488270ea1138626b84e099b31bc431c886f99b221ba40ac83310293f3e80f8fcf03263f72400c87d1001) (q (ReplayFast.packedGroup 6 0x4dc51745798af21b1a9d5c07d27554fee36593a8a7f3042c9fbd2e30f964e02995c4c701f145ee0fa917a8f930e14085924f26561f229facb9f054a2ec29f9c5d900ba4fb63b08844a7d711ac26853e98866119242dc49108660f9442d4cdf854a0e1466f924ea7cf144428d8bcca6d34da437853e384624f3693b8228a49f042c92753cb8af218ba927c385249d4ec635a83f8a70713849c182caa75f4a843b453ab8bde131c21553a5a74a4ebc9d59143042a41129d7c1f50416082482553ab83fa07fc82c53a5a74a4334815820321714e969d29029041e42fa9d3c1fd0402466a9d2c1f903ee40c29cac00b02054dfe015933b8b4e35fa166c73f05994ce699c83950716318299ccc35071a37d27f1cb9d070e0e4c61b4ba38b9e336a5cec38f07060e4464142cd877a0b325c6cbf5198204bc58c42cd86760cf419783070e5a0b345c693c317462e745da813319012e769e583871fc52e367478ed11e123e8415293a726fd0b3619d873d0e5a0cf41978307059a0cbc19e833b060e145c5c68b9d26724cec9d593950a2e1b2c09993eca6773a8436593eaa673145c36693a926764ce25c6d3df27624ebc5c68b83026631325c6c6cb0a8a145c38792e3070e21ec43f8881171a11e42ef882109be1bc41e385c508024e9493c939914914e9609993b3170e4e6603e842a973b145c18386b5272e4ce499d8b9d27d94cee99d93e7175d4cee971838711024fa49608b3502164e0299cd39919750b3616693391f2e1ad47485339a7e64cec9c693e30e1e4f34440888525821e1c1c393a518b24ce4085804f025a4ed405080f0a74b1ad49d253f39d921ad471d42cda6764e349f186ed10ce49bc166870f27990b367698e91059a4fc61c28cc0a79b1c64971838d27d94cee9c693e31d3e2ec47808e4d18fa3c2c35a93cd26751bbe28b93e287f3135c1fc880f102e177c36e875910d204641ff86eea7df188c11853ed989631ac9e08c68a7d738bc74f93c11d391dde01683e089db1c741fdc8190de10fe626b84ed09c60fec08c87770eb21b7443983f887f70fec20286dd10ce1bba5cec13317394fa60848133249e32ec960888125c54f9e0998c7aa4ff1c7493f85549fc74e9c15293cb0d9e1c3c7f182daa74f042c0848b3a9fc74b044408718859b4f8c6608f971e16042c152924f0f8a1ef42ef8fe3059a4f846ed8153274e4f963168230a7c7144428f8be8a7c3152427045b58b6e16d428453df972a04cc62f53399d1e31647488e851c762e3c9c6810b0a221c6499c8118a7bb15142704fe386c63f8a9edc49116b54f66307928ca7af2fb428c8f94a7ab169c36353b797e24edc65e53d38a924f4640884e0a74f4e9c7bf8ef9194a2f649e7c70f26754f3629d9350a74f3b449d38e9ea797331c0998bfaa7932fe40998cc4974731bc0998ba2a78f30bc9e2c13316d14f0e5c9813318b94ece09b813314551e3e9d98ab686d707f40adc15b0f1e0daa9e0c6b527512e3609e8b8d17221514250887aa77f15149dec49510f721ec2aa53bb973e31ac0978ac6a77331f45d8812f15ad4ede0978b14a76b2adc62c93b3825e2e3a9d8cb8d0266315a9d7cb810266312a9d6c6cb0d9a2b329d5d38f0dda219c93793a917de4b8c5ce53a98a8a4d429d3d38d0dda219c3e1926f274a4d4429d85490e323dfa9d2cbe91d924e2e084924ea7134e2c9c453a38a224e8635a854926a14e7e288939d8a921ad43669350a7370f2426f539982662fba9cbc6cb0d9a3b329cac13318e14e4e376939190c615529c7c6cb0d9a2e929c6c6cb0d9a3b4a9c5d38b167604dc5f9538b827a04bc65f5389947e29740998b16a70f1a9c0f447cb8f96221a9c2c7c110e54e0e40a87bea7030e1c927537fa5c61b3c1c392c3a58622029bec3e9095a10ba9bdc07f066a043c933487b90f620a29bcc621089d17b629785ed084d19c637386708fff143c3ff5377861e4d429bac63b0e394dce135863b0ce94dc62e2825d0ced4d1e30581ec9b671c3c1c5871887f30fe43774db1878e1142324c64908dd36be27e846e9b570e2c9a34da98ba21f1a2f5c5e50bd6160a6d3c58f0795369619685d10de5362e326864b0b05187e2d083dc822b045407f861e9af7173c28d86cb0a9e10cc1f2863908c220144039359110614fc38b43f587ea142230fcdab0c3e36a439d8daf0c3e1cdc6d881150a5a1cac6d986cb0a22369c2a48d7b0d6a13842ef88690dd21bb461085cf060e0c3c3e38da51b1601fc6d6536f8c7a19ca97ec0a525f94db626e936b90221ba26d4cdab09ae045430f852d25e215646d28479097a129c2878daf1b5215341f287370e5636c46d985cf0d9618e49ac9343900a22049a1535990424b9c3f886f1081a04141839358a6d31dd44385367878e115a9b2c78910e5187e08a80ff0c3d4d7e18786eca6bb140c2175359809e049a97fc3e908dd36b608781269843174419186f2889315042244a858b4a0f7a3a8c3e510e9187e61087511b4a36b46d585450a1a045439a8db1262e369c97f84e10bbe20ac2aa8479093a120c542861f1b514bfe97f8daaa62f1514286848f07924c52959c0b50029187e07e92b708aa187c1ef510ba56e359e1ef85a108a930863a88da51b5a36ac6d7849b26b236b43a88da51b5e4d746108dab0a1a1514967882b0bbe137c1e48da7078e) (ReplayFast.packedGroup 6 0x2d92a50c5b9030524ae496892b2595527e2cf81cb293b009c0b4549b80ba52663b08790a92f15c431754958d161ee2430c8610e99524e09988d0a8bf517c389549194be0dcc56e546ba8d6324aa47c38d1d3152362de8182a91701140c05489872a3b9aa43c381072637da92cc45f24b152160128084a90700fc0c25481807e0602a3fc03f28fb16e40c2547b818600cc02c5479907a33c2a3bc3f7099551d61b38cf0a8e7145478a547187020dec1ba8c60a75f4ebc04a546f87260e1c639546d806a518aa35c3851dcd51a62de818482ef00d40bb54678cc616b42ec4cf1806e0954a314ce199c233c41c68bfea8cb045c02c54638b6205d2a30c39f05fd517e3118746a8bb1a1432a545b903e1e72918ca2518222c8409e8a42944b48c40998137144948c65a5812f14e947e61a993b8a37316f4155514b803e0562126c045017d08d611a91a9229609348dc5177a1d647e40d19190a2db45b40d381a5201545b687e81b11f8d0b6687e82c7245508d611a9231047245b211ac235048245da16bc2d909f20b5aa2cc52f0a66021a2c7c0210796163c04b52a3803648fa309c609044607b22c8c59128ae4a8c3095457803e48faa2ac41f10bd514e01b945282e709fc0b98098a8a716bca28c23d04fe4aec0ba47ef80ba1fbc3b1544f8a5a4b12a26c6410e35512e0998139177d51264f389e50029511e36587169ee3145c28a8f6a9eb33d647a784831ee1510e24a9442a88b11fc2428f4ca887122424d8f489eb311f42478f58823700f408d9046a883149436184eaa87f145424185549b571c3c6d552f9891218e4a1e871709e213d497c543d91062214403883108c213bc2aa543b8c72216c3678fd8a873145424d887aa19b41648668219233550de014859d08460f72a1ac6090b46089431754338ba2173c69c53c9a7923e7aa18d43117e60c347685431861e0c945cf542f8d96504aa16d42d21ca42d40cd8fcca85b50b40c781a51fb550b67fc8191225150ae42c882ea5af34042e78cf6a28f451c8b090f303ea46628a3d14703ee08248625147a1a207f48a35289870605bc89c50bb8f8e4b5c9448ddca08f0094043502da05a42ec8a68215208d42ee0fe81ff20c140b685d90d7040640b2a14d42921e207fc8365429840607f481b50c3a2be413c10a90c2a7ff50a49ff904b040240c29ffc20727fd50a683890f503fe458aa13d427040608548635427a0a607f481d5425a1b20d4485d5423840e484a88bd131216a07f488b53938a2e12549c9541d8cf21ee2a0dca150b9e2772867d145219e07f48c950ffa836507487f821121d95076104820d2405506e86791a5042e464aa05d3fd2816277c24a89d4a817126c24789eca7fb28444ee848513ed0d3e9fe8355069e45829fed20106a645a29dcd3b927fa04f40998a4ca7ff086485f5391867a0d2227dc38509f54ca640b87c1059d4b7e9c886f0a4f337b40ef8e4ca4b7447416a91a29193070c95344e5a49e0e142724789826e3202399c5a3029113963e287cf06ad110e221849709422f6a221ca3d092a28d21ffc02d00290cf619d833d11922c9a19ec8c9065e312c39983c30e7e1e2428c88c9059a0cf40848c5d11ea04f452484e5105a208496f83ff079e49e4260932887ff232419e8c5d0e7e1e2428c873302120b3409e8a4909ca20b441092df0b8a20ac3fe882910020a441e38c530a8e0ffc628941d00fa4c1c62a93ff0866110c07c80f1098e0284a058c5a87ff1cfc3c488c918a60cf462e85190e660424183832f027a2924272882d10424b7c3bc882910020a44a0d854b07ee123c93c8119009e0ffc36e853d01f203c425a80a108c6315227dc38318651396148832f067a2324a0d88f507861cfc3c482cd0202139492d83cf18a2005403384faa4b7314c2a38555091e12549ff8c5124b6316a9bec5ef26f94eae2ce83dd083a03e2399c73f0f1204f44648733149149262a385548e670cbc16688c918960424148873309d61aac080873f0f12146419e830718ba1b34924887110621dec08c804f11ee23d400a84fb18a250349d58c5318b650862a384950aa91cce464833d18ba0cbc4648c4b14921b3408482cd0a461cfc3c4851911920cf4148941d11ee23d4080801500ce313427d8829105a49bc41092e325be317c3999278a83f151c247855489f7152c07880f9014202d423c8c550aaa0f9429b853909f550762918c50a83731743668c4aa83315d42bd8652a82f15a4329525b8bde01f49be48c9a8320ef439f8789282e145c166833b065e04cc9d988c711922e040858101002a019c3968b95072603c4050941b0a76496c096541b814202d45c584890aaa20a43bf812ca8331cfc3c4833b02661cf45c854178e7e1e2419e833b02662e4aa0ac54108c1504e37688190e2d50462b885f28f130b34080833b171e50443c48ab6a64b19041f28433264a1c7aa08c12f18b11e26148833b171e0cbc71d8109067a3a3c28f897912ee00540338c5901e203e472680a1016a11e41c2812d1cfa37b43c187850f122084403888725be4b8c74887331d1a18f42e784651cce10cca068e7289f7118c40384faa81f01cc078540d897603e2a05c65b08c91e4e2ec881f0f255026387887aa80f04bc55b54058a021414216540380fa12ec215540187e202d423853ff98a611f462a53fd9656)))) (q (q (ReplayFast.packedGroup 6 0x15fc947800f0af615d42b688991afe24d4499872d0e7a1ce44a58651128e18ec2bf85750dc6436a44cc57b03e203fc007856d203e0a2c11487d3067601e41df80f908f21a3c396873f0e720db444c81871222265448e501f8af63f3e14581f104593dc629284ea941b0f0c9764a078a4213aa496c57b078a15d4259892c93eb0f0c1e285750ada14a426289f3884e10a403e85f4933b407c7e7819f035242da46bc4bb29cd061e1e187390e7e1cb439e81872282267430689f311c6239c46f88cd12c61b2c1c6870f256e114438c88d708f212ec4418639221e216433749f38e7e061c8a0873d133a183439687390af615b40838133142a28644d0851f0d960e3438787191102220c442877910b21e1c09680a113e618bc14580f1009e0464192897893e728441e192b708a227dc23c84bb0c72506c337499d8e7e061c8a0894f0e7a1cb439c8963026628545088a191342147c365838d0e1e1c6443f88810bbe20844a789eb0e261aac9f086e913fe139ca69496391ce233438794f4929f0f0c22b41878e72061c4a7496180fe53aa4a7c0ff0afe15b436387128cbf48d48d5865f246d1fde28b87f7130a25d44b986cb071a4efa3fbc517001e004c3fb89f328921b2c1c68545262650e423c94e713a91fde28b8547092a15549898829141a49bc365838d0e31061e07f873d0e5a1cfc39c857f0aea1fdc0c3928f0dc60efc1b68899129e258c50e89a91442281c2a294cd105249bc6d5896092c70db41e1800f0af615d42b680130a2e26545018975141a2674365870f10f6151ca2492b70c5a193c4fa8d7f12c6436a4cac5170a8a4c4c4c2896712cb1b2ca04494f878615ec1e2857508f2539c22889d7125b194423748998786285450c89ff12f2268436585110d6a1c3c38c887f1102177c41093e10dd227aca0d8897897611420c3c7f701fe1cf4396873f0e7253a40c383bf06da225c50a8a1913fe25e44d086cb0a221ad438787191102208496086e91842493ca0d892d26f6263a44bc3c3026e22ac45c88970a224c4c23c849508a222920c3c73f0e7a53a43fb871101fe1cb439c85750ada0cec19883b90bea061c09b88ab117222f444b889311321ad42e883932455061e0098575030e15fc0f488b3142a27fc4bc892d131e1ad42e8827724b646023fbc71101fe1cf4396873f0e720ef41dd87f7124e15fc947894f142a28644ff897913421ad41c69207239e0adc8f4494f826e22ac45c88bd112e227428886b50d960e3490391cf056e4ea2493c56d001e536c1e180ff0af615fc2ba801305220a2c2fa862f0ca2061494794eb256e114417d8479223e249c5018a1d1ee24c4c4be49278aea004c0c282fb124e24c44f08995135225842e99288924f15d4009818505f6145c493931321b627d431e895a924f15d4009818512ce253c49389650ba24a223fbc73d078615ec2b687f7051603bca2847f7809e0eec1de825d0c1a03fc39e872d0e7e1ce42bd83c50aea004ca7487f7026e22ac45c8511213253e405b94d58ca211da84cc54511720f0c1e285750ada14c403f85f51126109c2e884790cee50aca6647f784ba0f0c1e285750ada285450c89ff0d96144484c87f700fe17d449684270ba211e433b885710421bc419189788fef013c12e857b078a15d400989dd28361fdc05b865129a94266007857b0aea004c27f85010a6202140de8303016e194484c54f99172228c45385cf0fed53de0e181688dc7049437154f591c6236c46f88cd11aa239c28b8547092a1b2c1c6887aa9e71dfc3bd812d0232028402780f0a2834504459812f11b553c631c80a52151450609981371115443e47185cf11a5258e31e863912c5407e80f91410322443aa6bca15131e25e450c93f713414e4e2a39392a13328444ae8a15131e25e450c94d7061e18ec84c54ef84c2336aa0dd41b142153b626394e6a9d70f0c1e28531085950a6a029266a18750a4861511f8afe4a3c2ba8979223e263aa74c8b5026e28424d2c73d13494de62609378a9c3054c9ff8217284d1b8e1e28331023a1b8c28451c1934225e4496800f00262514a54836302aa470485f517ba2f6435a4f1c6df29c1275e4f1847d091e275a4f1c9e3090627529bcc3c326f1539e1e183c500f614c42144649896a1922a72c3c30c42115a324c3c50c9117b61e183c50bd9538e29983c50dae53860878508a9bf04cc47154dd826e22828edc13312054726111862ea1d304c448a50dba1b6472487482bd23b5472615c82b721ed447e4d0800f00260a9488f94a9128a0d8c8a691c183be257288fc2d100260a14496818712ba0c2c0b7911ea1b7436c8e082c32391536e6bf82850fa553661309148a9af0f1405080ad29ab11dc4fb54d38dca0f0c1e285c50ba2506c216807d1259534648a812f1165533e4db83c9137d1fde24292b10fee19daa66c50d0aa9532e256884ca99343448c582c32331531e27483dea98b2af472f813518bd530e5b2812f151d53061c9838d1b1152fe5738f23297b124c78b54bb826e28c2a49d493120552e60998bbca96f04dc0998a40a96b2b741c28acca96704f459e4a83826e2a0aa58c00b017d52be7a386411e6152b66038d2b02662d1aa28c4510c5d208e01b9450828b051441154ab807e0202a54c14f03da15ec00a54a787020dcc5db54a5827e2c8aa51c1310272) (ReplayFast.packedGroup 6 0x4fe458e554b861e4e8a57bc48f15ed552635a84e091bb552446e8b39122e246465e851f0a8e04f452d872d198a1b2c62d8325274e32dc0808523002a0fb40348c4518fe1c3c6d9838b110221ec41084790de2171421753278e5a331246ec5512a921cb446e851f020e061caa581332792283c78386cb071a1c3c38c887f110222144108787025a0284993886d1f26040429180151d1a01a419286f11c4a171405693071f154c9e219932f1f152376396954917e22fe45d985470a2e552c365838d0e1e1c6443d888108f211f44108be307d22e4446e8323169a0a44993555186c6077c1ad48dd91be237437892d90b8a2fac0808523002a553e034842ea5bb1c4c29192dcaa93552459c851f197a151c64e848f0aaa20a4937872d198a1b2c63f8db318895526aa4954f0266041c7468f071d9e4fdc3968f9eaa9f2fc45e88b9117662e842a38517091e493c6688554aa931cb4aa881872792552c365954f0a3e04cc7b28a0f1d1a3c1c4b3838d0e1e3e4c38c81011102005441086f10b8a1754aa48d54aaa34f24aa78133064a3a32aa7c6cb17e22f445d985470a2e123caa6c38d2811552e9db8133026e28f2aa4c32f0522019c0bd81d899ab1ad466a554784d20dc431e83b50cea551642c87e2aa870c7c1958b8696932ea45a48361050e2d72aa0c5cf26b154fe35a946ea8e3173c2e88a6c9d430de41b98ea0a51351c49448c82aa7b18f49f4553b801602daa9cc27504e21f1a224c85310aa49bc3fe87190a761122a9bc101002954d64b3936d061e173c756536d8a3615241e486b526d94f9e21983e527cd54ce56f8bb9025e32129b8c1d326e2075a669d0d319a64522a98c6cd0d963ac2a97cae3177a04bc644552d878a1422a95cbc3191e04bc57455298c1e19caa93cba718e604bc567552599262f1c0978aeca63f144498f55238f721664a4b5521996e04e47c9551f9f2e04e465d551d87e2132aa8dcf9712ea3c02a8cc47b091e3e1aa8bc9ff02722442994d32927c15456086804caa2715bc2bb87770bea5012a88cd3919fe35643658966aa1f05440a68300aa1b54341d783a90766464aa86d50d230a0ec48e8550d87560e9c8c1550b87da0132a84c38106ea31322fcc07b0bf253aa944c3732511541e21784292a0b16741f0550381fe27f44ff9018aa0325e44bb9018a9ff53fc09a8141196953fe52b813916194b6628892d8a9fb53e409a94fb82823162a7ccab702722922584c499092a11fc58454f592ea1c3c1af82a529d321fc3e7835890db135c2a4881a89df18e43fa867509de21b44294cd9a7d2202433a47f58d963362031c7f508110186030800100c51bae37584f10de5534e24885cf16b5533636594c78c721c7496a93e8a8df1524288946ea90f1ad428882750ba221be4378c20a8df173c1e4931fa63e1bca665c6cd1996493a75dcf6d1dae3e6c366896690ef1ad42a4851109c24e842ef86cd10d221dc75d5453821e01e4a28c335024d512647c88fb0029511665d9439826a2c4a4b3c51b0a920f2435a8966a83b2c3c09a8cb68af315a42bc53fb8d6a2e3a997c4af265d4f9e365870f0c724d3a9edc5490792147c964886927af177c26f53bf86c209c41da52f78a524bda9d3c51f27414bce9798add06f62afa99cca27026a2c8a989c36107694be62a4939aa5e70dbc1ba8acca5db17442e78b48a5130dbc1ba8c70a4b7496c09a81391475496e59b8141144548d63118712a3a701f49954591843216428e4c19928a5470628b93fa89cb0a94272511f8a1e4f6a6d2c51f1b49444628b931296b7143c5ad510f8a1e4bca85bc51510ed426630491c8a03f0deca374fe3872a521a7acd4431eb1166e2449444854f166c15348658d9e2192669c1f5274d298637793d693e74ce438a8fe281f7136407d49a58a8a53324cac5a5298d26162d9941c9193009c46441438a3e4f9a011c143004507be11181ee9303148c66949758e1e0dd499949738c72505438d496fa59e126c41788590ced259e53084dc92bf120c1f2846092971b4c28449478e1e4be249ac28b0459249e8ec90630882474a462c73f0e5a0f0c007857f251e1cf42b688c5129e4adc3168d7f030e15d42bd864f11ee2464490890d0c72436a462c3c3001e1b8c08194410e7a15ec2b688c50c5e0a2c1df836d030e249a462c3c3001e1b8c08194410e7a15ec38984e71f9e003c2bd856d03da35fc49a8291274a23144a58944926b15b40078d7f0af607b42ba85f5238224d44a393a5118a252e09988ee928f0f0c2bd83c50aea03bc0768651085a11dc2654935801e15ec1e28575002624d404380f30ca211bc05f493587860f142ba856d0a4627ca493c90b12322474490891511fe23042a384950a3e2592371c0ff0afe15b437187390d8d1fde3fb8927058a0b248734933851608c2493d1d9243a0b1c87a489992ea25cc4bc931712dd1fde8fd9111058648722fcc5750ada17e4a7685f48dc715ec44c81f303da15fc2ba872d0e7224cc4b386e30aea15fc2bd87390ada260439e897d0e7e25e400781f31afe0f0c07f87f7129e11449d280ef0776249a3fbc9850e1e1fdc47b49338ada003c44c81f31afe15fc94781870e5a03fc2ba873d0e721b8c2bd85750ca2436c49a8933124124d62bd81f303da26945018a1d12be077c1b186b522cd24ce31d88f29133)) (q (ReplayFast.packedGroup 6 0x56dc55b5159ab6650c45c795b7176143fe28f810702310bce1798713077e0e94abe826f05e643fc1b68101086e027427387990462052cabb9159045a07c432b857b002a4cc40bd83010d9246045fa959116f218ec8c751818a3e04bc9dc8b8d15421c3cade5159a80e236c51d8bf52b222de400a849919b617142e7959b2b4143fea61860f21fe47ec91591b6a1ff4dfc17ac1eb27490bce1d2957d04de43fc31481010e22464411283bf05e60bd4a038b8f2b22460415b919c85eb4774acf915885e7196421b86e5251e0bd417985730afe4a1c917959d2b4217cc26a85cf092248e2917c3ed03c948aea039590a32309bc9e690ff8202560c7e7c1eb274a530a6d4c56b279509be7e783bd1f9e0c1c1d2957d0dca09bcad9827d271a0d249c88da921fe24cc0e380f1014256545d887c9173d43fe1dc95b3279e4dfc0e4922f235219a49154da98dca4e441a4938d2b660c1c1dc87111b52473c0e393f52b6203c26d4c3b90e22473c90382bd220509be7e78101074a55f421b832f1b52570c953826f2b1a56b41dc90fe9b530cbc0808839279a0cbc32c86e52a46040441c83b90e2236a48bb8ddb071a367a8bbc10110723f449d24da9a20646a4903922b041236a27e7c101074a55f421b91771f9e50c4ad9827d2b820a4414583bb254e479487091d1237a183c8c855c19f9e439e1d183be9f9f55d421b83a52afa45dc0808fcf2ae6570c87383bb23ca183cae08d9eab8724ccabb8712a1cf55cc953826f2b82183c8ec918d0412439aae0cddb16ca35c4365870f0a3e56f631d94129f9f55d421b83a52afa45dc4628101052256f449a8fcf029e0acc00a933100ce05ec18080f901e207643648479014202d42e295bf0a3e041c9b286e8ab7f2fd4a668be0ab7b1c4c080937f2b7600540a793a5128556ee033817b03a545de08086590e2245dca1895b3074647a29d5c14b029e08a28c8c2bd1b0545deaba86e50e22492cab9883923ba47a487583bb232208249e6952322ee1f1a925c8c505220ac430e81f10452052c00a806702f603e407881d9016a492c265844b8a4613aa158c2b12ace13ac2d083dd1afe01f49d581da85630acc158928e888f111c29c844a944b2894adcd3b9071a2e32adbd38d2ade1c3c999888110424b04376924f0a3e2e7aadad26f266509be7268d9f1a36183c0aa826f21a556361c68ddb1d22356430783632b194f3ead990ff1b3e2d946ed93cf1b2556cead9838d070a3b4aad9cf0b07263a7a512d3b9171a289438785d12666206437553bba7764ee49fc8b8ca3f347448de91f922a556c60509594ab5f13fc2808300ab5b2d946c187c71bb61c3c28f8c212b57206499955a984d6336aad3c5d11a6d569640c92c8ab4719642e892d6a4971074925559d8cb210dc26a959c9b3306f40df8d98ab432f3c1928e66ab3f4ee41a991c2ab3b563c8fa55678a0213fc180950f2acd566e1f6806f085952d60528462957f52d41c68393157d566601d80809a231b343658d10ab2f07640bd83a2ab172adc13b8cfeaae755cc5c78323169550c637294312b162e3aac7c4912b1d565628f81070dda4d969b2812cab270bd41798508ab2328ec1358b78ab1f126457a51f1886e13548f89407864a501a8f8d1f1025e124457a558d84de466aac5c3191c755626288851b1ebd561e219847d0c8250f438e558588fa4922ac1c5a31afd560605a80f6aaff1cb45fa557d8e7a2372abdc881009e1de408c55798ace1f4aabbc5a70fa555d6aba838d072a37f2abacf0b071238a2ab9c325065a33faab8c3f108ed55be3968b8caadb0fa40f2556b864a4e9aab4c5d50a920f2498f556782f60052ab2c5170a8e1ad470a55638d964e9aab0c13d1491557e36d85811401556e1c5887aaab30e3499a555381424cba9afc47d1e5d237646e935f2ab2237479e935f2ab6554c28b85471e323854aac555ba6be03fcaad555d826e2ba2aadc8dd1e7a323c9af8f370a6210dc09b8ae91cb601ec07e911108f211f4a8383e91e5d36662168d990855556607f8f36aaaf3c6436695351cb5554e35a8e5aa73b0c3c72d535f91ba3cf46478133178549962d087769daf1b349af4eb9837a3a1e01f80849c2b123c1e492650aa9280699892fa91bb23745008331021e03fc70a8cbd196e316c888848f092e32744918a5a9c2b03fc3968e151f3e3e4c36585111d1a3c1c35a838d0e1e1c6443f85df27c1385619880ff0e5a043c2a38517026e3b5c4918e871c2a3e6c7818eb91ec1385628b85470d6a4c5c2708eef1eda3854407934d8d9649bc6d94e879d0e4c5c7344ed795722b6458e8b0f071a1b2c38786b5269a1c6275cc38d0d961c3c247887a940310dc5008cbd18da145c63f8eb9249211e4247849708fa327452d8caf0a6201ec1f480ff01fa541a75cc82924de4b8c9934a0194023b3c74686cd061e3c1c92787c310ce4b6407f8f929403061c09b872d1401332e1878cca9403145caa98a01060e03fc07e812502423ae4aab8ed71f364e7474a55578a2e151c21b86cb2aae4e8476593f91e05555e4bd8e4f1c7a00541c2870f07da21ec23c95069d773aec74a4a01886e03fc07e8eb90a62248c03d8505021a541c00a8479140244444bd4eb99d723db498b8f9a9d733ae498b95559d963c0c9fc8e869d733ae477793f91cd1554e55c8ac915b2) (q (ReplayFast.packedGroup 6 0x1e1c204840f07c613dc49e812c8f1f2bcc56a87838b9e19c23c0d26f0e391de62e887f48eb3174433846e7805a0f6a358c11729a51ab6192953e87b30f6c1ec885f005216740ed426f9e063d842ea867083df1c3c1c6933327ae21fa01cc1ef074a55f43778039060e0b341378b4b0ba22ec4abf86718d961c3c1c692e484df00e41de826f03de00e437783a52afa1ab433893b88d5b55bc137c1ef00720c1c37783a52afa09bc36586711e024e9c72646718d960b34183870f071a4ccc44088210de217446a693a719fd10d635a82b1a7a63082137c26f0e5a3c2a137c26f03de00e416683a52afa0ee432c86e50e5a356471485d104ca468c158843503e2172e2b485710be910d649a82290c52059a158ce290cb210dc6ed952303d60ac2137c72d2ae900e601c8bb104de00e43968bf503de2fa41d2957d0dde1544387838d266621fc44185df10da2164338426f80721cb45fa81ef17d20e94abe86ef0d962de431d83950e3a220441093fb0dd900e601c86b1086a09bc0f783a52afa0cb438a86ef2aea1ab42e582851a3500e6358843503de0e94abe87150dde55d401c46b1aade10d613782910d6255cc137829105161c5413781ef074a55f4377957507761b9421a86e71bfa367c68d863b0c1e17448f391e5130a478a373c6cb0e1e4ccc44088210de217443e381df19d51ac613782910d620cb43968d588d6309bc396828b1bb638a4785957503be0eec21ac1eb22a509be13781ef074a55f43968bf50d960efc1b68be90aa22ec4387933310fe220444185df10da208442c84350e5a2fd45f486ef0ce319c45bc4435a5b22e3a1a4c4250bf509be0f783a52afa09bc3968349077e0db4377843527721ab62a8870f266604bc43f8883161a2a842ef886d10b219c62a4863b27c2137c373843b087219ba2e5c6ef29864ee4307870f266604bc43f8883161a2a842ef88590c76098433893e0886b09bcab74349877e0db43778b8d00734ee436581070aa21c3c999812f10fe22044428b0d115a22c42ef886d10421e1c26b8433086a4f8409687f10d621ab401c83488b8f01f40ec4349a7b61bc42e383e684df07bc137810300564f34499426f83de0e94abe872d069209ba1b5d3f71d910d261a486b51d2237b46c18e4d0c76077c130836b0c1e46d49a3914886d7112417a43499d0a373c7808e23064a0d8c130918284df0dac38981ef074a55f439683bf06da1bbc13793e1101e177c93788691b4a11241a48e91266a3932224c02b2b050dae0f783a52afa1cb4377826f26fe4f8440785df24de21a46d283491d2237b4726870f253d0d269f085df10d2205c3ac8325274e43fc37986cb009e17140ed8d588563077c30794d884df3e5c7428f011c461b2c387863b064a504a0f7c73f04de1aac38982b104de1cb41d2957d086e0d243c783bd056210dc137872d074a55f41a48449233a040432c86e503de0a14aba8187002a111c998922f077650cc2fd91e283df0ac41dd826f074a55f432c84371b524a3c158872d0692112417d81ef2aea47e21a4c1010e5a19641458da92b0655d494781eb077a0a44ab986e50cb20a2ca9183a50776478c8de915323a243842e885cb057e0daa158c34905621cb43728b0927764e42223c6e10db6494a1a4c26f0d561c4c37282b116120d240c5872d23224e34ad9810101820c1c1d2957d0cb210dc3068187002a00c40338fcf0392560c11281f301e203e41dc80a1016a011c23c95bf0996195428f810707ee148c216812d078e1e043c187fd10421de422386f121fe006402e875d0ece025404791450cc645aa7e7c72d279a0bd48c04b09856209bc35583a52afa10dc584871287f71b2c1fd933296130cbc0808839279a1cb4197957507721b9432c952322ee1f1c6b885d104ca468a2f5c56f0afa18ba158c26f0d561c4c39683bf074647c421b826f0d560e94abe82b1020220e47e7861d0c521cb48ce86590dca46dca9b817b0bd60764584806f0dce501cad084d52b2212448d545eba66247cc2f586db245d47ce42f85f309d615cc94795669613196421b81d900de00ec02084d508e22c2432a918923de198c8f951f184de1aac8f887128f1f4eec3c751f182024f347e751b7a9a2236a8cec8d9025e22ba7e7c3a52afa0ac4a61860f086e19647e78d7f2b0626042cf91f109aa4a345e74fcf9f9e0ac621b826f0d5604041df872d074a55f432c82b10e2618a430e81f104521f4c92583a28563040446283bf0e5a0ac40a592a71afe0054033859f2b2d0ac61df872d05620e8a8c0cd8316ca367c6c991811bb5464646c8a1712ee267c4c69181820e4fda158c43704de1aac46283a52afa0ac48c0871287f717441fd51818cb21b94a9191771b061f1c6b885d104ca5322158c1010cb210dc15895bb002a25dc4a1860f0fed456607880a10f9109be39f826e9b330fc42844a258b9e56a2139c181030601243ea40938c1e09cc049905e85e702d4265426f8e5a0e94abe826f22b20bcc197830714490bce1379159074a55f417984491b320eecadc91e89b3310dc04e84e70f323662224c25d2ae60a14a619575280e183c51d8bf516f2126404986cb0c761124a944d998cb210dc38883bb05f64604ab98285037e3664a6184d527b256828c0d1810c1e530c1428a24a30355d48f25159a86256cc8ac812f2772) (ReplayFast.packedGroup 6 0x2a72004d27d0e76002426c85371ca23c54ab18f1c8a6f147c2e786711cbe1ab479d44d9a4fa1cec0048107252a12cc26c8f1d1e260e349958e0089b34a5425984790a4249f439d80090a3e173c3388f3307ca111440288551c1d111641092e70de64d4c2044009820e147c2a88e5b138a272478c8f4503de1b2c387838d0ce23cdc99985cd0b92148494a887f1102220c442847909661ff441092e7100e1e1c79786ed025a10cc1f286ab0d5e02a405584610eea13ac31f853709b20f1c2b284450816006400451f98cc611820f7c3c90a92147c0f751f1896650028e6d3310dbe48ba8cec4b3252945de72183891bcd45ae36683150dd9362e2cc85f2930310cc4364857828a00d43ec47a786e647e2325c64b04d209c46b8464b9c4a097c6eb44e589ca389413a8cea89cb098c1348d54846f0a3c11641198072473408c94310072192c5e08b8f233a2e7c1af924f0f9213943e187dd076a08dc5bc464b823250c43728039068e192c0988e588c9700e40988eab070a0a941cc827d2379046601c91cd007204648b5421d8e1e4c8c4ba411982320d7c01c9147026248e45bc8135147608745f88269076a1f743ef87e11002177c410885517c2192c3778be90a921ad4a9f84dd18421bac5e783c71696171425793988c9700e48a3811902622de491c821d17e20d7c13483b50fba200442a8be124de36ac5fa87e310b204d451d88d911b61e9c080864a90ab11fc056953c8f4f18c432b87a72a5219d43398b650c1a08b42e8828716951e9e46c88db09222f3c08089810a46557c6c5421d8072451c0988b79043a1ca45fa464da3e24b6210ec35f0e1e25d443f88870f9e1f941ad83b503ba077c12e94a30c4608b208cc0391782451c91c8e0924964a1c8bb8039020e382492588dd26563cb44e189c1043a040408c864b802a02d4ab84435802a4cc40bd8067016a0fc402641198072382492588dd020e4cac796821d0dbe19343258118843b041c28f80391e6a1ad4a9f843527c23c5c695880f00fa12bc3bf9321025904663188039020e382492588dd26563cb428f89c3138204049468657043a34ac2e882650cea21743bd811900ae00548b68f16843b00e4083932b1e5a147c942821d022a0a1c116860d0cde214ca79885c843b183c1b181df04c219dc429885510ae1f343d3882106ae087416086eaa65711fc056812d269654f2961c28704514a162e285cf250a3c5a946c9c31382124478b81011302148caaf8582a50f1b943a35285895e148c1f4807d085d492e01c92850a3e1b2c3878db310fe22043e788210dda1aac91a924aa50b1ca47a0524baaa2045291cc039230148ae4038812a3f747ec77083811e1547ee1b9838d1e8147e61bc8e9ea3e73cd41b98f00a3e313e409651cd9dc246de0988bb0a33b2f041b98bb0a32303e423580f0a30346041be83731bf9460677083891c1145de0978ae6a2db4cc4917516b9cb204c45c75147863e0c945e040398e7e00e2725ce8b1cca392c28d8670a1f703f4a89935b29d615b42ba85f496ef15b42ba85f2908f16d42f9436b821e543ca96884720310b662ba83c50af6535201cc72d00720b64198938d06760c1c1d2873d11ba45dc2e880ff16ee43ec33884f30a220dac74250fb9c9a4e8c7804fcf8ade15dc2fa42d98e5a00e407f82d921f64e348a383bb074a1cf446e827d22ee56cc7e78187230203f421b86e522d6499a5bbcb771d2145ae086951300293f3e1d288dd0ba203f437285fb1f9e478c145916b254e45b287dc2d9228e0eec01c80ff074a1cf446e872d052256cc13e8fcf00fe46749334fcf886e1b9c26a958f243e47fc8f091cd056e3a141e48e6685b3451c1dd803901fa03fc1d2873d11ba1cb40878b09029a43ec16c9267007e3f3a16cc10f16120b6417f84ff0b7e520c09342d98dca17eca19843701fa1e64947856b0fa61c4c6d4828b2aea464416c91e2a1f710dc14881bd26f606cc0df95750dce1354ac7921f244a478480490fb23fe10141618e66a2ef346c686810b23f145ae371806522ed451e8f8916b00720efc1b683a50e7a23743969147230301b48c051919d2233fcac58ab71bda174424c8cdaa3034604a8195010a221524270880f0bbe49bc4348c211ab24cd468d5147807247c4027916b01fa03fc1d2873d11ba1cb43729589286617ec8c891b70dc64b2c0a5814f0452451a8dbc43709aa563c8db921123de55dc8f951f1877e1cb48f883a2a3f333fc6ac93f71a1947ce1619106a3e345ac01c80fd086e03fc1d2873d11ba1cb4372810f24ce049cac494330bf613fca87914723e246dcabb8711046147c637180f901e20bcc00a51b7886e1354ac791ab242248e48f782c52b15451e95381eb228e367c6ed87c71b060c8c338519da71a1b94082810d29ae45da8b5c72d077e45ac1d151919d0a534c733517781fa00548c095032a022634288854926ed45ae01c80fd01fe0e9439e88dd0e5a1b949bd958922ee013c035918122d545de9bd810f077e049c8bb81872acd4606a8186b52a0145de94782f10ae64a128b5d5030a921384a69880f1ed23bb49a68e129f9f061c00a4f038a224d426d2c10b25852dde9c68f972a963b4a584c30305f61b6c947493d80f64caa01cc73f007122c65bb8cdb17dd22b61e484910b9e144438793331102220c44292e710b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc07e8bd10f8214442a486b52742138427a86cd101e205c2ef8ec710021f9443486eb08661e9c3948e9f1d9e0d7c23f91f907691f0603d853117a24dec7648f871e021f240568e2285971f3408c80ff2b120b2c7338e850792152426f85df10d21f0467f83290baa1bc427a91a1221d1f0608c80ff05963a142a495891cce0f2426f85df10d2203c4008437113203f43e687c11c761b3418a92c9230d1f0673389771bda10d473e843307ca11ec94242cb85961f3418f811901fe56243e085490d6a13842ef88690dd650cc3948d552ad23d923e0c2cb0f9a0c7c21b811901fe03f41ed80390dca3d7c6a685d50e5247cc78085fb1f260d7c905906f092209d422086772a8a0ed2165c7cd063e046407f958900f20b2c3e093a10d9a1ca442847c19ebe3b243e08dcf050e456478047c186f21b3418f83650f824b243948f928f8321cc3f283b504be388a165c11900f21f3418f843701fe03f41ed95890dca043c36f9453066a543c94685490d6a138440b85df0f8221a43758ff513ba4a04ab38db905460d941654ff5886e0f247fa8729080e506c91c91eaa51b10dc4ff8f5f1c464a041be8dcf06ca097c1da87dd100210d47c3951908660f94942c0ad08c5468624891878e523a32428ceb72a7e3b3a3e6c11900721f3407f8e5910a23cd42a485110d6a13842ef886927461bac3668eab26f634ac2e88fdc96931f0c5a447cd8072270c4e08119086e3c5c28d9187060e03fc07e8e591e6a0c3c19185491d5634ac9cd807928a6203c3e69281022a38244e18ee123024682940c2870e52492e07c9239886a132a8d0c36303be0d5c1519566a30f3c5c07f8e591e6a54fc7eec7291e793806491810f1c7524ee1b9931287b30a3c49e41439276050c1ec8ab697c70ca41b0826d25d10f6608c843701fe0f64298807b01fa3a4474284d70a922f4473e8433043a39325e8c3e9095e541a5c5c97502ba4efa1ecc11901fe56247488e851cce15249cd880f24de25d47264143823224ec0a18b190d960c7c07f81dba7462c320a1c119007203fc0a181db0d960f649434b7b8c7e10b21ecc07b0a620c7c21b94ed098e03f49d1950713fa09ea0edc0390dca1d1c21b811901fe285c50c814300f614c426380fd04f6541a0a1c11901fe0c7c0a186cb03b64e8c7af41db823200e407f81430d96562418f896703b63b2408593f71e01076e08783811e02546c1af870f03de21fc2ea87cf1a9a0d6419a9453054613fca304143ab120c7c21b8f971ed2152435a83c912ce51bc0a184dd263e4e347cf8079102e171419a82950f82076c1ec8153230e0ec4167493b80722b9c7a08e590072046407f8f350d9624ec46e8b7b1e2e4e8c428c307061e21444914b7b8b9e4db249dcf350d9610dc5bd8f1700f64e8c1838323127634aa5bdc6b50a92144436583c909ba203c9378e091b663b82428c10f1d55050e1fb8549079254442ea931e823300e408c88510285272605189c896eb2cfc12c4b7390424b625a4c86725b1214609a8850939302945ba48518012214491c48b18a9214443d488030bbe4e6a428c00910a22ef424080a50d961cec5e194c7072a2dc2456c38d11592146004885125ee2ee2428c009170a1cec5e1851b0b9e10e65d381ef8d960e343878671266621fc44087cf10421ba416282bb06b1050e01c811913921cac004814303de28dc520873b147a11fc1c086cb298e02b4514421d8aa208720f7c72b001210e493e81ef17aa2f2c1c0847f299a02b45b941ef801210e424881ef063e2e2c5c193e7172907be21c84910b9e146c42886cb0ce24b240f78bac90a3173c5db8be7172a0d7caa38b7e88731cec5f18bf90e7649f45e88bb307021b2c23d870f264a2dea0a1c00902861cec51e8a2f08721cac52044398d9625d4440882108711b9e2488fdc88734bdc51992c9063e28aa0a1c0091c021cac8ce927d02862ea45d78bb70b9e1b2c9b68b8282870024700927d06e6050c1d984392a8612cc395927d233a173c21b839f116248941e48851243d10e6248954282870dcc0048e0109661cac93e919d028610e43738bd512ea19c444392ed0fca4efc5ae8b73073e0a1c13491a08dcf1cac93e919d0286173c3388bef2a7e2e5221cc3730286154421b8491179a2f5426b854912ea19c410e88870ba219b421c87e5076a2d24373839f233d380639d8bb30e7649f45e8919d17d60f242a4872b17f2050c4ba887f0bbe137435a8b90939300e408c8009146238044e48bbc9c031cec5e18e0124731cac5e34e01a4fa2ee424893e7174d2726004927d17721cec5e185cf233a2efc3958bc70d964db45c249c5893221e605294c69027137440985df250221a443c47fd8ba21baa3d4c49308664bf2379c25d01e11bb63d487e285c70b8c28446ad8ace194a31fc3c504f50c6619283191c6117362a485cf2736443c2ef84f510d24b222e4c39529dd002609880088acb219c9644009801215941928e428acb002472185650e563b9a2b2c0090d964e9c76f85212a4e1b2c93e873b1db2156477184b325923b740f7c8671002216a004c009064a1cac0f744d9825e2ab20f7ce5f0e1e0e340979333155a220c93e873b100e394472d885b03de39548ce8e5680131cac00484d88a6f073c1a644d9820e147c0979525071a19c439d952b0b9e54cc97b952f2656) (ReplayFast.packedGroup 6 0x12cc4568aa691630c3ca9a8ea28eb300e455b821d05623fd41658119028654c4296855908f21d622a1d5311cbe54d478e42cb8072050c55b8ff5043a0ac4a98927d25ee0b2c4fe8fdd1162150c1878ea7291e2712458ce5f061e3ac2165c14325ee49f401c821d05620b2c4588aa7955a2b0408593f7159d22c601c8ab71fea087415895312746150e72d8e311caa0e4c4e242cb80722adc10e82b12a624e8c72f42b1843a04640a1852d0ab200e40878543060e049c02782b1098a514c26488b0856304640a1810f0a5a150c1838127009e08742a4851100723fd416582b1116201ac55394d31ca21ad4270880f24de556476c4aa7823200e410e89c713964062458c7a929a62a9a158c21d156e00e472f82b115d90b2e7fa8119028614b42a1821d156e156423c803925ee4dec4588aa7155e0b2c556832314d52abe69383231ca92a9e72d83231a5922c672f83231a611ea672883231a45150e10e8119028614b42ac847900721ea43658543098a13243ac45438f521b2c08c821d028614b42ac847900721cec2a1875890e717442e78d228eb314449d08e5b0b9a39422a1c039028604642968559043a1ea439d851108f24bdc9bd854310e60b2c5358759159d0b2e31c86cb0a2227141c68e431a261ad416548739dba1d6469345438d96152426b85511cb63cbc77192d90866150a3d4c21d156e04640a1852d0ab200e472f86b505622bb4262945309923c74a9f8ec685631ad455b8039043a144408c81430a5a156423c87a91e8a1f0478e937b056234c23d4c4c309623c7479983c90f5248ac439487788661de613a85d109dd102609a8ac8843b2adc08c81430a5a156423c821d06520c5418f84090ef221dc71988b10966132471b8d7b1c7922c610e8315063e2adc194840910ee38cc08c81430a5a15643bc84370e762aa42678e3d115a38ba43bc119028614b42ac8ab7043a0ca418a831f08121de423c88770966514c2648cfb1a0235ec67b48778232050c10e83070a5a043c093804f156e0ca418a831f08121cec43b94d3026a2aba43bc31f154d1de6183852d1a0a39047369453021e2af4093804f29a63a5425888b11d0510260a1811924fa1cec97b84090d960e043bc937b155238f44e28e368ef333ec53289c51a011026682937b1c8108762888119028614b42ac84790ef212cc264840910ee1ad455985cd0232050c29685590ef21314259840910ee1ad42a484d71cc610cc10e8e449567152426b8e7f08660874727487788121b2c2a48f02881304640a18ab70a5a15643bc84c9098a102426d8ebb10ee54fc585487790ee39b23bcc5110232050c296855908f21de435a8ab30e762a9c09a915895671de435a8ab70a92135c0a1803925ee531409a8ab3086608745554aa7826a2ae23bccab7081215242888135275a4d42204cab70a2204640a1852d0ab211e43bc84c50966514c2648aa70d6a1024ad18b0b0d960e0433886f110ce49bc38e86391c912c2e2968559098a144423c85cd1cd910262888e691d2a39fc68083c90d960f942ea840925061bc2553c11902862adc29685590ef213242629453096615242888479154e2c2c3e08e6d1eba34f4a43863d1c312a9e2a4851116163db4ab48d5c8ef32adc2888119028614b42ac847921f604d455386b5157a1de48acc5cd155d1de6296855908f24dec97b8a65156609d43bc4aa7826a43ec08c8143156e1524288852d0ab211e43e08aa716162be2553c13521f604640a18ab70a921444296855908f24dec97b8aa716171b2c9a84aa7957a2c2c53d94870c7a2a9a87dcab71fea15242888135163a2ae436586b526a13fd639d81429fbb2ab41878ac09ddf555c7564ec79e3255a46964cd587ca4da255bc72b02851f062a483c90b9e1f024fed39d1d59076e68a85d11ddd050e0a1813503b521ce288854909b921be19a8cfe8f9b01fc9be46f38dc24c22165c5d104ee21ba0edc0390232076c01c81191cb21f3477085110596332c75542cb80723964379811905964dec08c85490a2200e472c87cd1a561ca446e8813a7a23082379c03902321f347708f4123f61bca3e6c6b503b51bce387933310fe177c08c803901fe3cd428893e0859700e472c82cb02863c5c24986f31e6a15241e486b50f82173c7ee42cb80723d0478b851b02323b848fd870f266621fc2ef80ff1e6a152466a41db81fe3cd20a1c2cb156e0b2c0a18ac700722b9c18a86cd0de6076a0a1c2cb156e0464165814326f62b5c1658a750de62c3435a803915ce0c7c2a4851106e60d7c2709329102e177c3f28869076a068c37546f381fe04620a1c143059600e408c80ff15ce1bcc18f8ab68f83146c40946f3956e2bd4586953f0e522c52165c143023200e437282cb0de61f042fc80fd12ee1f341a28851a6b6248a3e6c6f302320b2c29880fd12ee043c36f88508f831bcc08c82cb00f614c43e6843726f638ec1bc810b01fe03f45e88e7d0e523a349958dec8de70464165807b0a6200e421b86e50f8203fc07e86f3068a248c2829507098e43ea379c11905961f043e6831f00f621cc28885490d6a4e8427084f90bbe21a439488990a92138440b87e5101e1dfc1b9835f025a0ed405086f29133346c6108f0690e71b7c08c810f059603fc29880fd13fa214631f85088f831f3418f8119059601ec298843726f6)) (q (ReplayFast.packedGroup 6 0x3fc709446d8e56478c39281252402195c28481e106be45a423691391bda091c85044e58e560ca4746835f01fe3e4c35a84e50f812d4619485d50a36393477c8f0701fe09d478086b510ee1f0443483650bbe367c316936709c52d3609c9180969320842224b45820a146c1fb8b491c021cec0988e39169a2d449768b450ff219c271cc131020a38045a483290baa1cec2a9851b294e00e471c86cb0ce21bc45d98bab10ce4b1425f926f09fa1c74318863908de2eb271cc3290baa1cec5fc8bb717be09d496284bf0a4222645f78b6b06c21f0435a8b949c032d24082851b026204e45fa8b4b0baa0ca43388bb096931cac0828729169134ce254910a96930fdc37285fb0ff20d345a4813102722e3c5d8835f23ad2d262e785d502622d323fcc31f06520cac5a041059c72041429687f924fa1caca27855328a63ad401c8ee91ea63acca7a8e608ff3041471c927d0e761caca278553007203fc7748f4b1a661d647a98511065219c22dbc8670a7656d2158c6cd1692493a082ce39056201ec08981390072380407f810523f616dc7268ef91e163c0425d940d11321b2c12e8d9f25b20d943fc45b7827247ec01c85b706be24ec25d940d01e6097405083b50fba1f843bf926f104204b4a8d84f925b124ee7bf8f730d9619364ba881925b116de09c803910f239cc4ba84bb281a2264443825d1b061f9449d4105827200e407f8e0100f616dc1b9810506be3a5475084bb281a03cc12e80a1076a1f243ee87e11d921dfc410864c9d433dcc75f8ccb8a221ad46654e959c0201ec9bd80ff0e52384c742c4bb281a39b644c829a9c2735047bd8f7310df1ad473d4105827216dc1b98e01007201ec73980ff0976503474280f304ba144405088991b0624ec3ee87e10efe2084096810509f2042c49186f11c7621bc2e89186913318b422a45b7807201ec7268ef901fe12ec78080f30a221ad405085b71d3e1e9c085936522d516de3728e4d01fe3c0435a8511097601ec298937b0e52226443485df09c60f1c22c842b085216dc3dc4e01860e0c5418f8e008d670e0475042b19c7204e477680ff2b123d7c733831f0d6a0ac47368f6885633a5407f8f5f1cce1ad41af831f06e6384c3948f651cf61acc69c87dd0fc201e43bf8821056204b405080ad01e612a47ab4ebba85619d275ac37307023bca74ac0391e9938e671c927d02622ea40988e3924fa2e1caa185531d2a3a6e01c8bc89d2b49f4962850b0a421cac5e68bd51d171ad4736c6cb260625d271cc1391c7204c45d88b79230200e45ec8b8f228e0d7c7368e8b076a1f743f0877f10420ac409680a1015a498c5f04e8b84ba098ca06807d16953a0e0cb946c9cf709d42e887c09cdb1aac35a92bd17d1399603e84c72571398e0bd950a9c97174413a86749c7304e45e7c131179d38de312828f046138ce25985589c3314b426485589993042c1c78cc89beb12146d8c3e5059702b431e82ca9acf02849384d4380723c92693c3891c1d34162e785d51a5934060998bba99f7220441086e8902b01e495c44dd906220542aa84dd08f236c243bc32310ed33569858014970320dc22b4b0b87ca4c721ebc01507ae1142301c0470c052ade31f954e8b9b12442e64ab38f9e177c1ad853b09c12abe26080f8954f006c0af4a0b9ace1142504c4bf252927f61be8df4938b12a422a48b180a23a6a456c045016d1d4623d875090f339e4a628e91289e2e5243bc5d50dd5202609c813117b11ff61e785230c7e01a421447c18ff21baa3c7c3cf28051d663ac8f4f0baa350a3acc5d10b9e34ca359c37d04d20ed2357c26904ce2ae231bc4a70ab118ce29685588acb04048b6953689df135c366810b19a9111635a86ea859719d44048466856313cc9a2421d87c64d820a1c5cf0a36208422284f52591046624887c081570c5418f832b170100e608c80ff00a208740a180391cae3b7c395873b1e763cdc365838d01563c54094c51b01f7173c0f740aba4fa4bdc57289c51e5502a619187fc80a3087408c81430a5a156423c8ff500a203ec395812901fe4e5c05584b305620b2c05484ef1d1639946bd8e7a89df042c92793f70f8615947b140a99e0a02a477542cb9d9a3ad46bd8ec4856355547cd40ab8232050c10e805101f604a407f872b1fea02aa094c11901fe04a2137c135112904a608c814325ee49f42968559043a01443958ff508f24e5ca0e812902161d6409a944527ee2b52094cecd1d8a2b141c0887881f70c5418f80ff1c71014610e8119028614b407f82b10232050c395852d059603fc7fa821d00a2514c055c78f2839014608c81430e5614b416580ff1fea08742ac847904de150c3c784b31c9613bc0558d5304ea0142055c51b0ce202a66bd8efe80a3146c6a98f891412282c782843307ca0dcc1af83b50fba1f84400882125ce118c43a86eb256202ac09480a90c6618dc35986af00a24a2c15480fa89df150c7aa8d371ec610cc13a84ee8f1f04d45898af30a361e3a137c72b1f36353c7b0851b04dd0ac618f82b128a61d6609a8ab48a87173cad342cb82323fd410e81430a5a156423c927d25ee4dec07f82b1059604d45398b0710ee2c3a165c1430e560874a1c42b186520c7c67e421d843a2adc08c81430a5a156401c82b12a623fd41658eef0a861d644588e311ca20e4ca1d8e431caa) (q (ReplayFast.packedGroup 6 0xc940998f170b9e308479a86b50dd621a443885df0ef6138c87f83c708064adc68b4c218596045461084790952345e7968e091a2709846d84c219382270c1eb806701e603e470480b504ba37d47964b8382663962500c72b00a213bc28b864b170a2eec24a924910521f0c4008b83177228045f5d111177d28065c28ba7249e2e5c36f81010a462eec46788d116e221545008bbc97070144277864b1776125428b9249105220043e18b85119e2344ab28bbf174e493c5cb8b83177a040421a4b8390aa2dc2325c0510c952dce24d84951e212d363e7835a95674de44e5493b89063cba43cc5a107c11f860998bb88873237479242df8fc2014432c82df0aa649f401c872b10f212fc96292950a1610e467a8d311a2603ec69144398cb21b942fd85d108721e0c372834d0aa2041c45886711e3a015c9828ff89163390c7738ed91dbe1b2c9d848799e221d647298f290a3607bc76d4439978e10e45c242df80a21e0c372834d0cb221e4165811505be39645e08d2b1dc2055428f85d106c622c479a86b5059e4e1461042df822a1e0c372834d0cb2145c0998b47170a0b7c2e888b1177e1ad42a28c21263e21c41e38831256e26942448bbc9163475c2fd84bb260121e602887830dca0d3432c84ef0a2e04cc46888cf168e2e145dd85d10a8e12542aa882d104202a497086f10d561ad45cb86c9177e04042b287130bf620e48eb82c921c920262a9873b1a851f860288783020a1f843ef873b24fa2f0c6968f451e32147c2ea86711dc51f86028878302662d1c5e38bc3170a4b4c5dd8ba70a8e1b2c02888cf11a2145c0f7838d0e1e17142ea933310f62ee4440847d10422ef496c8bbf0202148c00a8069260d1f7e0288f3d25a613ba3c1c783168e0c8c5c24783864a0cb467a464da4fa2022082c72b00a20412325c13309df00e479142df970a0d8c5d342cb9d8a12ec44c41058e522f0c0998f3c80a30b7c326893b020a0fdc09c803900a20c5418f83b317d603fc07e944f1a663a3473e85cf07ca12141658dec80a304e4326893b05be041437280510c961e0c2e784ef289e1d1a277c0390a361f7c29694530ab203fc25984ef03de3b0c1588f7889df146c2a888b11dee13bc77a47df9efe19c477c4783827200e43c1944f1e0e3e7c4ba86cb01fe22045b995208f072d347bd8f831df614b4a7a94531d81192e02881390c9a24ec082851b07ee1cac3c18e390fbe173c8c087e106be173c1fb80ff01fa192c69987c10d6a388c7c384852a8d1f866cf80ff06ca09c47308f008fbf04e47838dd706e60d7c07f95211c4a192c35a81df076a2acc3ef478380723dec77c85cf06e60d7c07f8e1b1ee609a47304051827200e416f864d00f2044c49d81050a36014443c87e1289e3a343c18e4c8fc3146c73a85cf170501461fb872b1d1a01447268e3906e6360c9df87dd0fc21dfc41092c909f204b40508ded01e602b42548e7c97d739cc71a8b958a5a514a5c1ce470ce239e2326c93b05be0414326831f075e0ea409c813100723a545c48b8f172a12fc44c8b8316aa25d4387887f0f9e0d6c0ef8b6c901312fc505464d827204c440480390c9a173c28d94a71d422fac25f92951132345c3388b9517de2dac1af86b504e21f0268bcbaf17063a2c5ac86b506ca1f025f5cbb117ea07bc5c7464d97f22e445ed8bf10d9612fc94a8bb30c9a2faa404c1310272384c68b83f710123b14395813902622e3c75a94a29d8b18b43898457132b00b44ca4eb586be236446d83730b9e146c13893bf0f821f743f086b50efe1f0c4108be9249e1bc45cf84f9025a02840808073086a03cc5f084792a8e2de2759c17b0099202609c80390e562022750c51b17be2eac3c18bda9d2b1cac5c74e8b976609c45ac4e138e562fc268bc72b176127f61bc89fc92770b7c39d893b063e345c09c8d4700a13806ad592d8927704e468b82df0e761ca407f80391a8e014449d8ef89a8f130440a4d178e7604e401c92d3101105c613f92bb02e12d163ed879c80a30144739486f8b9e4baa16fc2df168a0414700813910de0c7c67f944f1c2521be09c851b07ee00e468b83731d1621bca2787590ce2351a745c3f70e5635546a085cf1c7203fc3e395391a9a33fc1b08e618d6a1f02437c51b1aaa173c4374e13807233e268bcd1b289e345a700c2df168a041428d873b0272346c07f8d4d0e5233fc6ac8b51863e3a2a437cd1b0ce235623d3c0391a810b7e3d382df168a04e419481050baa146c01c886f0d960e0433886f110ce49bc38e8b51289e14b477d85590c7212cc77a486f827200e41948e01289e2d3477e8e791f0603fc1af886f1ef1380609c8039065204147cf91fb16a23a4407f835f10de547a5a6c373070200e477e47a7968a1cec16f8329020a175428d813923f600e407f87a7169a19c47cb8e910d6a0d7c3e04b4d8e7639347808ef90d6a130444c87c106ca367a3d3c73b0652097413687a71bb619c46cf47a7a46a188c11880fd2aed139636592e485bf1ca416f446d8c5a271216fc10507ee1b942fd81390e560ca42ea82df068a1e9c1cc91e285bf2d1409c8039020a0fdc37285fb0e560ca42ea810f0dbe2d345a884e504ea11b47008e390536462c70982df06be45fc73d82c102ca434271cc62d01fa1c4c4ca84569c270a6c6c183612331380609c8e7306be) (ReplayFast.packedGroup 6 0x12a427782b107ee087408280511c7203f450081151a662faa500c479093603cc0508a00895312a408284ef05620fdca298527043a014471c80fd022a34cc49d8beb97d6173c72d91111e6d2fae49d8beb22223cdc79589c71c0d2fae72d8e55138e379a49dc49b127512a608280ff00a22fac23c84a91841336e35a89a510c621da610cd29222233d2254c21d17d612a423c8051056213bc6828cdb22223cdc7038c211e55336e72d8de71caa30861328db092d726fc888896a97d713bc10e8e6d01f12d3680a9107032244f24e3c4851a2524a62e7896e90e32d3443f44dda6d61382158c105043a513c02886b11252137472c8eab1e6a0c3c1588ee089bb145c494821d10e212ec082853100f613bc3588051281a226412e80f3022a02844e3854514022fac88886b5091213842ef88691dae3a646fb8ea70712077c26e4beb89ae1544718917702161b34936812c94033ab472d87c91dc5271e72b8ea90f923b7a494c10510e20874277807b26f63a12458c9bd12d224a421c89c690e301442778f190d623c54082821d289e3c5c72880fd222234cc40ac4891e2513be969821d820a01442a884ef0d62087428d88151e463c84296872b0e76156426b8f291e4a11e425986cb1e3e0f9431c95412685046635a8118843b13bc028821d24fa00e4788481589de00e23d6c26519b51ea61f7850889df014428b86b10f5213bc3d68ea51e421b3418793c08f5b13bc3d486b10aa6087428b8051091e151cab285551d5220a43e188b089df1ac42a9821d00a213ba3d4c6b10aa60874082805109de1ea44db89b51e421eb479488131a4a03f48888483086a3c7a409c6b5064647023d6d11109361ca479247a98a2e151c2a9821d091e014435884ef2aca1ea479d86cb10251ea628b85470aa608742478555105220043588051020a13bcab289bd137e1ca479b87a91a5203f47038855086a3caa3d4d5651e6e173c28b8547091e1554416882110ee1aac389860d12de099470344ef9ca64c5c72b421d80a2087427747858c723f6443a421d843a1e1437281050d621ea43a3807b098e20542988345024e1414a83802d08511ea635881050a2e01440878923060e1ea47948e531e421b2c9e047a98d62151c082807b0a62043c49183070a2e014407e8bd10f521eb436593a31e5611f4409d54d1dbd1eb679d8f3308fa44423d4c5470a2e014472f8e550d9611f4aa68e428f1f151cac3478580a2394478e87851d46042c9fb8ed88f0b01447888547020a1ac478a878f0f5a1e123c7c0511ca204143c787a92222202623c88148f1f1ad48e0421d80a213bc0288105043a01ec788854700f21ca407f8784843b145c0828051043a394c394878f0f5a3a94366830f01fe4f04790478f80a21ca479281051ca6349421c80ff1e4110e628b85450d6a204a10ec10500a21ca43c787ad0d62202408285310a8e145c0288551087212542aa8829105620b43e185df104221c408586cd1402444410e896912d6171407e86f1060e2e0e9ad81269403395c458d24f1dbd087626b84df043a1b72438ce3122223aa2404ce511d463c6478a86cd061e1ad49c947ada6f6514c7288f190a4e2dcc8888f148f1f1ca42a380510d621e1402884390a2e151c24a855510522004082853100a21e3c88880fd17a2395442a8de68f1f0414298805101fa2f4479588551c0d1e1628b8e511a463c6478a8b730d6a155443180a88ef712549af46b181fe0412325cf4123f64cd4770450b8e1e1392283c4ff0a0d0fe62e892e087af0f1c26f42df8d624f6a165c49110b618e421983e5100a4d3c29f87f0820b0b7c028810505960f5c1fc8bc7174e192c93e92c51772142c07d8b848c97196494343f980a21544083851f0c9649f425f92c5252a13f43c285cf0f1e0c9445886711e761ad437583f910ce21a443884f51002177c3bd84e109c643fc29c83c70806013c95b80f325523cca3c7c5511cbe390c72b86cb071a1c3c26b9333110222143f8878707ca04b46b38e548f0b3c7476c8e511e2a1b2c1c6870f064a3802325c0510c9604cc8fd8ee11e823cd438786cb266622044108e59064a4b62325c51f00a204cc72c8ee11e8207bc2e285cf0f1e3c5a1ebc0510c962f1c5dd86cb0072151c24a851707ad192e028864b24fa00247888f290b9e3b6c028851f03de394a165c10505be0144165878525a62f0a3c2c0510aa2041c28f87850e7649f425f92c51e8a3b8c78c929509fa1b2c1c6870f1e6e4ccc26b8881110a1fc43c383e5025a359c79747858a3e041c02881331cb23cf48fd8ee11e820c9414a84c10e1e03e4abd93328597041416f8051059610e427782950c962f1c5dd878523a62ee23c2c5470d96014428b848f07af55345d342cb80a22022082c2df020a1cac0288a01059604543c288d1119e2f045c28ba70a2e2e0c5dc84bb00fa50340798b7104ba02841c481df0f922e5c36f83d7177e1ad426e8bbd091218f44d282590f5e20d226ec54507d211bc26e86310f5a09621ebc4bb0a46022c1eb4b8380a2126c5f585cf00a20b2c08a8b8309522ef46898b709707233c46883d700ce03cc07c8b71016a09746d88bbc8f0b014450082cb022a041c5c184bb00fa5034079825d014204cc77091811c1204b40ef87850f560964318863d25fe3cb25c1c51f00a2280416581151706)))) (q (q (ReplayFast.packedGroup 6 0x2c443c0803915f908ce11983b494e709a45d14a3980960612454d0dd20311e068138b13156a2c444548a8d21962c3c5398ae504e22b1451c94ff0d964bc42968af30ab2146c2e78479094e2c1c31c87f50cea0ea43c08852958b409c5898ab516221b2c8658b0f14e62b94195813f161a4bc457992c910ce49bc4ba8ad4956b1cdc8498a7394e61ce45884a73a1962c3c8138b1321a61cfc58688a90a2e2b545468ab506c6295c38781ef19be17442e78ac515e64dec53950dd821a01b493345b78a2e1b2c2e788630b6e1ba2869ca3914ae04cc39f8b0ca19b057497150cb8c421c4c4548a8d0c424dfc104869b08a922a631688a908ae115445888ab89722652454d02716262c3c8508b110c5a22ac4548ad508ae11544588a570e1e265425b86ab083e106c2528b0d160e145c0998639285e28e41838ec6a1431ce439b9093a9fe2b92813c72d15ca1caca7f450b8716142a80dc7230ca940562dc82aa9feb15c42fb46f3821e14c43794fdd8c4a1162346c68d0f713f66a3a815e9f3752f45734f63a7fe509c10d8205205135be00e8f6300b9357e048874d01661dcc3d14c158b1a057a497c0f900ea01a400a47fd897604043fe953688cb11945a7892f1a5e04c460a4d5b897e19346a8c02d08a124be497873f1aad35164078e388c9b2824326492f88ca2d3c0998c1488cb30546a284651aae04e4697892f0e5a357a69dc6cf02160d8c677c70f12630a9494d492f9ade24bc7ee873d1ab618ec677492f9ade03fc6a88881110a4b0441889a51f36343c08586cf1a0624bc18382db054a347a497c0ff1aa2151407e8931125e1cf46ad92cf10a234ea7cdc10f0662248c39e8d3b0936356a6b7c39519dd352e93788010c7235bc095897288cb14b46a2872b0e761cfc6af85591ab634bc23c84b31a96305431c838108c9351653c8d451f3634ba6a2c73f1aae04dc60a44659fb23514232880711063f7638d870f1a3d119621984650ea2029469d927d14f13f669788d3b07ca347c387871b1106201c23380a514f2513c0988b4e9f3704d460a4f9388fe531a7c4c68d0bf53e1e99c8f83827604c45224f55a9fa313c55681371cb12dee92d8b2d29762f023c2c47f0f0909ee13d807b01fe0b349338f83059a0434462901884f703f42fc8f8301fe01ec145940d0a622dec7aa887904f610b27aacf8300f614c4499863f1ea92dee5bd859f0b3224ca761c5471ebd2dee03d853101fe0a2ca06877716f60fac761842c96f701ec145940d0a6203fc3bb8f8307b217d45bd4f8385164eaa7b6c14b029a0cec0e94f63a932008a7afc51725bd3d7625795809eab20dc3e9859f08593d4e41c822d254d390636586cd1c81218e28b85cf259e218c3744f0590622692780c1270076009400a4eff804e05aa77ac16f19fd39a6ad192d70baa39a2779c10b070a04b2777c0330032030c02e4eeb8b1605141e587eb0f2d3ba69f1802b10721f4c1168d2d8ad207c2104c2091a593b5e76b81149dcf4bdc2fd4ed9826a306276bc131183135866b88d751ac23062766cecd21ba472c16191c29d9b3b3487c82b923b93b3615b82bd21d53b1e09380fd26b53b1609b8a909d8715dc2ba9019021a16d26b7c80124de35ba75ac16f04b53a9e01b823d02e93a8686590e5033242b2104cea11d4e082410590709d4f3a8482f821521993a8610b8219041a4162696cea11a5a40ac10d90cc9a5b08446964ea1a1a640ec10790f487eb1f541fa40ab874a02ac71f4e8b86fe4dd26bbc3a5020935ce9c883468e4b1b7c3924d6f88ce119427a93409adb0cc44914d6985ce35a26b5c405079535a60da81809acb03044b58f17093e3cf26b1cd730e5635dc3658d6b24fa35a46b18b531aca35b4259929505be35ba6b2c49127ce35926b1d27d1ad214b46bd8559096635b26b0cd6102662d4a6b0ce991d16358c085872d1aee35849fb8d649d3304e408a4e958e5a0e8a745c72d1aee043c1988c1901fe35bc39f8d710a8a3594aac8885026e20c453e873d124635cc9678d689d0b043c36b83392a1d39b623f953c8d671acc9444e618a1a4f7271cc50f25f10a9e34082a69c6b146c9ac4d7b88fe35ea709c48d2035114e2a28452925701e44954e018a224ea26d8c1bf0541359e34a868b08b1351e19b87089a8708b441c82289a5b084c8184d17801e040a689c59f109130869bf84490e252fae81380d7212525ce38e84f512e524ee37e8508902b205449d8f18902b126c40a46b180260f1405b84708bcf145c358431986322e141878b968bc3179c2f04a0187123a622f0c5e10b05271e316822e92d725ac56f84a11e3119be2e7866e92d7127424d8ae8916318b438947ef8d6a3b5a3efc53124991ac62a295488c9717bc213425984d6028c1ca863b04b117ce93185f289df1fbc1e5421d894a087422a8631266d12a631582310b52115a10ec4a525fd041608284a900a20874158807100f213bca278e59024234ac19185d507ee1b9471c87df022a4a9c32c81550bf64392277c6b1020a12a4158821d00a24b4c03c88b107ee01940388d33127625ac80c44a980a2041410e944f09521ac415884ef1e7a173ca2783f71c7203f408a8d331c12271c79644ef80a2041410e944f0952396415886b11e6a1ad427788771a8e34aa277c105043a513c028886724de1ca432544a98d62) (q (ReplayFast.packedGroup 6 0x30c23c2c6cd062a4b24433926f1d1630621bdc58707ee1cdc2588a730e7e1cac29681150e7615643c28135185e3074618928d0a360c541bd84e50e1e307a3c2c4790aa62a4c5228a81152a4eb4548831525921e1443384a71a962a2a539cf871db10de61bc83811b2d12c6258872b1db229cc61883a51ae129ce3958a729ae3014409a8a9494e71cdc6f0483f87ca121431c9415288d17f60c7918a89db0bac28444b1907e154c6b18715096213b439d927d0e6e2da46ee873f172a18cc31d8115053617f485d84b304d219548d944ed89621cfc39b8115152604d461744b19db2154c6b1873b22ee12c45b38a271f06161a258c3a5053e1b2c2a98d630c6611e42c38a7307ee146c6c28a91063e099c276845b094e12c407f89671ba113b637287151ae219546e4918f09da0cd485d517786fe0e94372927d0b0e041428d8b23172a18cc3e390bb08f212cc19487ad09da37227c1c49f14e520fe76c8737107e161c2a98d6306fe0e947c181050e7630b431d86cb065656948bb4a7386fe29ca954c7cb253b0424152929ca5371ad4366830f1c01351671a888092e749bc4008639091a25ca3c2ca8900722a4a2c3c73f25524a6c2c3872b24fa045497885530e6e351409a8c25183e154c97887371a8a1cdc6178115186214b42ac847925ee1b2c4ba83751102220c9608859184e18e43c2915909ee1f1c9bd8c1d2702306a2c3c5870e761cdc6ee4587a5524bc439d85531b8a00e42c352a99db2308c1d287371b7a014409a8a86a5374a6c5ae873f022a4abc94d92a91b6a1cfc962852b1b7a041461152af82762a1a954d29b0e6e36f42a9803918454a6e94d92f116be154c39b8b6900722c8a94dd2f10e7e04542a9927d0e6e04ec6a2ca89152600e4522481d886620746a246ad8c0e1ab49ab528d985a30bc2e78c228b0f1cec61643f58b0e0fd2031c50f079211ec1f28062a5171b5c2845289821a049a928c7c324a11f1692d87c4a30302348c052878ae61b8494782fea50b04dc53f43ffa1ba0ffa941c13316cd171e14885c6a50304bc6155271a252068c88c526d96263f5292dc5df1cc148e66c1923916a944860b79120a49b0b9ca4652398266306a5abc13316ad48ae09b8a92a3f7049408e8508a2430a941c191208b2312b497f443f887e16426e0c36f255d33be367810b06f20d7c67744b19b8a12c46e04b6b96d604cc618483f826230ba3a4c6070cfe18ba0a3c5ad0bb220fc41e8249028902460a3809100661d228fcc81f0bb1047e01e811f010147ce0df92cca3bb0734090834ca3a7009ca7b4ed58052187a6b5c019087a35aa767c43d01b22bba760c07918d93ab665583a5026a04145824e3d81fe0f6a564cac91c7131b62998341024d150628b86cb0a8214e443d42dda5820b725d0d43f0c8220a4400926f2682257a564c80f10021d4255ad2d510e91bf61bf878e881331b42048ecf0dfa474a204cc6d0dfa3ab439b8ed500a2102237ec6fd174231b439f81331d9d264e29792fa9323151c23e8ab48dfb1bf45648c6d0e7e04dc76746fd9c7a31b4760899113264b2c8ee8ed50dfa00e28eec33f0a663b1a71ec991132631b471e91c3867e14cc765d2cb1d8d38f6a278ecf0dfb04cc5d08139026e2b2407e86fd0aa63b5446e8ec08dfb26444c9801501fe4b2ca278ecb1d9e1bf45058479238614cc76a91111c79470e4c889932596513c7678c6d1d8e470c76a833f23a704e475651c39322264c96580151c7a03fc37e8a0b08f2513c76791111d951bf608684bb0a6218fc86e940d08aa10bc28485b5039e1bf43dc51a589764c328d0c46b0ca9348669083890716305a690cc05072a348220cc5090832049a8c3ca6319d604dc5ff4d6b8b1635aa8c0c0d501290eb641e86172526157c1d6517f839e17da859d17f2166067c5a6517f82a606a45a645d782ea516c2eb51778d961c727ddcfbb080a4292276c37f0c821b2c2765035803a40d28b6c31f0d961ad4781516b8d6a0c9478151598ba24bd28a3c903007226da885c03f290943fe62d8c7f054a31b287dc0391e8543e609a8c4ca1d7293c01c8ae0a1af04d448e50d59e36174c7a149fd93fa43546308371186943561b78377186d434e8d191a70cb64692865c0cb018a3ea285cc903120200527a8c10d10751d663ac84651f02174c7a849fd86e627f2850c20721712a9e2ca8aa6a1273ed406a90209bef37ec61c83851bed3b5e34d829e9ae318ec3208dc89ac735c45a9cd6316a61cfc76b4d639ac61cdc6ba4ed98e7e04526b1ced90e76513c6b14ed994fa1cfc76c81148f3f17dc2fa86d70f3d409e81392472422196c9095027a42a4864333921a99f71b2c67d955899bf04bc5bc4b13834a066c8574b1185924352587c2bf1d990aee58782bb058e435a587d0df058246ea35dc1c50d75191e32392fe961b04845864367803605dc1b3923e961b00940e680e92b31078613982ed03c12c1e32080a7267a1c5a57ec80124de21d4579c4f50e2d2b96365886286670ccc36b82fe95ab05547e64ac58616332252bc1bf28f90d5e52b8ad5204e2c4c1c683568f030a94a7492e286af0d5c572873f161a4284588851715aa1e0457e85470e5a1cf45898b0f0e1e1b2c9de4357951a53fa119c87f1102221c3e792c10fca0d5c11982d6956b1904219943d28992a3652b85530e6e) (ReplayFast.packedGroup 6 0x242c4478897129e241c043862d02ce015c47b8ad511dd020619685d10a2e20b441086f10d961cb449040558912145c00783c5002603fc48889a5105a20bc41092e710b20fe4a2486e3111e456402a8639120e103449040638102018c4604081914e245448c84890a2e01443c0801301fe244437189a5111e02e4416882125ce02044838b7709a6173c95880cb214d020607f8911001e004c9bd94490fde23da031c8a7122a2464244851700c624843878639288e220c4428807106256142aa813d121614e4447889712be241a031c72d00a31e04246805104e2018c04080a5122a1234158813b0f02014413880630102029445385290ab211e439589191182248413c83750c7225cc42991590cea119c47542b18f021234028827100c6020405282b11229029609a80a4856327d444740a5807202944fa92f111490296459889713d50206246808108c5020e09f808281030204138848d00a20fdc15880a5097b04fc46040a5912e145c07f807b13ae53ac2e288f7063e029441688210dd61bc435a86cd1315029692489a513cd020624680510f0204fc09c8463097a2302031c051091a02040318462810705044454063a9da018a040c051091a0204028848d0e7653b40414081814a49f41e1800f078a004c294864b0986020225ec53128a617e2233c5c512c1103629889e284e31e0424684bd0f021234028927d21ae22e2028c05101fe12342338063014b43a446d4063827e04e4460405188ce018c028848d0c9e02944ef8a11140627b4ab2897c814b119c03180512816132c246864f0f022ddc45380a50c7a10341e185cf246625641e4895a814b1e04a0584cb16ee02942e79419246d0296a0589dd13b227544d288291002229c4ab8855120d014624684672a2e1234233864f081a119c246864f00a21514246806308ce193c02881391232173c4a7860d0c5a25bc13888ee80a3119c3c0806316ee1234a0d891500a24ff44538013116602e426980a5214d193e3c084bd897a2852233c55300c612343c084671232287401c89ed0262237ca2781351169119e395848d0f02229c32789e1144224741f284851e6618e4441880708ce216c09880a513e2238ca2788b88c9f15ec03185750e56193c3c08b77091a229c3f98907124212142e789750c724f9c4408883246e242c973880710b212fc6cb888e8fe712342bd80630aea1cac327878116ee1fcc08281310b9e229c00980b91146239ca78888a9147173c24283e50a9a14b407f8135117a2a344ba86cb09ae35123f9c5530072275409888d3289e04d445144cd91c604c448e40638e7612343c0806313c210364ee8907026e0144451406380c610342468781099a12f409f813911821fccab288f68fe703fc0288910899b018c231848c881b018c246840d29ca0504452446382720504447440da6f2029e09c890a80c7018c4f59379014d102e2608fdc814f1234041c9d31165018e3c08a15114e123421b847b1c2a22cc2668063010610144bc83c3002602ec8524083914e1e0450a8437099a11ec03188b30786003c009840b0106257405d80a71f75102e23d843307ca118c28d880525ce102c1e489f680c722cc23d84330a360f94031840d0fe62004231c46312f3029c4ae40639166014c46d80ff13fe152403186b512f1385650a80511229274e09a8914897b04e448e4081810210a2246c9d311421e044e78903026e270c39584bd0919274e3c089cf020a240a246c8a7139612343c089cf13a61c3c31c9447110a20c47b189c3134a38527b1c9cb114e1e044e789d30c721c3ca23888125ce220c40388591b2e26cc4428787091a3d8c27b8903071a02940964f6390ea4bc44db4d97891a146c2e783e51b2d12f62a98039136e04bc25e863311a138564df80ff1c29192e1e183c50a52130c3254e15827a234246bc50d1c29225e1e188968f031e0439c890311ae1e0439c88d10e6e04cc4e149fb8a9227ea588d4e11ec52ace7668ab316220aea559cecd058a0aea46bc73911ae1cdc3c088a1120604dc4e148d78e6e1e0445386e30786270ca2089bf0a8a2acc4d988d729da26dc4e58433128e3e0a559c9c309060f0ca2089bf0a8a50fc4148ab3262e26da559cab31206352c7c1c72713a51e0639b878093ef03fc4ff49bb826a22ca3c0cf8313ee236c4dd94e30e4e263c1b98a190f0225e24ddc9bb1f07229c09c8f830e6a24627c1c3c32882244424489a5105249bc799872712413cce1ba8f0e8bdb131c2f649f7826227da787c70f0c721c6a4fdc3c3288227fa4fbc13f13771cdc48a490d827e43a2453cf0f1376243479989f7026a229c028873713f53cce78789bb0272243277fc1cb1dfd3c3e0c3890c93af11e4a7389d69c1f3ccc31e8e0e8fb70dcc78747a58fb61e9276cc6d70dbe1d1a745c2c7154d38ae071840700c1384e933853125dd372e11091d29b8f1cdc7154d979c264ac26cacfe91ae303447db4a738e1e0fea433ce2d0e6e38a23c7c50d10f51e06387835f0f011e1631c8afc8ea30e1c36792a925c5161e1c8878e8963220c403875086f7173c272437986f61cdc2588379183a219c6ca437986f61cec39b858709621e144338ddd14e62da439f872b0a5a513c08a8de10ab2371c1bc84b32876372a539c1311db1219e39f81048f0b3b6439b8c2f0e7630b42c387850e56))) (q (ReplayFast.packedGroup 6 0x34241868b468a9b1e0c18e831b169d084e3c18b9313b23972108c199047a213c57e420f806a16bc9f9420d8ee61eda105c3c508de01420fdc20b2aea310c1c58cc083f315344c041f7841a07ec10781f903ed083e0fd9163041e414a0fdc211042607ec8254ccd968233fc0998c00841755d463e420184160802606c70f03be0e2c4388db29747145c2aa467990fa19e2500cd9d071a30a233cd37f09d5158630386790ac10806500820104324282100d02b04024112583c027254d1fe621987f894f7097407280cd17d529de10e83be94d308743e34893883a26522a0c4a10ced0bee3ea9482843b0eec10e428d8ae6405a10ec3bd05160a14449821d14ca184417d873f230e0a3453b854107060a948e291bd058a473a2a0c54114d129de53381371a190a366028c0307060a3439c846485f700ac3e985670c2220dc17d8b77030a044417f85072462281c9ca4a6580564a3c2b587d29127299460081370e7e33fa10ec285043a1cb46694541826e346a10ec28b050a29ec39c821c851b0c3c666421d877a0a14232828b051a0874448889314ee290c534873f246229d428b81ef115251c210ec28508ca1b2c145828d04ba1cfc8c38d21180a304c6088dab0e1e128428b88830a822e8c43d8859160e30242a38c0d043a302a690c1371a36355401c8dab1a82220c31687ab045e077412c4ce1a3a243b467082c70f32481a53dc72d0e7e29ec6ac8137182d33868e890ed05724712669cd2119c130fe07e8d328fa31f4440b4c3d8a624c1a61dc46f08e218c4050932d0e3d219e5ca944f0a5a1cdc39d873f0e5630f493e855912b212cc43381051876311461f8d7b1891219e2a98dc710ce37e470b943b1c412abe14b8aae96f714eca174a018416334a4fecb7b1d1627f409e812f191927f65bd813b1d1525664fe895914020e0c1c78c72940328046314ea190d6281a745cb7b1d0604fc0988a589d072b9c0998a4e9cf700ec23580eb0175398e23584ce8f2b01643ca946c9c3b27ec3ae4e158b1a06a491f4df78c0a09240f34de38ace525a35ec6bd0d51215e00c88569b5f14942844d97827a2c9261ece1d1c0635dc61e42e985d214226afc59f038a17da530cdaf0ab11bbe53086ef0a1a144c5f944fb89f6357c6254d6da51e0aea6afc3850712378a6a2ce85131933be6778fd49a77043c6b646af8d5e2a5c13c8dee8baf00dc2d7823d0bad33be89881a9215d0d2e168834a99b3066457e4ccf88d61a1480d4b77836e520a587ca8d047e065c94b416b839205aa57ec5af1d4d21e6014887895ab16340c985af0bb128860e78a209567001404a4a8d847e3a0a510c7070bf52876090930492af10144ab4a0d8cfe194e30386529407045c496480d8066033402e44a38272306a1e5c3cb101a128a4fdc767012d19165a2864493ef117c4faccf113e31e6c3b980b293db100c21e8a6f0bde2bba0fbc1f720e1083610689ed208a081482c49ed8436081c8a1420da0be4524101919a84170834105821303f2431a106c20d207607d4829420d83f6083481449e390be184427547938b5a006c0d484070f2648fa4f0c9791e511b4e369926a93bf1a6c26a49d9864e340a4ebc5670ad219424eac49d09423d3a4e9c53100fe3fb24d4c9a90932125457a49a995de12847a6498b88063b3a4bccead1f090aee4bc82bb1d9925f6281830092f32c3c559477d8ca20e5c3be497380360564a4c805e92df16c41b3495d8c0a09244ae46d38dae1b4c1d0495da8da4ab40f349558032036402e4781837a1e02479c8f30e76255439588f292ab23cc45e82d9802602dc16c48f392ba25bc4aa813911e525be0c388f292c310141e6495b849e357a4acc9fd1bed255e00e8eea929f0e1469d492d803251ea475c30919dd239e0348f5c8ffb225c3fe48d78a8e235a46fc1a51d15234e2a389fa919b013c81a489d8222227216cc2d900a122f649680508c93192402848b5941a0142459c2ab0ae207b2165c54f0595137628884dc914f0ca473d45cd8a221732451c47f27cd1ffe23f8cd88ff315243ff47ef8a221fba358c6b100a11e0e3fc8782913b01bc731485b957204dc62d48058cea50ac4d247f38072317a3c0c03f28d11c5e872819f215917f62fe8717199e06b40d58fda8e2f17f47e99119035e44a22fec5fd0e2e065c0cc8ff88e2f17f47f3819f231517f60ca819d03363fba0d0c1a10bfa3a840ca819d21a1068638b92710342069c88e4717a15a42ac0d690b48bfb06340c985fc8887110c51d8bf109322f62378c1490dc715a40f6440d807227aa02ad4dd138501462068187081a015408280511336103409a889c8c9f2014440883e8c9719041bf871c897b12f4481440d80a223fa02ac055081a01444d040558e6e01522fcc47d0a8e13c427a855526c621d22fac8291349134e6a58852891b151c219943d15fa1c5c41484f10aa9119e297842c881b1034028889d026e23fa206c051081a061c47f440d80a21034466813f13351036028840d0dc6266a206c13911fd0ac62e992b084e304e44e74055935201463c0805500a22472052c6cb014902e61c3887a814b145c387955a80a3061c028405580a2061c02a873d00a1020609e891480c707240b3405580a21cfc0288781114e003c2ba856d0026245448c851700c617d447585d100aa23040409585027a) (q (ReplayFast.packedGroup 6 0x43cc83781ff22c11e96876915b03fe41a23cfd08b210607fc81146f38b3e16e6a5085b928fa012c3cf4619804e00fc04f86f3010918563d28d688abb18542ae86189ae336546b880cb211d48ce8af942320d913561fb84d4a42b33c43cd8a038ec2280a905c0e3242546ee2d98fdc907700f441d50d1806a43427dbcfb72046032c7d6518b833647628c3c0e31f591e7e024879ea2ef167c2c2512f9fbe400c1038faca24744bc8af824924293fce24f89a896272c4c936912296273fcc0c88b1321bd3fce7e2818f1fe5190e2b386428177011405d511d8b5200bc3e982891afd446688c911d23ae063c879509ba2ee482c2038ffca113422484d51778802100c8005089a2ee4224122908aa2ef09441259112a137426c895824722b5447688e9118a25344a48a4d0f31f8a06c486f5129a25206940d39000a2871e0c2a68321178944a68eb81a91fe544760ce819321bd3ede06280d51f6d33be677911d0326067c7e2511da1e640040c89130a23344c485781a7224543c690990f1043241b287dc1f303d921f643e8456a1d30f7c22b4d2b9a5604dc6034643a72a061204fc0272955026e2d886428007026c001809e8833042c20c50d7a72a5162868c01900b9431e06b9070a1771d3c85a4d7181c235c2073c0e7242542d611f9462a16716b42d89130a15b0fdc1ee480d880a2032855c0c1016d19162d8864528d90336066827ea14f006c95187910ec2429a534c1cf14d20a82853c035214b038ca3250a18066033c0594147880e051a82fc1d128fd414e06391c8a08f0484823504580364ebc498503b883a217a406c01d0b1620349f6946685df0bbc2844aef95de275624b89d492ab006434f876112aa025281aceef27da1762815c1f310f9405e2d1822723a53fbe0468fee9b4f008406f843d1b4e027a7f7c0c91d9d3fb606c843d0b1d2bde0f9958293e3023466c803713e12556002895495df2bbc24a8af6811304840444ecf880210f42c5858e95df2c0424d8aee9ce33b3c7384e9b9d362cba7eec46b08613f6e7918f3507923c5a7c7c83d25693dbe2c594668b37166c7ab84911edd2bfe2488afe9ec73e3c31d8f629f1f3e3c31e8e289da73c2c9f88ed29d373a6c5e940ad945202b451b4fd39efe00e47d047a78f4e11927ddc03915fd3e1e87d8f249f0b2eec01c8bc49ef328fc01c8a349eef3ddc01c93889eef2bfc0978bd89dfb294c09d8b3095e70dd452647db9eee2bcc3ed8f449037206c79483731df93dde6478cc506ea31fa579c381071a3b8a40dc381071a3b6a401c131197914760828b2c88c310cc31c847f08c107e638781f910fe1472230c54f1036200c43f8af308c13dd60f98c2104113dce83190df03fe45427b1c6391c3d3d8687a82b9238d3d7678c83c91e493ad687b907303fe4592562cc911912321429e8c8e8ad715ac2fb47cb8d9e21943e58ac4987b18e461e4e059d6a18ec31c8e049d6b3cbc3208e0a904f220496088269cff39fc6f786391bd539fe31d86411cfd3a2e1c58e8a9c6b099475a47a9895a1ea4ab6453d8d9618e471a83e50a7938d6365854f0b9e193c1f28e3487730ee41dd9182903306e434e43f98d964dd440c83f89e9f2bf46564b458036017ca4c89308c8705d45a286429e9717547b24f218c3e08c2787d22f2a3a142277bc37f06ea30da41fc4850b9e20fa77ac73b0e56331245ac521078622d455ac71109d520fe31c867510a62004937883e8c97192c3208ab49c2b14842758ea110be16740ea448d88fa12321b3c19106cd048e09081228a9b0e942a649618b1625826b4c6611de924c600d8e148d7b1b4435e4925808a35a2323c4ad0c8d134e076892488330e1449843838a621062119c38304650ffe24484d2828f067c0a3436b87860ffa004c1130011048e091836a9deb093c92c4eeb809e42ca767c31f06562c9a3d4c5030db64cfa258c6410962192a370c6e10f5114fe1e2853e9d9b4a1ca414ebd822205ec1804ead80a212d410543058dae149418282fe9d171904258944c8dfb19042fc86fc860b0c1419b81e099e738bc6f2816f19e539c662e831d16751f3629887cc9c6f28e41814e21814211ca70bc5dd27da01826fcc10d00ca049a6e3d0dd002928e628487d5147135ee2cc91f293b30f9423d910e904b12144ec42d5a376448c16a91d089e30a9441293830f7613cc27892509a433bd471d4ca38ba619d2158c4850561257e31e895e987b11fc9f44bd18a6201ec5e847ad8ba21eb261dc495091e3d822c3c6cf0b0d2e4e1ab813718f52bf60508e6c944b1c3c1c68c3a93cf127c512415d82ba490a4f2c6cf181927660568b0a8817102c41b8e368a7f11dc02840fb81f63c8457e8ca281f7328c29f8f7317ae2e4c61e8ebd1dee27647bc853f1ee6279c4f2873d1a763dd47388f4b0a2a4b2c92f80fb1eed30f60858ef713b23de473893f70e723dda5ebc13706ad2e4e29f8f7302662f5a4eccca315fa1cb4790453f9946276439f8f208a7b14fc29e4b4380f630f257ec9d902723dca4ecc7371eee0e94082813506ad26064c089d921e6086c81c49d9842e08648374981a0fa443410a92168bfb064c7e9453d8a7a4d3a1fac2ef05da0fd228ec38d1e1d0ac628e8057056106860d085fd004e20e2427c193224515362a682128f6f0094079430d861a0c741848b42861b) (ReplayFast.packedGroup 6 0x151407d40b98e721cb41fd8789059a0cbc19e878f0e7e2afc05c8cc719022cec3a88c6e817331a49dc80b919822cdc720c7511a0d02e6a59870f027a2cc42a380b898d3293452f8a230ea2292a55fd389157e04dc77c8c691a0d2afe6048abf275a4ee428b81331482110c8e28a348f1f18b422b84e90e251e2639f878f0e5a0fec183878918fa330465f8cbd166e30442e8851f0a16310a3c4c3070e5a1e243c78e4107f648c418383a5271239d474ec8dd194d39d625085d1027a2cc459e85470d963d7a720ca5914be290c52e8a5b14a61b2c2e884951d851e3e39f83fb0f1e1e2409b92fc8f1f1cfc39683fb0f1230249dc93890f1e48c2604caab162d2c0646e8b008f1f145c9d994b7026607bc2e88a3c8f1318b41de920687f71cf41de872d0e7e0cc419d833f060e0e9498087890f1e0fec554cc591d1e00e473943fb98120fec625813715510fee72085171cea3a7462f83fb18013a761c281371d3939d646e8e749d3b2ae45588abd1b4b12548e2478f874a0cfc19d83310e7e1e2413e83070f1e341c15280ff1b4a3e7465f8b171aae09dc1c283a322f93696683938d18d232949d18cb49a0f31ac76880391d7d31a69fc8fd295573eec52c478f874a0cfc19d83310e7e1e2418380ff0f1e1024972851715561284888813718d12aae5258acd2196299a3c7c2a51a0e2aac09b8cc71952330c65c870f0d9e0e1c24a85470f1d341e5c986cd25363b4c65b8c0f01f612842e88ec297274a6c1ab4aab963e3fb452e86cf070e36923c4cef9155603fc3c48efb1726341c21c8e9ca6030cec31692078e26184411851c58a8e5022594d1c521da0b0490340b98a2e2cf45988b29271e125c05c52fd825e4baa77ccf0918fa00e477c42d7854a0b5a88dc54701493bee46e8efaa12312ec4974c0998122aea555caab026e3132769cccb17ad1e263c48ada97274a6c5c94c1788f2269220cc70f0d9e10620edc18b03b5302609b8c5c82db062c0b7816d07223b4a0b6d11b02da5234a459145234e093c8484ae598122b9460b52fb88e211cc1f78396a5f301d407880f9095e52c25bdccc118b232f46218b7b197d4bd665e8c6b07f2310a849d09317f52dee31d8b7aa5df113411852eb97e62cdc01c8bd883d3060c2b981e88f4f1e9c60852e598de04dc56552e195320e5452552df967a04dc5204bdb91ba2f6a734ca4b00722b0a2eace691a063a4c2e98e6a83b717540ed52d7989a30cc6d58c5ea4a34acc8d7d26317a11f463e88e609a0b18ec93f4b3f967e2192439c8731a0a3c6275dd2cf0936174c75d51438aaa44448a188289c6b2a6c54c8e351549450e9378fec9e43196c8d74b9b95562af455c8dab152d2dbe24d85cf1ebd190642f8f20891b2dbc5cd8b990c8212327f6cb1f15b64b8c565478588fe1e12579caf324a1381632c8e0496f70c945bd41478cc2051a379c1b90de53e2e0c5914293e3100c7f646e7818e27c218cc50f0dcd02ae05583188b37166c7c54ff381823fca8c0c019230120360d7880c9d67010c05f433382223aca04fc1b7013d0c16199830489e30d7c27849ed81b227b2107c19f041d06860c581a090af067c42b52d3844e2e026e0c35f1b81175e0cc85d692df06444b74e35862e0fea2a0c26b0a8111b6244849517ce11b45ef43f987220fe259fcb3f1c690c462478ade84db09b418852cd8262329295ac13925694af62458f1ea57704fc0998c92a4db0dd49364cd7820a27f2196c32d19ad4ae60988c7ca56b04fc5954a839506307a958c50d28e54abe09b889e900b122431e8804a55b127424b8f10a55304bc56f52a382762942939c13b17a5461e09a8b30a2d73c9c77281f91e711ace35992a2a19717440f74ef791d62b6a020c3811ded00f601e804124e52dee28f86cb22d61ad45bd431186220ed2562cac519250bf628d82fca1272cf401c8bde9c7f2ac401c8a4886330c6471f505b9a5e041460350258a5a36b27f8cc91064a313a158c5d31fe20ac228ec51d17893a2e3878e8a9f4b3e9486590929f4b038406880db1f493fae8c38f469c1f15a4a084e059c0a383a7f3cfe701b603847d74fb99fd63ebc0628fb89fd7035406590249fcf416c06a8fea9f573f9c06d80e11f5543ae8758aea90e31c3c43852a39fc651ac7585297a4a22bb2938caeb06ae1ad4556526d871a0e2c61c5251a4a2293a80fcc8b071a3b7a7f1cfe3203d415e5d3838d16593f9e7f380d520ad1d5624f85cf00a61d5496443fb8e1e0e1c1fd437b8a360dea80fd01f18c549ae1b883b4a4b304c46404af387022bca91bc131246d2e2e09d8b88945728ac524813b164d28ae098813514550bae1758b8b16710bae098813514790ba617582e8971704c409d8a5a8f530dd45c543d587aa1ea2928c38d159d48de09d8a5ea423043ca28520981a6037c7d2502181b240828c3cc9300723ca27c2cf851659426ea578e0c9ef33de45114bfd8ec24292536ca6d17fa29c27efd29702e917ce2cc87490b6617cc50642efa1363f7a176c2ed05dd348e09f8d22a2b743dc841824f217d36be6d78fac92c300744b0508f836e03c2240c481092e3cb2823d04701ba461a7c5cf591eca3dec23d8f8aa02340443ae5047a0da03547ff4fdfa4223ffc20292088b37510c2cd4daf9fbe07fc7e24d95804e1f4a08dd04702364e540208dae9ad3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e423480be850b126c337425993aa2bbc57a8aff1629087639c8259062e087439f8cbe843b0c5c12c873d043a09ae39f8cbc843b1cfc12c8285062e0b7405c873d166e0cbc3968cc1188607ec63e86cb04d618ec4f393750e1e326c4408821065a29dc10e8cc1166e147c62c8b7b064a32d48c7942f0772148c32a82bf07d2564c8bc432d8a3e0cb2197c2dd166e0cbc74a8a76865f147c39e872d25ea330216ec73f05ba1cb407f8cc1188607ec22189e7194a326c24c937b0f5a304216ec0b905ba29dc396873f19820db448989151886279c197901885bb1cfc635872d19820b7462143918d96145c7af853b09c90c5e14282590e7a0fe418b8c4719860e44414926f1b5632021c8c4a1027a269459d80ff19710c5e2a9873d074a1b2c18b8e9d188a31fc316878f1b66115465b888508f23c1218bc39107f629dc1b68d97062e04f421d878f16690fee6cb84a10f5a04f41c58b2a87231284365851701fe110c1fd845314ee0db455f839088a7128428b8555105e216436585d11ebe4dcc1918c3288771b2c28b8b251662151c55f43f9850a096439e932709421cb416c94b30e5a247c05c80ff1976110c4d28cab1056177c71c88a919410e46a048c36862f18ec3658517094215144d28abf105e0db442c915914ed0a1612c8285062e096439e8a5d14b6291c28b8a4d1b562214418942110ca294a18bc72d04b2297a142c73f14b1096639c873d04b20a1409b8391062e1cfc7ce43918e7e389a18bc72d04b20a1418b813707221cfc9c443918c7609ac1ca80a30aa21cfc07f8f091f2a110c6d5870f1efa21fc44188850932152443685df10b21e1c339812d087613cc26f4317826e1cfc7d0428584b21cb439e8aa5163e2c6c56d8dab110a20c4142873f162d0a1639e8b1b026628fc07f835708861434a108b0284b30964396873d05b20c5c1c883f908a61cfc9db42598e5a1cf416c831707220fe422982590e7e337a12cc72d0e7a0b6418b839107f2114c365839526ea1cfc44187ab04b207747bb862d045a08bc38982850c21114e01c873d074a1cfc07f957508862e7c2298e1a888718b422184a98e2615e40f844538e7e1b2c01c80b913ce4dd444187ab04b207742218f4d13d222a2221c0fd0c5a115c116822f0e261694a6d43f9862e00e439e872d05b20fe4396873f17190fe605c873f01fa03fc7bf8a1707f10e4618b873d08860e4439f8b1488871cfc55043918e5a0c5c22183910d960e5439f9375181228ec43f862d0f1e115c28f85df0e260d5c1e386ab09c5110e05c873d05b21cfc07e80ff181222bc1fcc62d08ae1c4c00a90dd15090e46396873f16310c5e09b872d0e7a0e4436583170266154c5148443147a0e549ba862d0f1e21fc44283570bbe20c4229431787221b2c28b8553062e02e439e872d05b20e9407f83570a8a0fe45808ad90c5a553423c845487f31514365851707f22a6caa68479092a226454f43f98a8a1b2c28b8553072a18ec9ba927f10fe220444184790936177c410885907f212a444c89a889534dec86e889120310fe624a85450a2e09942e88bb70dd21ad455843918e5a02e439e8b1d05b204cca5b80fd01fe0d5c2a28b9d15f24b3c41585df1c720e44582821d0c5a12a487443918e7a2c7457c849b19b62af218bc73f07220c5c1fc872d1da23e8408583931e124b8c4428787025a028c71343178e7e1cb405c831707222a64683862d0f1e1c4c22b8ec91d3e1aac1e385112ab224fc2714391826e0fe218bc3f901721cf41d28317026e2e7c5078a110c5a1c4c22b8995005a371c9db431787f204dc05c872d15320e4c39e82d907460efc53b8285025e0e442e8831723c617ec7e788a89533285c50c8fd30c5a1c4c22b8995005a005486e8b8c87f31cfc396873d074a0fe458a8b1b1602145c316878f08aa0d5c55c84790a8a450a1fcc3f915961cb458f8aa507462cfc55d43f98e5a0fe49d68ac715322b3428b863b25c21c74442883128422b0c432c62d0f1e115460b835687f31cb41fc8b1915562a84316878f10ca1c4c22b835710fe1aac1e385110bbe138a1fcc72d0a2e2e4c74a8a7707f238d25c9c13325be03fc5c98abc96032c0458d49d593aa2e9261ac52d0f1240625dbc4df078e115c228860d08f219ca5d2cff31eca124c7bd4b9f91ba3dea5ceca41117622a23f9c7f31cf12cfe3e58a76957f12846824a77817229da4f9d12723de067c7fb493384fa0aea3c4c06b2511123671d8c59071e37b21c8cb7917e22e7c16ec31702de21941c883f905ba22021c1c3910c762cfa19ec3830bf50cbe86e8c9a81731ce455f832f01720b343c781010e7e0cec19e828b27561cf41d2872d0b0e1e24388848d12651e26389858702024eac93b8229091b071c078848d01f1161e77c92eb1c82258a246c479091a04cc3c485870ea2319c61a911b18dd161e47f8c3718c231dc959858718f11e2628c8cc718e231246418cab173a4e2c6689248891b11e40508789002a4acc0218047099607943648ba513e612345ee8bf71f262f92246c9f30a2e2f6c5d6870f281212342a387c916612eb65d58f9317592e965fd8b3d174a1f245db4abf81722afc388861112652afe05c828b0e2618a40b393cc92c73f4c660478992c62302221c443148228d4517911b147d1a8e351850881731cf405c43fb8a8e) (ReplayFast.packedGroup 6 0x4dec3e38d3b077e07bc94281ef087248aa1fdc739077e07bc09983fb077e07bc5aa8b5909bf556443f85df0bcd110e22183be87f7137c1dfc1ef0a1a15141df8a4507f630b425085551056177c2718739185d0fee16b837918461d0c61783bf07f620ac2ef84e383de179c60d43fb948a23b447781ef134a04f424b848b164630946138331021e14c47809262877f0efc43f88850bbe20c40f789a50a1a151439e8c2d2842122461284e3184d0efe39e8c2d183e36ac60c42d7877e0b5c1fd873d08110fee0f7850d0a8a135c2a586cf07f61cf46d092e3070e2214a04845d18590fee1bc81ef0a1a15142798555105249bc9718da1052e0fea279c37908f21cf46dd8da11b920fa461684838d9e13ca1fdc1ef1b36307c099893d16b10b5e0f78a8303de151428683fb0d9e0e1ca0483bf05ae122c2a584d725c62214522845d8f0e042c096845d0ee90b5e2418a9105ae2a2a279c10b14490b5e1bc8a8725c62204960838714fa13cc3e687c714fe0c2c0b782d6890707bc09b873d18590efe0f7853b077e14ec1bc8d8d183a36240f7850d0a8a120ca6085870aaa553441484f90efe352c09695531b1d161e03d8939126e07bc23c848901e64d546c7453b8a7607bc6bc929b0e72368a29dc6cf06f207bc286854525c60e1c43f88852812177c3c3847909421254244853b0b0e01444a08c2702663bcc5b080a1259603ca2c3c1ef0a1a151426d84e31b6a30940998ef316be028407e91ae8a774b8c442878715122a2c543926301423bcc52244f3944e1d4453f44e387ae4ada1fdc1ef077f2a0409b8c1c86f30efc0f7854506f24b3c414926f0e72368c6d58d74877f07bc2a28379259e20bc42c86e50d962dbc18384e3077e0974437863b07f5138e0f7854506f24b3c36586e5105249bc1b6937507f5137e9e281ee89072d5c0f743798e7a0de2236c0a518310de61bc87391bb9110e09981ee86f307bc2a983a511ba3714616928307ee136c0f78d85222212742418a91187e37220f7c37908da30aca5181150e7237646c1846d1856528c08a8443151e00e46e18d9f16ca147c4a1873d0e5a375c6ed81ef025217446dc87c705220c5a236cc2b1b06110c5478943128a03fc21a846d1bb200e40828dc32596367c5578ccb1bae364c69d872d1b7204a46ed446d88862a3c4a1894508da4b2c92f446d9b26360c6cf873904fa04541cc8dc08887110c23681148887110c9408b64888730ac39c8dd91b06367c26f8d9301fe1cb421a8ddb071a4cd4365888110424b6419187c726f636e42218d6289bf367c3e480a31ac511b609a8c2a88d3438416491e888a7063c898444393ce1cf46eb443b871a21c499a4435886a0de46e74435985210d46e987391d3110d65eb81051b3a04cc5b18d810e5a3754500933511024b0439e924f1ba236440948d3b1b6d0d6e12e835b06b90fee5a98d608773012c17643a38cc21974886913f032240721c8c391235646c432e91b287230e44333866123690e4679091ac86bb197c332866b24790d6e331866d24750ab67758b4d055a3f2a17cd0292092069c82842f384c218ec0ef8dab07162dd2145c10f1d9a041a13dc259218508762cf929081731cf405c4107821e2c2205cc7390e7e0bcc10e828b017209ec462872d077e4eac1b683b912c63be43878aa90b0e0fec49792f9095e0054998810300d248bc77486c905f2111c38c81d9126a1c4c43f88810b8a077435587cf10420d6c1ae82b70dd6041c65f427b8e7e09ea179c39107460bcc39c93c287470e4410e828b01720e8c28b82f30aa610d436583bf06da23141dc93ab07f64be4497863f2662040c23c84af03ca39fc17c84471dd249fc2e387130a8e17143558e4719f6314a21ac72d27bd0e8e396821d051602e487343918aa609ea197c8f511ee0052179c553043a0a2c05c88c50e721cb41df93ab06da09ec17983a307720cbc1fd892f25f218fc257801502064cc40f280690d9203c40508391026632c46618f9319510e46192839087f74eac774807301f24f8c265816108690e4605c821d05160efc1b693ab125e4be431f847902064cc40f2839105f217142e38ee8865f087414580b9074a231439c83bf0aa609ec17983b906da4eac1fc832f176a2f745be870f0a8e36ac4c8888517ca20c4a1092cf0dde2f4c4739536865f0e942a980b9043a0a2c39c827b0e5a0efc17983a307720fe41b686cb0a2e0fec1978b2b1b4a2cc2197c3a501720874145873904f60ee41fc93ab118a10ec774832f00e60404925443b8d9602e410e828b077e0db49d5892f25f212bc00a810300d2159477480f105f202842e38bad0b8a07ba1fdc4db0d6a444408185b7092a4be45e443f997b62fda197cbcd02522eba179c55304f6087414580b9077e4eac3968739118a0e8c17985190266331c6628c49077232ac2a3849528424d244148cbb10020404a9b83f91dd20cbca0743f980d2239c0788afd19650ee69d583170c5a1e3c22b884127c90bce9d58b3d17f62fe45bf851708da44445f781010f1e2f7ca108829100221545f384351dd109ee10e828b275602e439c88c501fe406413d92cb088603c417980f884cb0994651432f814231244908cc519424acc24d92cf196620a44008b0a820f389c5f98f9d1efa3e34083932a862f225c84842dd87864adc02840bf81e2)) (q (ReplayFast.packedGroup 6 0x25dc18b829119fe09cc6f681eb24f21234763816f076e44520c3cd7718b1020604080551d1e1cb474880b9022a0fdc02a80ff01fa34cc6108e7d05ea097441f40a7842a4312040caa900ab1cec395852d0e6e1cfc2ac84b308f2513c07f80810106029c02a86390a7a39dc5648e88814f316c0828e9281071fcc74b4081a4fa31440828e6a80ab39bc740803918a9014600790188027076468981d2801f014439e856d001e014405c8d7f002652a408a857b00aa0b74462862f077a080202ac0830aa6020402a40518106014402a80ff2925020e0288083122a061c4e1408380a2029c02a88b50e7e451a028c189010604ec098805500a224548ce888e8313020c02a80ff11b622d40c44083874a015407f83c30105029e02a80a70416285439f89cf01fe1332105c055014e03fc116408181fe020202ac20b00aa154c1388237014e014414989cf114200e409789b711a2129c31942938416015411b81350aa6029c02888b90072229425381310c66222a105c2710416029c0078013123a240c48888ff124225d4288888110420de4197405584e208dc21a8271046e015411b83fa84e308dc10582710526029c2bf856d0d8e003c2b680b902d2004c2bf83bd1ada061c1974271801e02e408a856d1afe0bd211bc00f0af615b416e823701721cf4462862f059a110a11bc20b014e08dc45e8746846f003c2bd856d1d5a07c433d8687046e0b6408a420b8e561cb40538051001e004c39483c505ba082c138891d12062464488890b027e23045e8890702320cba138c0a7020a09c21e2c72b0e5a003c00983fb00aa42e21e1c3c3020a12f21e1c0a7045b537c48e420b814e285420689148313029c46a88e300722302053c189014e15ec2ba87270ca106260c483c5041603b429f4189845a06241e280a705ba15ec2b6862f078651041fe81f104521c9c1cf84f32a1906261e280a705ba0f0ca2083fd0312272c4e189b7133626fc24a89a5105249bc4798dab1f0508b6231822d0af607c2236c46d07620ecc8ec44f38ada059c1a08d1688c7003c00994a908c511b68cd83af23190ff605383c505ba15ec2b680b90c5e003c1fe8291088705a422143fd814e0f1416e857b0ada02e431781ed08d9062605383c50e6222f2053c7410312029c39e91db1385062605381890e86270a0c4c189014e01441e288f30c9212d41e182dd07fa538c07f8743074226244db94cf091e487c1c7890287fb029c39e88d08313029c1e285ed0e8626ca053c3c50bda029c4ee8139120d029e1e28649014e286409c8920814f24341d283c511e60dfc0c483fd05ba029a1fec3a5121a0f14479837f03121454756863111a6123c09c927f11821b3ca7188fa877f1454a0f41898a9e01441e288f31d5a18c432484b5078615d400988db122a538c07f82dd09e6263c1df8189074227fc4f5810b0e3e135c1e4850f110a44dc90f877502de0ff4495900689e71c3c4d044a38802402a040d141111e0204460446d8172118e08a800f0ada0b666bf820085270a4c16c4435911e10d448143c580a215ec1e28575002602dc35881f108ee1c9c32886890cfa07da221c57b03da08ba0fbc1f7045a04521fdc3fb111e10d60a0891487f7118c4dd43bf931e1b3c50c422f845e2c4408a42d785ae30dc6ff83811bf50b5e16b837d29110b5e641837f18e507be1b98371189104561df81ef022a04dc16b8a9502720fea08ac1ef077e29140a0811505ae1cb461843bf877e11b421a8727088510d61df846d0e5a0efc0f78115020a52921dfc1ef0946045409c82d7186213cc0f784a3022a04e41df850b183d0efe07f8435077e07bc2f385df10d21ad42518115027201ec03c8c2310ee1f1a285c4a3022a0efc1af80ff086a07bc2f388170fca444423c831f027203e412e926b183113ce3938c2e894703fc21a872d09460efc16b86b50e723782251c73d05ae128c3968ddf129207bc07f84350a8a03f473085df1056269496784891b7e49446e644a3830e23ba236c2d716d607ba221d3c703dd0efe16b8d87077e0fee3968114877f128c0f742d787f607bc1df8133183e13cc6178443022a1cf461682d7184a151c24a846c85af07bc1df8133183e13cc61782d7086a306c1928443022a1cf447685190ffa4a342858c1887f707bc1df813d026629121dfc3fb077e2da4279c4430e7204521dfc3fb088604540f783bf026e289c2798b5f16b20b5c21a88c30ffa2d742a9873d247204a45b344f387f62d640f783fb077e110c08a873d16ce12542a3838d09c61ce45b444e38a2e2592221c1ef027e04e41df43fb85ae03fc21a43bf85ae10d407f8b2285af0b5c08a844307f60efc0f7850d185e25d4440882106f2306a221c3bf183d0fee1df8c1f05ae04540f7813f077e2c8c16b811503de05041df853311de23b460d8a4507f6307419c8eca87f70b5c08a835f0e1e0efc9218309054a08cc60c43bf85ae045409c81ee86f31b2c96d42d786f20fec6be83fb077e0de40f782d7026e2a1a16bc3fb06f20b5c2218b5c85af0fec16b837909e636f4271925e89e70fec1df837903de137c6cd44e386f20fec39e8dbb03de01e43e384390e7236f21fdc3bf05ae07bc1fd937b1a761f1c271874309e604dc4098a9289e70b5c1fd8d3b077e4a140f744e385ae0fec69d83bf03de3b141fd82d70e72) (q (ReplayFast.packedGroup 6 0x3f44862433d865e03bc319832f01de115419e4245848a174c2e88f66867b02e408a832f01de0cf410b8b1101d201ec39e859b0e5a4bea10bc21721e10cf619780b9119109167a58f9c842f091410b821b206d0cbe0c580b902ca02e417a8114864332d401c8f94830f1bc40c3430b86160c8c7574317a68e08ba186c30d06160c6c1908b9685ff0fdc2fb42c5a4da349c64942c399c211a416282c322050b7640a8f171e5a121479e42db8f06153469742d992d6359457342cd8a661c22163c1331d1d0a962de8a0c85274ee41b1828da76a4eccab08b2684df432410a9054848b442410a907a845b101442b4011837e16e2006c1f5001a0044480415d8c460452008c00d03ea09bc00889cd12d2057411689bd01fe0912116c999045a261c152814b02a20a3439389d1073a1c3c20c90d906b20b1c3e8428d930e042c4cc822d054a053c0a581510e4e27441ce86cf284a0b0c16487c505b509be00681f51202057400681f50022273474282458266233a116c38d0e4e2742008c1f5001a24040ae8105255d0036006813f02b9003600687350022246c0068729048a0c7c00888fd117e247c36589751102208496c822c848b09140ae422d81fe243a008c13902b90036116800d02ba0914008835f027204fc48f8917117e0a3444387e505260c2418f826e85270ed49df825d27560452146d33525c609be48d8e8511f100461b98375123d0036146815d03ea0034008813f117d0046082813102822222006c0ff045a1c9c0ae828d001a04e448b400d801a23d40fa826e801b16042b786c702ba0d7c09c800d02a2004448786b50526512415291ca85271ad41af831f027223c41348371114e1f0409f88e90b9e22fc9bd8904851b1c9c0ae81391235091609c88f4845b057409c88fc82bb08b4122815d1426244c6bb8135115d0576393815c848b07d44e0822d8e5605760fa828d02ba08b4122829312d10ade349822e85272664480800d12a60e7c149864d24fa04144da89af139a3a2c2958e3313710a4e4a98901029e052c0a681510022227c05b80a32112421415e9094851b08ac0ae822d048a0974146829311fa09c439b891a8527057439d813102ba1cdc1468245045a0574115825d052618cc470827111950a4e146815d048a08b4115825d001a04d414984b30c9a35dc50d89a713de23844fc80ff03f22812149c8b704e2226a146c15d03ea23d439b897f04df0414137427186be0c7c9748974848b09144cb81f513a2260c0a889ab073a3702122c1f5123e274409888e51d0a287c0828135117508b60fa822d13a226ac1b9891e845b07d411689990716254a116c37f06ea25420aec1f51382285c122897703ea27041168a1704560974146829304e205741da427192ee07d44e0822b04ba285c138829386be267a138c28d045a0ed43ee926f04e10a36387899e84e34ccc5098d4511b204c4489422d861208b44c642458702244a116c31f063a284c74288d88457053c0a593ab274a0452100c22b040204520fac1f5077602e408a814f02964e920fac73d0e5a08b405c8115029607d41228271040607f414682b705ea0ef4817428d817204540a7814b02a240b2138c9a3135615f40a7814b0aee054432889510c76432415e914e848b053c4d1872d135615f42bb865112a2091431d9164848b268c4d5857d029a15dc32889510c764814122913483eb02e408a814f029605440fa902d04e208b405c811506c6052c1aa83bd19c109c611680b9022a0d8c0a7814b02a2453485f82b9077a45420fac22d017204541b1814f0296054410081f5229a42fc160871122cd07d60a7814b04e20d5486781f521d909c60a5815122f508b61168081118e1cfc4bb813311e908b644a88f5026e1cfc4bb416d98b6077c1388e5b045a2e4409a816d157108b6116827183be1cfc746426d83be1cac7464237821a1bd43818f51024d08b60988e5a8417159ca0b41df83be396c09c8c5a83bf077c5c8813318b5077e040885a83b3003c0a78014830f1ccc0fb4081810202e408a80fd06764a9c1de82f4810302e408a818701020a447ba40818172045407e8739010206240c3873d02ca17ec2ea898083a71e643894189801e21420c3c00f030e0a4412e80b9022a3f4407e9583010203fc39c873d00aa1cb41dd92cb2032141c9ad90dd067a17540c485731bc64a3c699902d069e074a0c4d5830c1a062413e928f060636a41558a0b08f20a34ab881d303b237bc6f98deb18660ffc33b41d983be45a48ba82572119074e7278e45189a37946fa8e4883130bfc8168183069e33cc88b4187817204547e880fd2b064e92040c7390e7a01544bd872d130625344bf86cb0a2e23d42bb80b9022a0e54130863b26ea220c4428859106221bca10896d12e214c403d89230976503422a8505085e0a44a4a4055801e01544bb80810a6605b419f8eca82db0204393853302da043ca29833912460e7c36b82ff250e1e6494787350ad61c220b6c00f00aa03f44bb80810e4e3164299839d030e0454965935b17063b0467f83071d2238ec3678e4d0e1e39646f6826302da332414792c11d1a220494f418780aa396404087271c763934748836113ca37b20b7c361219a09b2040c0551d1e0204746873d020a3162040c0551d1e061c72c80811cce2aa40078d3b1c7601ec29880b9022a) (ReplayFast.packedGroup 6 0x3f4083801303ea02e414e817b0029098e39c823384660f9457484a7020a098c7a144a78466323a1f2c3e5060604dc0ef43e584663d142a987370c6614b40ef83791e8611e407f8f871e6e18dc25b85111e5e3c641f287db1dc64cd443f88830bbe201ca5a816d0a725522119c2330aa6129c1bc46498da21b54320c2f90e2508ce31682328c5f37e4028462d82720c0a241cf2511ba3d0a18bc7f107c6120a08ad2c3022907ce0f98316831307cc0c442f583e60bd2315d3e3022918a69778114817302e408a46258c8204522f9c1f30be5188e0f986e28c3b07cca4e45ed83e61e822f5d45f022917860f98b068817102c08a45cb83e6378a2e4d2d30229171e0f986788b6f1df408a45a583e622ca0b2c1f302c9161e0f986ac8b0707cc9ab458183e61d222bfc1f323a515f60f986ba8af707cc76b45779a8604522bac1f3267515be0f992dc87b30f6408a444983e611222b6c1f31fa115ae0f98da88acb07cc2f543c3878604522aac1f32a45154691a81148a9f07cca4f454d83e652a22a1c1f3268d14fe0f9937e8a774fbc08a450f83e62122285c1f3254913ce0f987e685f30be408a44f18c3a0452113c227022905860b0811489bb07cc6bf4225844a0452110c2210229088e1118114829307cc0a4416983e605a214cc1f305310a6e0f9829a853b07cc14e429f83e60a7a147c28f02290a261448114899b189408a42318462045225ec62b022912c6314811482c7058c08a4229845204520f5c1f303d50a1e1438114894f04d40ef448d91620452245c62d02290de6181873706f111a61ff847286f3118c2348ae9163a2c6c56c89751102208424580ff06ae14441bc816c89172ba451e813114b511a6181846324fa356c2348f431f463dac7c0854f19863c34387813117ee18cc07f84b31f323e4426b8549103911a608281df1ab649f459c8ef5193a323c65386cb08d232dc8ce8caf09623112234c6cb0656356c653927d193a259c0b644638e7e0c0a204c0b9022a062417a430382da0c0c05c81151e0e0d8c3968f9f0e723e743658c0d1c490c0e65e83031f3e10243938f9c8813118c79e43039e7a0c0c4018bf086073c1c1818409197a3cf4475816c860705b438a8cbd073e3cf4783835f021e0e0438a8ed90e8e0ce41818ce123a20c6c6aa81b718d9118e09a8d77162909b64e3811484c71cdc39c81df1e7a557439c87371e7a03fc79b85450a1a135c3938f45001a077c13684090726098c771426d801a09ae19e925e84c7154436792e32a9a221423c845d00a2500479741df84c6323c1358263191e1cb439c8cc51986004c52d80ff196e077c2a286cb0d6a470488884dd064611e424e848b0b8a304c64e89d3195d098e63f82330e5632f448b826314b603fc65b85450e4e330c28b826d063e0d7c35a84f1270613848888e0108120a8c2ef84790d9221a437585c5067a01443f68757066a3af2131c2330e56050465e4233998a08cc131837f8dae048c92f4263846605b4661831f188a0dfc38a83a518fe0e7c1af827123a2098c19a8c1284673114204816d06121b3c63f90ff1b660d7c119445388321c22223c1f31841061e0f981868887526c0af400f801e473221ac00f18690f5600783d48833003c95f440d801e2e0a1ffc00f25650ff6007892e87f7003c2f04073801e01ca1e2c00f0ac90f0e0078446872b003cab3438b801e4d6a1aac00f26610d3e0079536867b003c965433b801e1b62197c00f24a90be6007925283db003c2c14015801e00520c4c44910f9055605c8115077a4e92040c5df1c7101c69768bd30ba62d3a009c01300e20cec148872d21cd004e038833b052201e405c80131eda05ec0284071801e00348e1808100e21192040c08102aa003407f80710e7e03f40f68d3b0312342c68683070d6a1514781872d1a2107b6396873f03da03fc39e80710172045417c8d4f1a9a34dc2a18d5319d2126c2e442f98e7e01c40f6873d05f235546ae84df1a390be639f807103da0be469c8d3d09be345217cc73f00e207b417c8d590252346a17cc49b222107b60aa80ff0e7a01c439f8c0f1826304460185450d6a34ec3968ae482ab1cfc0f6807102aa30420f6c07101fe055439f8d4d1996346a0aad29b01fe01c40aa872d1aa5055603880b9022a03fc1878c0f129e03fc038929b1a3101c639c832f077a0be4038818b017204540b281ed2292055419e91d7034a400219ec0b90316059439e833d0ba90be60f682f9065e1cf40c580b9022a0d3c1de833d0baa0d8c0edc1db1de2174c786433d80e234eca148e130976027419e434f83160cfe05c816483db1cf40c585fb1a76172c19780b90d76045419f81ed16210cfe19783bd01721aec388833d9266020217cc32f031602e408a83bd02ca260417c8203042a184c862407182420cbc074807100f603bc39e818b01720eec19e9017067e0d546f1873929060d3a1aac00f0e7a0cbc077807b00e203a419e833f202e0eec0328739069e053466a434f817204541a7838b042a0d521c5c18b072a067483f838b21610e560c590e121020e2e095875686ab069c0c9903e869f0d3c0d3884e869f42bc0ce90de867f405c19f80ff14150be6837903903fa184c17c433f831602e46f187390f72520c1a7833f2072419c0c79042869f475c22990f2867f02e408a8203042a)))) (q (q (ReplayFast.packedGroup 6 0x20fa145c83b002909ee33f829e84bf56bc214850512f9080e1c7820307b1091612f90c1042a0912137c6d900260b8405c425f8f4a080c122c7a5209a07f481941fb9d6a09bc10181fd2079041e7e681fd1fc901c612f826115d1004e39c8107052e0ef405c833100260a4439f86db0dc61c440068071048a01a49ca87fd03f509160068015234a00940fdc56b1ada33342aa81fa80e33e2405380710ead07ee053912903f6069c0fe83d883f707ec101838f03623e9a0fdc3d903623f02038c64d00e204cca1982451aad041e39f8331017209ec1dd81070dce0ef439c872d0e221bc40068463271207ec006846308f211441e9810282ff01442998788820f1cf405c83310dce0a741dd83bd0e221ba41de86e70e22003413d872d0e7202e419886f50c1a1cf414e83bb051a07d402881070f1201ac499827d09fe0a2c354832f02fe4dc427d885301421dfc9378b9b25ae04dc096810b1c750a3605c938903f7040ca9d8025051a0a4c7db82c306ae44440fd46f584f611e43788d5114151bc61de83bb066202e439e829d0dce1c44374c00d01fe0d3c14682bb1266197c66e427b8dce1cf419880b90dd215b413d438f871e418a374c3bd06621cf43738711017215ac6b6856508c60a3213dc9df04f51b9e19880b90dc707ac11746e1880e100c83c453f8a7e1c4a36dc1eb0171118e07e84628db315b405c46d5a3b2067489944fb89fa14040264463a1ba005222ed217200606c48ec440ba0f6080c8b84409804a00521c8c39120a2086c8b94391840a080c83e40a79ad2029c101839087b342f4824821522a10e460fe9038856f0adc352438fa09207f481740a7814e4142145c3fb09f631341c78e2e830f061c17a416f8e7a1cec0b7828b1cb10d7601c8e5c85170a2c06083d885171cf40b7828b0e763962145c16f0e7a313c20581051cba0e4439e816f06ba395c286828a86bb05bc39e80ff06b90a2e39e816f1c861c541cf8c4f0816041472e84d70a8a04cc5c28409051639547188385870a152c36792e32a9a1174442440b82de1cf455643d98aa63d520b7c16f0e7653f20b7c72902de0a541ec8e190816118c62e81391d1d118e39483d902de0a542058e1908c6542407f86d51aee316462b85451012138a231cc5f1aee3a5a205c3a506820e7ca8643d98e76191c09f8139164d05be39d816f02721b64231416f8db21b543948c5f18022c9c39d950901fe316462b816f08160f64629931718a105be006816f18961b6c1358c5c8db72f8c99a46d9827e04c439d8c588dab313439d81391c99191e5c7813118b10fee1fd8a970c8e2db40098de718661b5409c8dec8dab191c5b683fb152e154c02a46478daa37b4323873f1bcd191e0988c3287f70fec05c86d887f70fec3238dec87f70fec36cc6d91bcd0fee619855307f637a43a280391be10fee6f283fb1bda1cec39f81eb0182379c14f836103ee1a9457b80270db50fee0f583fb05c11b6ea9d8d7087f70fec0f580c1053e1a4414f822f223a15ec22c46d9826a30ca36ac3fb027e379a323c3fb1bce04e461943fb986604dc0998a9700262db21eac6470a4655b437086db07aa0feca654453801a114a0b7c36f02dd1b460e0833e815b272405646c79ea61a92107c01d041d11ee23d87f884e30dd413846bb847a1b9a341c68323751a969d282288c330b949c3415182a21a940f6411b8242046a1fec22b07f90ac624282b08be719fc2f9417d82fa18622f5c0d912a90ca605c85ea84630ca43bc4209841208c2358c35106a645f2356c1931fad182630484548d4f4e94348822e85c307dc22493a4828b49a44e48b2481a710042038fe103fa3f22003c2e1000e0514069435b86b638b2069c0d31f691a4e0b0823086b7312401c897885c30d6c17042db968233d40988c0084270b6c1094689806a1f6454641458d1229ec0034093828a1e7440f879b0ec216bc01a858b080a255c2ec809300b91a2653d92088cfb043c19c86d70a6638da33dc6d705990b6e7c582da8cf31d9c8c0409981ba0262339c3f7010d0f2e20080210b160f2a337c1e1024a0d321e5c43d079519ae08e81250fa9132e200858b1b4d034e06980c91f510d6e067835a85c32fac072902083d30b840f443ff89960ffc078465f8d4e4a3a188cf9b092e0c4232ec65d15ce1264181465d892e1254574465186061dec792464d8606055609981548c5b340479145f5966a04fc65a453986120c7c63744a7a56a31f2190c32101f50dae03d8533095e0fa45a184290e0e0daa231c055171d10260998b850a1a135c72f854b096a379c1cf828b1c621b3c6d983178d9e042c18b8880851714cc19c925f28a60a2a1fcc4891a9617d21f2c0ff06ad0e463978e5e86bb2e140998c4e86b729ec5f580c320b90cc622380b884c70e441ad866906b9083e2c58405041d08ce59c815582aa2fe4396823317ee1cac66b423382aa2fe43968bc30e6e18b20aac15517862ce438a82630aa608ca131c155178618b459c41558e72055459c4233826a0de20aac71504662f0c231815502d908ce5fb83a5026a041451e415583ea05540998139178505561d281f50e7205542a9813307f1055605c855303ea10240c481eb02aa0eec588813327921c445d9838d058507d60b6823301fe077c131801308c604dc58e8b1b06ae137c56c41078662) (ReplayFast.packedGroup 6 0x20e39b808301fe0af407e81150e2615e40f881f7045e0a1cabb4115a4ee020c15e927d0342047429687370e7612c4423871101fa154c02a92c501fe1cac31984b303ea11e408a8227060e20e45ca83a10caa219c13e8235045209a47f5835d158908a68c982bf22f9045604182bd001a01442a980550342048439d872b0c6612cc0fa8737045204540768345061e0e7c2db866f05a20b8482d8cd3071e0d7c60281051a3d0e3e8768ffb22564814900858d12dd0b861cf82e119de267416b835f1c090af62968083258a49f407f873b0e5618cc25981a10e6e154c090800d00aa014422382f501da0c3c15e856d1b16029c164833507ea1d643ab803908ca076c1b18cee85930e741d942bd8e2608bc2bc90fa8107020c15e8277888e0bd2041c2bd034214b439d86330e56020c13b80fd023a003400a838f09da0e7213bd2f10916115c389820909d22102041c2bd0c6609dc04186290916115a041c72b01061acc087800d0a5a1cec31982c9078603f4028838f0a110b2613b82bd041109de041800d01fe1cec319802b04ee01441c782c9060f00ac0d0872b10720cd435942c98a5a068407f811d0e6e0c1c3894083834214b439d87370c660ebc0a5802b01fe047402882c904ee0e3c04183078d464f5213bd2f10916210422b4083829601440d080ff143a00ac0b582bd060e1cac296873b03ea1cdc319855310660e3c2168083066a06d4a8a8e6304fa09dc8c990d322fa46a4a1a82bf077109de1dd86ae810700ac15e872b0e7607d439b85531072020c13b81d3232645f415f91a885930af40d080ff143a1cac7f3831084ef09dc16443af857a0ebc10443bb84f20d5c1dd83bd15963bdc58f43bd9cd200e46658ad28777294c525939f14b90d761ae916b1e610d7601c80fb1db6332c75242c984f229e453780391485020e07f82bd03420c1c395873b03ea1cdc31984790aa60d7404182c904f204d46008c5d18ae174428887f523463b9c62a43b9857a1cac39d81f50e6e154c1ae82c904f2464c8a286b121f10ebe27882bd03e208a2164ce3f15750af60d0872b0a5a1cec0fa87370c66044c2a983af0e2203fc00683b90916089c258805102421ddc07e811d00620e3c284861907860d141ce86b3031606ec0e7951523420eec59482bd22060afc86c42bd85920af48e743bb81060fec31d9223201e48a4880840512e50ee639d829e87671acc122c2450f490ebe3199275034203fc0e08737095208ba18ac5790e25068600681a10a5a18bc18a92750c650c56006843483430684388852d00a208243c486108343014439b81a084ef09d413b8310834303f4296840d009e18bc86e8789221618cc39d834901fe1cac0fa81870e260c5424583af03420aec6818cf719fa534c67c43af84fa197c0919024862b03f43898435107108060a5814f04010c3e335831485c30c3c170438f87e218fc26743858df6141a1aecc4f06ba394a1c0cee1026e31ca1b2c597006a110a18bca4f15820c5c1b289fd159e2bac66583e486cb1cac18843178e4e0c461c289fd07ca27f4573831715d60e04188862115da1b2c2868545149e2b3c94b93352a9a21fc23c85df07ae113a18bc365062e0d5a1b2c0ff0e6e27f2188c0ff06ae0c441b2438187020e3c1d789fc871f0ecc4fe8385871e293a1c0cae915d62bb41c083850e8d0ece5768aeb15d20e14573889f01fe2ab493883572222470416c830708c50e16319847907090e065708381075f154c875438195d62bb43658ae70cba151c28b83ae86232b8439d8ae706222b8c23e83b286232bac1c0873b15ce145c5708547149e043c57686cb113e2b3caa6831107aa0d5c26f8aac87672bac28b8aed0d96151c1d7ca4f2a9a2b3a1c7c73715d6154c37290eb25e22b7c39d8ae915da2ab40948ace870b14b431b92f115c614f456f43818e7627f21b2c31715d62b045768acf25c6220441087ef15590c5e567873715ce14342a284d706ca2b045278aed0e1e0e1c367887b08f24b8c2a58385062e2b8a1b2c37f04c21cdc74143598e7e1cac1cf8365001a05bc39b855314121cac041834f0e7e0d6408080ff24fa4a54259852102da54341a68d7300ce0d541dc8e150e221b14423950907f6517413490d286cb1cdc2a98a090e56020c39f835901fe49f494a84b30a420d94a84839f02de517473f910120ee481410a83af050e0d348f343658b8e0a1c4f14359989e03fc5c287371cba041426c433195e6524494b42178d361a4410b432f829208ba18ac3f32a290c3e18791390322402a187c1a90d590b8617090fc861729d409c8a4285e704d40a08c1085c342c40cf8fc68407080c7b942a386ca05ba14ec29d06360c7c1848d0e853b0c2c697830f1a110a4e95694be85233d0409b8c92833b06740d88fbe851b004c2bd4261815a290414880ad0e5a2902056c28d14621cf45178233053a288c1498261054628fc28b838d266a22144189421146a220c42c8a2905e618ec05080ad10de498c51942a3851a1ce45184261852608cc1308a28853b0a34518873f14750a36511813905190a4e1498a41017228c4146855313f90a4e05c82918e5627f2146ca2307021c5451d873b06f20e9439b8a3f1ef24bc451985cf0a3628bcaac870f0ce221fc18383150f9e28b41468a370c6e13fc280946105460ebc1ac428d8766)) (q (ReplayFast.packedGroup 6 0x304201805b0eba1fac6b59217038a05220b8c3f3242d03de8389163011e08bc076921301d2400c02580f707ee100c203920d242e00bc2d486f3038a45dc0b491332436257415f918a81ef41c48b1808f045e03a4801801901da484c02580c101ee05c4906842b087a1bcc2cf913302c600d470e805a82e303b407b822f029600bc2d484551066148c26c81c50fa5058e08b91d90382059a07bc22f018203dc906845510bd03de8389163011e08bc909843d1d9e163c90b8593038a184490e404b82c605c4025817323360a3c0c2856701ee169419740f782e2058c0258173233651a490d821101ee295c90b920d24261964060909d08be0f2c838417382e603dc12e80f504ba03dc0b9817102c646e4192869c81ef084490681732006058c06084c9098e1a5490b869b0d0a10142c5919b243606bc69c9467108a1d841378d2300c1012e108920d02e6400c0b88045213a012c34a92170d361a1427d919a809705c4022817301ee05cc8018211241a484c2018171008a427402581630cb2030412e8297051e1a5c34392170856486c963845f079634d47088f13035206c412b821e842305cc0b881630506084490b8697064b405407a4283a5a2131c42f8520842317140b88163042242748dc869d051e142c2d2822e842305cc8019213080e41c400c81630cb20304050803301ea0a3c28590f5045e06a42c6854300ba486c3b185ad23f105ce0b8814d02c64b4432c80c1007e05cc14780e90f02295c077818520e2427490d92172426159c22f857f045e13cc1e5920d069e0f820b9c17102c600fc10480272af206120b8c173241a05c40b18837041105c6968913302e2400c0b9920d286e485c0b1828f01d203bc285909d242643d40c98687243611cc22f825519cd05ce8998171200605cc90b821101d203bc838909d1fde484a108d21702e2400c8cd8211213a03ac83881f7077a132c90942118b1619640608037047a336410885d70f360e943b99071020a0d120b9c469226605c477f9002800b08fc0b9827f000a42ec3da417182e2065c0cf919b0d2e485a0b8c16325a20a0c0b883f7064a483442f851b242e101c90985218d36082228dd2d110be11a634b8208864b1964060820f0806485c34a92128507007400d828282e300d40b18659018201743b1881f02e2485c1078ad50507483441b90f482e30304340869724361a248cd4163852a08240b182951ee9058e14a90712336196405c8163200606dc0e581c72266485c829909d08da11a20b1c16f02c60a5434990712336062c96886590182146c14187b510861d7c29091d9064a05c490b432587ba018419285dc8a43062c0e481b5242e44cc1ee90d08a370a54349919b25a21964060851b23b207240da92172266083c9068e6510bd146e0b781630316196418e831f02e2485c1ee8e168a0f071c2364501a42e083c27fd02b24190f761fb840507ba483227dc80d243511a614a919b0cb203040c582830f6a210c34992d11cca189490684690d2a1a1407592172436400c2028f6e88d341c490980f9087a072c7888401242d0c260cb81af2266405490b41718316196434081c90372486c8ec9133161e08fc01a830902e109662cd846904b113b63f08c8489b32adc1a744cf83760a6a21ac0250869129e19d8508833b067425344a9a1c244940c991e2894f50b425385fd1f85129e0d48716875b0eb43b29180894718543a64481838e365223ec02b02d5102e14380b919c6005c675813917fd086e27f935c840b48cc205821b040a413a231c337053510d629290d687ff0fd4804921f080a48921fac3f5200e101c91043f58806128a137c26f0dcd0fce2cf814887cb40ac21543d9a336485c331921a87af20cc978884087ab199c336919a877b150c34e43bb87fe03e21dcd4b919110ece4309180840f3f841038fb087631204791419da85a069c0ce43afa59e508464a43a18dae51042928d47106d0c3e187855c871f0ce433d436d848e08b210fc21f0dda0ed21aec4a718e50d6e2fa8c8a86b30d7c7d94345811a02ba187c76b00050c1e22288110bcd0b860098707039e0d1216dc0130e0e14da15fc697144105b60b7816c857b08cc181864d027e323a159c62d190d08d68b381ff20e9047600b862b0056005c1158d5b24fa020c00a811d03ee08d407880450566040c3888e148567005c08e86c6846b005c115811d00e61b1a08ec0c124fa356c00b822b002a47c4315822503e2195c08e41db86da1c944ac411d8aa61cdc39d872b1c1e0e7c1bc822921a604741d88e05245a19a4914411da40619a49004017802e003408e4017a4fa020c0058017020200ac012802d0e6e0a3c143834d0bf608d43ab85d503b6041423241db8bf644a40ed835f10e6435211ac28704260d3483391ed046a455c0f88571056615e40c282bb285a0b6a11ad0e50b2e3fe414380c1011e02544f887690eca47bc950861701da515c84b942d0e9a51a48fb422985ae0b141b8926d06b506860258049251609ca08ec01523e20a1c6ad927d0106040c29089e3023a0684117861f156906861ac8287252a03bc93e85211ab6278c14780c10106154c111865703e215a42b882b30bee436c39b82130e560e7c1bc8e050342479432d91e28343334c1d39128823b14844f18083069a1c0c7b88ea10c3e15a408ac1f1045d) (q (ReplayFast.packedGroup 6 0x486a025c09301de484c0758017045e016c84e9071011a012c06081252266046c90d812b02d20e5a095c0930182016c84e9071011a03ac0779213024a44cc08d921b009604ac32a8169812603ac02d909d0096004c391829b24060944205412b8b7611c2092c09301de484c07580b100b6427402587812906486c81385c108be11d46a440eb8162485c00b90f50126016c84e804b0316069c0d4819323b2400c89980ef0f02520ca409213204e486c2e082e708be11d4901812b195d02c600b822f1a5a005c049804b002244cc058818b050e07440e7900323b203ac0f9921a81d7016c84e921520e102c602d909d0096024c0089133006e005c11790f520e2023406080b1200603bc90980eb031e476432b921b0b62095422f80b30ee21d3c00982bf0e0e05e403d834a81d7024c058900301de484c02580112266005c117805b213a41c404680c10236486c2d98585265e10c2058c05b213a012c0498011226600dc00b90f520e2023406081910162486c12a8cf10f361d843b9892d015e04ac08b8131240647641db8ce28163005c87a804b01260044899819120e2016c84e85850ac60fdc77782a70e0e1d7490e87f70f1a2a9a048c03704aa27d200bc04b002e167c37980eb2265005e0b8812520e2005c801801900b64274019802b0122024c0609217016203ac89981b302d205cc02e89c507b905ce0469010816305c40b9805b213a005c8018033012241c4046804b018216a44eb920d080a3bbc3ad876d016204ac391920282e7116c0928171a436005c801907100b642740608171226603ac12a85a90b3e4834116921682e3486c00b900320e2024c02d909d009606cc94c916300260a6c1d941258056024c025820b01d644cc0d987d281d7005c801809120e2024c02d909d0a1e08841d69162802f05c4092845b0182016c84e9071011a024404980ef242603ac899811b2436070c0258ced0416122430e8ceb0172005a0b8c0c100b64274838808d0122024c077921301d644cc08d921b048e458c2a18220824b016c84e80eb226600dc0489071011a024c06080b30ee21dbc3a792ab02ea157c2d792170b3e153c6e581e722c5046e01b825513ed03ae04980ef2426070c838805b213a030494c80eb0f02458c90b921b204e128c22f850b07964832048c09120063bfc0498125017205c48b18091200603bc909818b00b6427402592170946486c3c086d502ce04842d4820b13ae47741a186df086a213408d41258126024480180ef2426062c838805b024a42720b8c0930122400c0779213031641c402d909d044204962a7850b242e3fbc90640918122485c0c580eb2266066c0cb40eb8b3e012c2dc4091a0e20064027818b00b6427404680930b8a067c22e91332532458c075816503d2471c41b83fb241a0f042c58405024a0f343f4861701220aa40f141258172078426d81250c86059a075c24f048e092c90d9133249a480a049c171226603ac0c5809282e303ac0b9820881d7016c84e919b01d6486c121804b02e2485c1ec8ced034606640d781ad21ea44cc80191d916ee159c2404171a33605c48998093031a065487a819788fa4762049c093041105c602586f3041102fe77f92168127016c84e919b01d6486c121804b19e220f43d880930cca0f64909817120e202fc2a7834919ca1c1c2364171839602fa049c05b213a03ac90d8cf1107a1ec42d8919b048603044118281012605c40cb85072005065e8cd805b213a03ac90d80c10b621404411417180b6153c0784093a33603ac90d85b10182016c84e882302e2016c84e80eb2436466c12180c120e216c4411850b241a008404985e1200505ce02d908e81d708240759133009607dc2de930f16ee4642075c20900b603c477f92172336016c84e8cd90f361dcc11e803700960304838808d0d7602bc22d812b2036480a05fc0f100b7012c060805b233605cc075900303ee02fc7ee8683199e150c235930f0b56485c9019133035e0eac01a823b1fbd02fe0b980eb200641c400c805b0412466c02580c1243602fc1ec859f0de644cc0cb811700c7018c8ec4197832e00d411f8794817f05cc137805b041203ac801919b0402012c05f830303be084490182411c150846705823f22660114492805123b2045c11940bf82e609bc02d80eb2336012c06085530966155c1bc80bf240609041d58e0a817f1c847598509008e02fa0b9c17300b61c4c1fe899482e7016c1fe82112426016c0b983d5242e466c332921b241a012c137820108ae166c05a834f043a1c1c2368b731fb508762d992570e250846909805b02e60f5490b919b0cca486c025927d26360874104417380b6484c100804b02e649f4137830303be115c241865106d60af20efc139036304fc0ef823282e748341379213009605cc22b8303057a077c09c8f251eba03fc61d41738096030407bc5530e560de202dc0f700b643d483880ed242603a4801804b02e6004c90b829b080e06a449885eb0f2105ce07b805b21ea03a48019071003203b4909804b0182405489980350322058c05c817307ee43443ad875d107a1e340ac923f0ab616540bb921d05a21bfc170829d23b105ce2fd82bf0dfe476490e90a52932237a0b1c013053503de07b81eb050d016e07b907101da484c07490032532088489990fb006a15a427f81630032) (ReplayFast.packedGroup 6 0x489981b7013e3a1c155853102fa09ca000c01f0032400c0118017000208840e1806122c5000683880032426008c8cd8665047e09fc3da87b30e9e1d9c85a80011565006683880032426008c00f8019006e44cc01d919b0cca1a2400283f7080610dc42f920c8077007c110803b22c500de01b801c807f298c40c8aa2803b41c400192130046007c3188017213a023422f80c9012244cc00e90030066256c8b182212336199412180cd041a428200ec1b70125000e1378003200600748cd8023002e0384042803f061629aa01fc02308f20074001826f010a0224801919b01c200fa044d0032336038400b91d908da045c573826101fe2ab41ab83172222497c57540858006400c00e919b01c209bc00b808523b2045c0418260810b000c801801d233603841378023002e0214535808304c204c452140858006400c00e919b01c2008c01fc01f0c6207240da921707b244cc11f8a8d041e20f490687b1005e16a426e827e800709bc00e81f7003a466c011801f03d641c401f91330b620214044909d1d4e031c04687970ece000a044c027038e005c0909598807f007c013803f03b1021600e9071233608fc00b846d01b62a7200ec013003e00740588220803b00748b140038006007a00ec01d002e49d4031c33f003d01861248a628077008c4ae808f20e1007600f803b2006008c00b81c1038a06cc8ec90b32266045c01a824902ea1e6c3b0806304c2016403080ff003a0fdc420920c80c70354838403b803e070c838801700260a64013814b00c6427401d801480c7023c00f874d018a1e8c34f80028047007c00b818b00464274031808500260a648388221011a458c3a687a30d3e022490980c5000702540018021086e515490640898e9a1e8c34f808d08be032404a800112b50216031801f010a022411091628113007c0318023213a021480183b320e102160c5801705321b440a4859f08b9018e8cd801f00c6400c04291d9035a02fa042c01f00c6400c240801f004642748cd9071018e018c8018085031618c42b3859f242e0f648e49483226502160c585e080c7466c00f81ab035e476423e92168047062c011900300c60c248cd4063803e008c80180850b3e1d2c899819b00c502160119003003e062c90b819f22660aac2b381668047062c00f8017011241c400f8023012e062c00b8013053208848b1808f2426009c01d8085226637dc3d1869f161a1b5490b8423241a008421e8098812f009c01d81d903ed008e00b818b003e009cacc803b010a14c42128417242e008c8cd81ad0332476489982ed2915008e0c5801f002e008c044c2ab02fa522a011c01f0316005c01d8027010a109490b8b0d0da9007e044801f03160824009811a803f0824044801f012e008c00980b1802e15ea04bc5b10b5a02c2011d0710112007c87a8017016e485c34c874b14d244cc04b87970f1a452c01187f71126483204bd1d9045e025c801817705a20b4c15a91c6816f02e400f8097200643d4498878b107a005c05b88ad006244cca31931104a60b441cc92028237005c93a40b1a42e1d2c8994097812e007a044c01f0112400c04bc03b004a07641174089a426007c87a804f003602248cd8097023e1d2c08d913323b22c4c8538595243a04940588158824b00d487a801b17fa1e4208fd2130c62485c813858d0f25046e04b80892336007c87a874b2266064400b869714d1025e90980892336025c0f590f5003e1d2c89981910036005c8b1805f022e47640e780ea80bf0924a36879b0ec2181401a805f00b2121c24f8644812f02248cd90f5242618c400b9217204e16342d681a9080e1764422876100260a640f59163028e44cc0dd91d9022e38aa044c25d041100de00b88ac803f427487a9071041200dc00f80892006004c34c8017053e0a846d8818b226633c433c87968113082400f8699002e0744025c0130541007e1048017003e062c044401f8096483490b85ad21ea16348388209002e007c80180c3006610147778d6f0ec6207c00985d90cb20a7a00fc209002e007c0de8089802649d200fd0f5242e41c400f8209002e44cc67887970f1a0a3498c404ba42e082400b804b012e400c20f81cd011103ae0098298812f43d483880c3011a1b8c822404ba1ea485c2c69071003e08248ec81a70096400c061803301d601741fb8097132a4872075d0f523b2069c838801f0eba1e3460a87f701631e647b04097a42e47640d388df14061e4202dc3f71329012e87a80170052107c75c91331fb226543fb4037a13a41c40468631002e484c064845f0096400c01b9217204e0f2c906805b23b2069c08d9133037a024e2398a7080b700a400b81cd023e11cc538819322660bec2108e86806f012c801909d20e2484c064845f003e023482f9133006e046c12a818f016647643b7876700b6483421e809680b7108c15f404ba13a484c22f907101920234318804b242e024c2ce805b07ee1a5c8f991330322046a049d09d20e2484c0648017241a11644c5843d24c22bea02dd2130b3a016c0c5819122661a5c2dc405ba13a117c3188017023644cc0df8a6d0b71012e2c685ad0cc206a42039034802f012c801805b213a02c490b9071002e43d404680c1208a005c371404b81d6005c117805b213a41c40468093018203bc909804b037a0a1c899811b0a86))))) (q (q (q (ReplayFast.packedGroup 6 0x64e1378c8e831b09bc631417d84de322a0bdc26f18e505e61378c3882ef09bc649417384de313a0b8c26f165905be137839c82d309bc7a3416784de397a0acc26f1d5d053e1378f42829309bc79f414784de3d02095c26f1d550496137839f04520ffa08fc26f068d0476137811c81cf1a4422a8479205607ac06e40e3829a09cc1aa8a3881bb0adc861407b80f6000a068c50d2629033623d8ac90cb62762064c42b0005031e1379244818b01fc00140ada5fe000a04fc68f05dd000e0018729013e02b464e409f813e04e4001872b018d000e001809f019209bc04f8003194204c406240c9819a031a056c003015a328404f80c904de034400180ad0106038c5ea40d1800602b465040c581062f52056c72b018e027c09f809f018e050409c8a51165e02b407e872701fe15142868c9f18a21ad406889a5075e122469980c481a3496c41540ad81fe3262001c26f000603440638737015a3bc40828c74815b09bc06880c70006356c041809f01821c5439d83790e6e02b474d832b0f520472056c0d1018e1cdc64f826f01a2031c39b80830249000e06880c70e2a027c39d80ad06f204ec00140ad84de0344063809f015a2b44041813b175102b6056826f013e09e406880c7027603741388083170d037606880dd018d02b613780d1018e020c08f80ac81a3027c09f80e718a2039c597809f0aa6034464f826f18ea1c5404f837f04fa0e746e08c64824b038c5e9411f813e038c951411b84de0e6ca8640e78272027a001c26f0e76000a071c131013d0376137809f01061cdc939409f84de038c063809f1e36321409b810515bd027e39a826f190a09bc07180c7135e04dc04f8adf01ba09ac75140e38e6e09bc0418bb901c63c4464280091e35038e1378c8501062ee46ad92a881bb09bc0718f19018e03fc06e882b0bbe09bc07f8f150a8a135c958926f0a9626c44d680fd0e4e321472880151e3a042c01886cf0726490438e84e10dba0fe4385870d0c6a1adc1f340e3905203fc06ec26f1e32031c78a89a505ba0b6461f8b7281a3031c09c80d10a2e03fc64c8c7516a23142068c0c7027204fc59740cd82723282064c139018f3bb41378c9b018e3da478b813515ea35dc3938f66818f326c13780c715ea3c5c0648d771ecd03261378f17179e09bc78b80c715ea276c73388eb04d63ada063c26f1e2e04d464d40c584de03147ab808317963c4c063813b15e1031e0628f571ab61cdc7a48f5b0072325a062cc9704de04e478940bf84d24dba05cd1971fd2100c8ca40b79ffa11047d640b184de0ec424b92bc813f09bc2768f16813709bc718409984de02646868d090272300a04ccc0304de342404c8a670e6e35dc687409984de04d468440978e6a15e204ac35f06364742049c51116a10246137848b08ae0ca422a88ab0e8d02260a5814f0025021607e838a80e304ec119406384de27f2030c26f073101562b48ff4807f04e456b401f8a5e178c157401380aa004c00f800d04da356c353822f0e8e186c313841900c6018438387050c5e00fc02a822f1ab6004c00f826d0d4e1d1c30d800d0c4e106403180610e0e080c1cf824505ae0b149368373063a2cf2031c00d067a1024039843510750186009826d0d4e1a9403084cf00c20154136822f0c36356c009801f0d4e1d1c006862708321c4401f82cd0e1214949ca8015005a4adc352822f054a07ec15d820312660bc412287db07523812030c01304da1a9c352806103ae0a6a030c0551ab6004c00f826d0d4e1d1c352846305910156136822f0c42004c14f86a4807f00fc02a94fd00c50156009801f007e09b4031806100aa191a030c13918be542403040638026007c1368e5f189e390c1c68061873e091201fcd5b0d4a09b4009816f053d004e00986a4803f1cb4352801f04da00de1cc89590489007e395872904da0a6c01f8337039e00dc00f872904da08bc053861b057a14d42e780631aee1c44030927b027e326a031c72904da08bc30d81050e223214030c56f234a040a01fc03704da007c393872b040614d401dc1051ce23fc428e40378e4e1ca4136829b006e05ec01140378e5209b414d83350dbe007c0878301006e15cc947403785360cd4117807903ae4dec6c54023801a014200fc729053e09b200ec99d07460ab200dd0051ffe3eb4300843e803308fc04d401784de0c42000c26f0002486c00c801724061c8c1cf40178002486c00b83ab0752466c8ec8687053e0a840c581cf039a06ec0e09217200644cc87a85af006a006c98c858d0f160d9c41e837702e9006600c80012436005c18887232406293c54e8389159d006600c919b003e007400c919b0002486c73d90c72005007e068909c8033006484e80012436134c00ed07101ba484a00cc0c520e1000e04182328003000c909800100760064071900280030074000801f002e008c0d980368047000400b919b00c2008c11c80710db6458a011c0032426466c332801d0046007c3188017007d018600e80010006484c011801f0c62005c34e854f0372400c28590711ace27b4906401da26600747ba80008077466c00180e6803b000400b801d006f018c14c401d8002007c00e80192006000c90981c5248e140200ec0192006000c90540198002007c00b801303860a62000c003242641c406e801d003e005c00c9003004e) (ReplayFast.packedGroup 6 0x2847db401b8ada3eb400082190a7e3f12007c73b053d001613b803b01d6062c00b800f0002081c32c80050d361a1c10b80cf043202ec00d40cfa06203647e24005831606cc0e280048177005c34b869b0d0e0014837906d080e033c00185910175081e13b829f007700ec13b80e1852a142c00786e2807700b4007803b01c2081c41986e2840f12ec22a40e190820f7c1ed8623002500ee007803b132a1c4a01dc00f00020f3c93e80ff01c1003e103820f0ada098415e8565205603fc080861f002a49f4007872705920b741e2400f835606dc01d800f023e080a15ec56d0312004a159d0c3080e029a130c207053e09da107c5a1041e00b41ef423fa22607fc820420fa4ca083c2b68012841f0f4c2d084dc840f1a4413b40e5885a000a070c0df0c1e0af206fc30b01270acc04940dba2ba100c8af40d78b9617da06ac4b9000502de7f482ef233100868b0840522b9001606b868f00021a1434d820901be001400b802101c2035482c4021802e3fa406d8fac800b196406084c1098e217c001820704c203947f48fad1ffa02dc010800481cb00d40729199041e4652072c23f1f1e42d206fc0d70d1e1a6c7ba40d786ae03e41ab801701be035c8cb80d920b1035e07280d720d9037e7f48fff01be3eb21abc357208e005a1abc295051e031c28586910dc5033e06780d920450c2e1858bd8862b0c540cf433183b204cc0ef4315833604cc0bc4309861233320c3c1870056184441c8712830f061c31541c7838e072c099817281e303c47d2801681ef030407b82bc86174b3414142b38aa604fc15942f38e0e4972177c40523290b66179837e813f1a2c04f426d826e082a130d005241e101490c42079faa44b42029130818f10ac177800281272cc409c82108113131c001403fa52a0f5a00bc09305b20c5401f80c70616098407f8357012609b4044801722221ca41034315812600fc063830b04c203fc1ab8089002e2aac09c911114a612543948a5a811300fc00b830b04c20cc4005c08900a203fc005848b091a115c22a8579132a0f44208841b094d002e005831500262bdc2ba8712862b15b418a90fa86630c2c130800d01090c2e089806301271cac00b403f8e4e005e00b8391007e024c1c8801702de0ea419840938616024c0638337001a0e440bf806281270d9c0498017027229321b3c093073a0e4400b813f04c2145ca7e80ff16a20d5a049c39115ae0e7400b83a504c203fc1ab809329f90c2e1c88017007e0e7418580c7002e0d9c1ab851116a20e8a1b3c39107250cc61c88367002d0c2e185816f0722005c1988139149a292c1d4c2d904fa3702198c01707220c2c1ce8ac714b22b5c47583a286170e4400b83a504c20ce4a7c8391002e0cc418583a9007f00fc52643a9835a02521d2c3910226018a1d1c39129fa005a1ceca5f07222c6409c80168723005c041826102620e421cdc48b04110e460418261002e48dc1cd8a4b073a020c13080170e6e031c195851f0aa61cec1bc8331111a29341c889750e1e220c443837b09ca201c3f28003076a4bdc97886630cda295477e8a2b27d22d440508357113a0d3a1cec017149a0d7c524439b8106098439b80c702120e6c1ce8a4d27ee29221cfd2f700050e7600b8add06be2af21cdc0170106098491b801705a24bcc041826102121cdc063832b02de29348e893f71ae50e660378002872f0fa4001439381fe018a1c8ca4314be29cc5264367958e04e4525427f9326000a13dcb49105909ae2948002818f2974063808304c204c413f420786ce0a0c13584a10519063e8f7818f227908161778205072210042038207202509be137827a852709bc149403b84de00ea01bc26f006d0d76137835c871309bc1dc438184de52b21adc26f06b5076e13781da86ff09bc695429184de0a42164c26f05910af613782bc810709bc041437784de0e02159c26f05650cc61378330842709bc109436b84de18b21b3c26f0cb90b1613782c485af09bc16b434d84de4aea1a5c26f1fc50d2613786b2868f09bc82b434584de3fc2055c26f01550d0e1378e04867f09bc84d432f84de49b2192c26f1fd50c5e1378f84862309bc80f430d84de206a184c26f06190c06137884a85f709bc4ac42e784de1b4a170c26f13c10b761378ed885b309bc7aa410584de0412004c26f00110b4e137944a859b09bc48042bb84de273215bc26f13810a7e137829e856b09bc1a142af84de233a155c26f1d610aa61378f28854b09bc69242a184de3c7a14ec26f1ca50a6e1378c86853309bc793429784de3a92146c26f1e490a0e1378f22850309bc4da427f84de2baa136c26f15cd09ae1378ae084af09bc798425584de3caa129c26f1ca909461378bbc849f09bc76e424b84de3222121c26f1e5909061378f3a847b09bc76f423b84de2efa11cc26f1d5108b61378f34845309bc79c422184de301a10fc26f1a5108761378d30842309bc5dd420d84de2f12105c26f178108061378b9683e709bc5e341e984de2d1a0f3c26f1dc9078e1378e4283c309bc76d41df84de2e9a0ecc26f1dc10746137834c839b09bc72b41cb84de39620e3c26f170906f61378e5c836f09bc3a341af84de27420d6c26f073d06ae1378534834f09bc70141a384de381a0cfc26f1c11066e1378b70833309bc706419784de32420cac26f1919)) (q (ReplayFast.packedGroup 6 0x20cc0a585230116005201fc03f036d01be04e814b0b5220cc42f852300de01a4014801300e2086c389814b000a13c40ae83c3067606dc262801701563eaa038c013005e20cc42f80710a46052c31f842e800f001c07a801680e320cc017814b10be10440f280710087010c00a407180d2004c078406f800a1b0c324870880d30014113801a805303fc4194013802600a471e806d00c7003400a40138026006a02ac2e505c500de0c7910680273b5420a841f005221e401b94370e22004c006800500aa0f0c1aa81e480ab003415a806f0029004e0098063002e24cc0b680050962148c27880550156136c034827900ea09f4038407589322e2a038c00502ba12c48f791d523ea46fc8c485890d42426435c91550ea60d4c3eb836880d300140de829d093247bc87191d523ea16242e8815a80c701a4006834e8027003400283c30a46004a01bc029000a20cc42f801b044e08942bb806f006d01563618452806f052c1a7401b813a1c4a009c83b069d003e1ad82d317d204c41164005888e0bd400781eb088e430c00d805501de0014009803706ba00ec198403786c60d840e34013801e07ac223805500260374117856b01fa4a3c0b1803728a60cd41ca405583d6111c00780dd053d008600b823305d604bc0c9401b83d6111c39581ad00660912007c021001e015400d80030042005c24f849d08f20c0c31080e7089d015600d80030042005c249849d00aa0a4c09a8ca480ab006c0018021002e124c24f8083002e1cec038828c804303642b680630042010406c85650036000c23c80750b32168403f80e9067a029c02a87b701ee021c24884850ba6500469f407f800a01fc0698403220a07f48b740d3820e001203fc0d30009015623c80a7056601cc200800500aa08547e440758042010406c85650036000c23c858102c601d4a008a61002a03f407b849101bd01d62b285cb000611e42cd8f592636362c395807310d60492031c0d9004201042d185650b96160400d8d5f202e217c001847901760fd40d6872b00560962010c1eb0042004a00dc01b08f2018c81580d680c7018c23c80748037018c23c801b00eb004c30490fa80c7018c00b847900ea01fc2be83e48163122423f828280ff018c00b807524fa010423c807f0dc615ac07980fd005a03dc06f928f0e2210ac24a847f0bda1d2c16d92ff04be24cc73e407f80c6005c93e804103d608bc2b28163006e0b749bd83c5020501d6020807500d200542a6814b0aca08ba031c0c1053e1cec075807f0f9a018a03fc0c101d60a7c39d80b100c601fc151800481af03ac0e181c50855033e3bf926f0e361c6431884f91c4204b2061c4ab000502ee0ed80328167350471c8d4c815f14cc1c58d990029023e09b8016811b14c4001405d832e04cc1064041852a0a3c34886970d36017404686a70bc20102046c1eb051d017e099825080bb0384147405987fe0322019c033058a0b5a02ac6e108023ec2020c42b040a000a01dc35d256a46da019c04103de0b5a013c467000500860108189050d00860b285c88037114422a801b0042089c07c4021805e2bda00dc14b004e01cc41c814b00e62e02008c0830465001600d8447002200ec01090830186005c079844703d6004413b801b0076008484180c3217e023401980d90176058c0c58005039e06fc10190af022e091c496875b107a1db49498cf1016616ac87b845b0ca5001605d827702c6062c22381eb0022006c01d80212106030c00b90bf011a00cc00290ef01b2029c1b68405215e000c77781bb0976131425794050eb6080c93385870eda045c8ad80af16f204e40cd402181b215b405d8277019e004400d803b088e1e7c06c80210406045c496875d0f1a237c38882348043036405d8055086e15ac2e58447002209dc00d803b0f3e030c0ff800522ba165c46680330042110c388916705824a3c816402187ee00842cc917e80ab09dc008801b0076111c3cf80c303fe00144668033011e01548a889fb0eba01741fb82bf0041015606181171c3a24b201dc0d904ee184c00880bb0036001422388cd02c60a7c0c580c101da031c86181bf0076073c0fd8203022e01640ff823f00aa457406d836480b342fc02f90ae80ab055c0ff823f22ba036c01a843d09dd004605d800504ee004481180550e96016202ac2770022408c00280bb00aa016606380ed053d015600d8447206241040c8803501b209dc309904b000a02ec466803b20e616c412481750f361d840b1829f039e0304a329062807716642c1826f0b664adc32940118076006c019800520d6111c818859701b202ec4668277002e06cc02a818b00b20fdc25d84af0022110c02e858720de1d743b190730e221fac40f85ad20ea258435a85da80b3062c01985970006101483785991af6073c8209063022e01643ad875d107a1e3467888df02be41cc83a82b90c0e16cc0a8906080ab111c002906b01b202ec00d81a507ee1014837859900aa035c87d8012834b005c002906b088e40c42cb80d90176006c4668003097615ac3889075034a110c160928f20c106960d481a520de418c383855483674c8400b40118006166401980a102c600440c585f1208201742f9875b28f241ca06cc4470dc5033e0c58162817709dc34d8277000a1a5c063408f811a023c845401b803636bc224912e8077) (q (ReplayFast.packedGroup 6 0x88c93280ff001a0054026811104fa0bec04c8309056a018406a82d4823b07540c3405b805a016c2d081b880b7016c389410580c20bec7dc40d780ce005a06ac0d522a50106020801081ab00ec1a983512379001e0058006810b0554008403f804a0a2a017c0f90017053c08e81c7005e002c01f80d7020500fe0e3805b007d002e01f811d0b4e071c017800b011a149c082400b801a04740e38837010600fc02d808500a203540058788823b047422b803f09d200b4081803f02ae073c02d808f01b200a40028289001a0214093800b8e06002c0db41cf807e016c06980d50095071e08e8456838b093407841bd80ee06f20e1c73b002106f60368014834b04340d241bb805a040a0dcc44d2159064e2d982fe80fb01f400b418984d615620bfc17f002105ee131869d002101e61cb80a901cd00ee0bd803b00f204fc0c4417b8e6e05ec39581bd031205ec395803a82f705ec01d81bb031306e403c417b8376079c0bd80050312154c0bd8039032607820ddc079037600ec0e1813b038903ae07580130005071603c800524b2064c03a873b002201e419586cb02624b2463b88210b9a193c63d8c7902ea4a520e1c0790262320a0c4c12f00f3062403c8083007501e603c8188837f145446b83c90d56103c2e2838e80f301e40a0855306ed06260c481be838301f4078418983be07045d58b2b026a06240a741c183821cdc5da41c18aa600e459541bf83be06f601d81bb828201e495a41b9826605ea0d9c52b02ea156208dc089002101e6041803b01fe01e4626817b18f6046c63081b3000a497c640911108f2005c020816b002210e460241b3801a06ca03cc083007604e403c41a5810e142203cc0fd001a03fc041803b03c608f40d9800500f2078498b838b00a202340438021032211e488880d103ce0f1c49d80e480f306cc07f823d010600ec02881a508f244440f38079007d069622a80f308a2133405a83c70022093c24480d0823700ec95a803b01fe046c09c803b189a31ec94d8c808237046c07e800d01fe0b4401d81a518f61cd4393850d0a8a00441a48c83002a05943678065180a30dc1c1863b014249fc23c80f2836b09740c341b18e5200420d2c1390075046e0a0803a8123010c636403b98fa00ec09a81d88077267c01d811b1df206945d88051021a002c04841a5a572076201dc1d90076267c0d88533034a3a7c19c8dad0367019402841b19df2061c002811d007e03fc2bc85c9022906960d28041030d069663e8d1b002239346fe87cb0e4e3c2a08dc1d903623a7c002816b023606945d8834100c2543208dc00502d606c463e81d90e5e46dc1a0811a8363076401d81a9866e14cc0218dac834b04c409f8313002231f400287371902064c63b81a5252a156463d85cd04d5069639b8c810d9a147c084817500de31e4165872b1905064e0c492950ab21154228826b097a00b4082419180065414073418f872e11c2060c0c109a903e606084d08097030402540bd818202f200bc0f9002d03ce079801681a7034c00b40a98152005a044c089002d01f603e801680f701ec00b4189897e005a0bfc4b5002d05d6259801681db03b400b40ef81de005a0b5c287002d019e0338016816b02d400b406580ca005a074c0e9002d0106020801682cb0d040bf4091800a02420b1c36f06b1057e0d48b4482bb020ca8140d18a8a03420adc0050651055e002839a82ab001429d414f823a11520a5c00505f1049600284f0823b00142454117800a0572083c005096104161fb83de81ef0fdc1ed40f587ee17ea001c42f000503ae213800281cf10a400140e1894a000a06ec4ad0005036e20e800281b3107c00140d7879e000a069c4bb000502a62578002814f1044001407d80fa000a047c41b000501b6036800280ef01dc001408b8a46000a043c3ed000501fe297800280f31c0411b4021801a103200fc0050c91004603c8021002207d40aa83788023008400880790e4e007c0a7402180f203040108083011e0c0a010c0c10041004603c8139060604c4008407980f20c0c0d8819280f30014041811d004101ce0158ca5032a052c0a9800500f231f400a835f00fe0b3c3dd87bd100249bc43489750dd6330439483030152173c608800300e60a1c47380f11e9e310a03fc007000a00ac0a586ab0d6a1c4c2a88cb5044e20e42258073077501e663e80070056005c03c86b5072632d203cc19506be052c0a982cf0f761ef4937886912ea1bac66085c50e520c0c05485cf027630440018b370c7e1f7a03ac00324fa005a038c5f1000501be00184c5002d01a62618002808701e400b403f800a1232014c4b70005007e0828016800f004c002814b005e20cc42f8007106e05ac01486c30c920e8413e86bd007e06d40b583eb0b86007c39a87370e4e07042918043260e1952021d3eb01e100fe00286408053001c0028029023e20cc42f814b013a1c4c1e183c480630c5c0bd851f0e1e50ba00cc135025e0c5a003c06f029640ec034802f0026001c021883300e21b0c42f806f106e17bc2d4814b000a179401786bf00d20be40fb81ed0c1640ec2ff81b90316104c01485230a1200fc38a87210dbe02ac00a803105f646148f391e1224a199400c407180de40ec034802f0b52217c0a58013000a20dc2f485ef0e2613c40038071067600fa038c02f10be) (ReplayFast.packedGroup 6 0x1f3c0b18096833b01fc03c40e181c20672140c34f0c0603ca060c0c107e2027a13cc137030103de01680f6846702dc097818082ab13ac50380a7011502b605480ac818b0234062921081770534041815480970dd411981b88003012c000403181760002005c00b006101ce00580728033002c00c40a78016029c000409f8002002c04f401d803a000207bc00b01ed03ae00580ea805f00bc000409d813a00020c8c00b032102ce00580b28127002c04940df8016037a058c00b0162000205fc0bf00010336066800084ef002c1904275850a0002137c46100010996132800084d70cb4000412982520002134c2fd0001099e0058aa884c73aec00042618016424a12fc00b0f4d096e00592ea84b3257c000424f8a820002126c2b1000109263c28000848f201400042458eaa000211fc00b064908f60058316846f3d8c000423586f60002119c00b061907e60fc800084631f2c00042258632000210dcc3d00010226000800b011108661188000842f2094000406f80de0002034c0690001085679980008423409c000420f90c6000208cc1190001081e4948000840b10e40004203914e00020ffce4b0001050e0a1800083fb4cac00041fb90aa00020fac5cd000107be7c9800083db228c00041eb85be00020f3d547000107963ff800083c739b400041e1928e00020efc00b0eed07766d5800083b7447c00041d9a59e00020ebd0b70001016e02d800083ab174400041cf84f200020e3c2750001071631d8000838718e400041b9801632aa0dbc00b055106c600582a48353002c5ec41a780163df20cec00b0541066e0058c668327002c14e40fb801603ea0c0c00b053505fe0058ca882db002c652416180162f720afc00b1711055e005890882ab002c5cc415380160a620a7c00b052d05360058ebe828b002c141411d801627a208dc00b0501045e23f8000822b12440004111892a000207cc499000103d62e9800081c7173c00040d989360002065c00b1a8102e60058c0a816f002c10840ab80162f7a052c00b1661026631e8000812f002c629408f801639ca042c675000101561348000809b013400040438cee0002020c00b1c35006e00581a6802301fc1cc80870196006c001400182da010c00081410086004400581c30362258c0208cbf0002310c13382710075010e0e1804300220412021c001026e002c000829b02f2151c24b81b1002205dc0528196808304d4000c1c300220214020808f000a061c0d58043002e05b408d801b00aa00ec1af8000811f0014020822b030e01140428041002e006c0b6808f06be00ea047c00b010a05b418f8041002e046c23c8099041207dc0a981dd011e01cc0d8803b007210ec170408f80160c7c888808f059e1efc41883bf01f2024a047c6ab0e2501560428041074e0eac05c8055016d02160208085000a025c0718007011e06c4008834902de047c055906523be03648f24097808203fc04781f703e2025c38940d78456061c00b80d70811038e02080e302f2061c07a819b038604cc0cf40f58016069c07f8083008648440d1819f262e0232071c00b01c60a6c02081b103860aa4141811101ea0daa088c00b05360a64099821101fe03ec0b684df007503e607f80fa81c706c40718041023601f603e818681c7070c07186e501f204142a3848f022202940bb4111826607cc052c0a50075041606d819481f301040c3810f01fa0cd40218127011e074c1ca40f58352061a071c011038605240b4854701c605fc08d8257067e17e45d040e385760104002808f030e035c1048161002903860058397011a01ec07e819081bb3a2c125803904ad036e005828300720522000c08f036200040d6906923fa0366220830e81ab04bc0ca40d3826e04f40b840cb80e2030604380e48097196402540bb8cb2064a053c6590181027e32c9476805f1964017409d8cb203d2008c7350021026604f8010812f025c008408f822e0042044c6591e1d01be32c856280d31964180405b8cb2195202ac6950021013632c81b6809716d417f404580ce102201ac08d00f6039a014c3f1016a11c2009c00b0025008600d805b00d2004403780c301b200843958655068600a405e804d2146032c807402980361cac0d6402180b6006c034806f00420044061802901b603640038045009600d409d8144809b1cac0194035817a09e409d813516662c94736863d101642a47de9087213e1ebc0af83a7006a096a025c72b0ca9011609d91868043020c00dc0210e26012c0038021045e011430580bb0036016c06c809d01c202f47dc404b800e008408a4045808a006c00380210412012c173805b01b6029c06c808f00c20ba428482f703ad0126005809c808b0084003852080430124226805b0042037400d80db01b2023c0039265008a03fc08e90ab0096180c0eb82dd0df6047a024c05b00420374226801b014e03640789265009600341a7833302090116022814d069d008600d844d0d1e03e200dc05b0152034c04480a701b2023c016801b004205ac0e24021809a008416e80e2804306040c180490b7e00847878102809b0bb4139401b800e016c06c80db023a05ac01680d3014e023c026819d0036499407f800d056a074402a835505d20c1200dc05b01a6006a026c05b01a60274389800700b6036406d811d01da05ac01680d3014e)))) (q (q (ReplayFast.packedGroup 6 0x20c04980db0222151c5d1882b0102014c36f800d01fe04dc0288123016a0fc419980f108ee087c12e863104c50206040801a80bb006c049809b01b6017405180ff262e08a2051c0530136024c06d807b00b9026e004872b02d101ee0468397026e03fc054807b01fa0642049c1970036026c0298009020a0b340bb854702222e8c0028829105a1f0c410803b012605c40b98345269205f405186df02f2029435581d70dd60e5c04585c5007e002a052c01b0222151c5d1882f10b220b4389860d014a038c0a18275049e13f40808631002a02d423b40a5872e022c284810106a9028e0c682fb2715024e049801b013604140b981112221014e029809b8aa6002402fc72b047d014e082805f00760bec04d838900ba028c02982008147006c0888547174620a440087c30d9a028c0fd8314814705c494e81728137006c02f803b05f604140888547022603fc07e800d002a0e2c00c80a31746026c41487c3100202940be911102e5029600d924f03f6094a051c01b00be065c0ac8257021607f204dc01b0222080407f82392222026a049c0ff02f9017e00d805f0126028c06d81110a8e06ac18a8ba326c607ea02fc0930146017c06d40a38496006c0498117032a05c40cb854717460014414882d1002208406980a3013e05e40f18099014217e4135822102d60702051c005032a05c40bc801b022e151c5d1882d104220a44008433013209642fc807d04d605ac1c040938036024c12580a3022e03fc062817d032a065c1108173134a0754191827a8147024c12580ff02fa025e066801a8127006c06d854701fe024c0ec88291002025c10b93170345025e00d825504ae0464129409381b604dc033c10f01fa023403d8127018a003407f8015030e021c176819101da5452020c533129500260048093008205c413680930012019a049c0ff0036010407c803b0126025c09b89a5105220b493792e725c60034051818d0036497c02781bf0379028e38a80830099025e020809301061c5404b804d0036020c15b80f924be013c0b281bd05b203d45ad40978106010401d812b25c60e1c0ca888502161e1c09680a3033d024e041822d026e05f2020c01b0076010404180ff01fa00341c5801500ca0cbc04b822d0a8e044427180930452095492e80af0dee007a04bc041001a03f400a838b01fe020c05281050082020c07f800d01fa0e2c00a8065014a065401d803d03be025a052c01b007604444d28019105249bc0ee4041803600ec3878009055e0d1c0b880670416151c08884e3041a024c12880410476269498b88290152033a020d44100260102049c01b0a8e10cc0f040678aa61cdc11e403d820e1b04389402781ea076a00cc01b033e068c1fd80d122224c5c1e3819900da021c92e8707004d002e001802101c9002600d8113001600f403385530076024c38784d70a9209bc004819704ae0e341cf8e39101e033c00c81748013006c01e800b00ce024c2a484d700761c3c13780090d96092c0f5839e8127006c114800902f9019e00d803d0016019c0a4822d0d9655ac0e5406780361c5401e81110226002c37792491056177c0ad81330d564f840be403d8036002c39b803b0e1e019c049834b071a0c4436b81950a26044492480d1262e20a41e3807f0492092c13f8355004a00f403c40938e6e024c005822d022600ec0ca81030376009401e8097803607e41218097101e38e40ce4097a4de07740cf409380361cdc005803b0e1e044428c9249026620a40be926f04924c5c38d824b0c6200f40564067856e04cc166405382660632005c06700161cdc01ec13d01a9002e38a800b00ce00f405e81ad00663ee201ec01b0e2a019c005803b007a001494a802102aa1c440618053035a00cc8038faf0882403201ec01b01f20294082400b80ce0034089801328820d3c00580d30209002e0898553252a281c01e86ab0d9204bc0cb8345001609140e180c30495019e38a800d069e025c00980672882061c0778092812f006c006803b0082025c23c80a5020a01d40ba80dd02f200240cc40a580361c5401981130a8e138c02e40978e2a024e94a804c80830014a2085250d86007c01082808037025c06f8041014a06dc04b81450126060408d80ff007603ec0c980fd00a2137c1c5806502a631b400d925f036208c40a740a5812e010404980ab017202dc07f80a508f202c407040b98082025c0a28133030102ae0208097028a036406f80a58082025c0a280ff01f6064c888872702a5025e02080970e5606da04bc041012601d439b8153007606040948192812701041198041010609e40a2404b811a0642020c093008205b4025873702fd012e020809302da020c052832b027601d401d872b0372012c047c70f046901060498131012e02ac0d38097000a06a409a80ff01f600ec047837306be1ad4665831f040602ec0658041066a05ac02a91828157024c09880970352047409a808f00760144032925f04fa1c9c0a6816f1b81025e04180970e6e058204bc0830e5602ac09a8075007604a40af4093827e024c07d80ff02720292049c0930282151405c8139014a06e40cd815700a2025c032916d24be05fa05cc139012602940cd872702fe025c18f8307040a038c06280b88127058c09c809301fe1c9c07d817f2536025a0b1c03b027206e438792e310fe) (q (ReplayFast.packedGroup 6 0x5e002810d00ca005c079816b0142011c0258041003a355c7c680f5013202d2017d575012202cc01d823700b606b49028033009a035402a802f244d03560028533003a469c0b5867d04e6348489d40b3812238a470f80ff1c46036c01d40918076024407f8e232aea06b402b80050002008405480a301660fea048c0050002008407f957501223e5c01d81ad00ae02a40518e91016700cc8fe40918076071400080ff08f2015c0ee80a910fe220c2ef8859001a03f413280bd071602cc0488276818b001405f825b16f200a40628be100021c9c0108bf5035a51045f48057000a0714000802108f2007405480d901462d2c0b5919e818b02fc5bc802904b601bc06284f709f21c9c06a8bf481b303d4132885310ba49bc3fd871d09ea036205fc72b01d61cdc2a98039010609845be8057010600ec06f80bf17c903ae02b8074817f05d40004009817e002204ac0950011006e00486fd003503a629c800881cf09c400440e18492006a06fce8b00350376738800881b707e400d40d9844a006a06bc21b00350356004864b0035034e10c8008819f370400440cd842a002201cc0390035032e493801a8193046400d40c783fe0022062c1fd0035030e0fa801a817b38e400d40bb83de006a05cc1ed003502de0f38008816b079400d40af90ea006a056d3a3003502ae9f4801a814b4c5c00d40a38792006a04ec4330035026e2a4801a8127151c00d4081864e002203ec32b001101ee189800880f3073c0044077838e0022038c373001101be08b801a80bf045400d405d8222006a02ac0f90035014e09d8008806f04fc004403586360022019c35f001100c618e8008805b0c7c004402b86e20022014c37d0011007602a8008801f04e40044003876a0022000c00f000600040c48018801f000c1cb808d001e039c03b806d00c5003e07f8003011a0e5c075859d03bd000e004801d0002003c041800329f50076004801b0002003c0418003003a1c9c07f8141196a046465f401d8036002400080f9035a00ec019835f23fd003e00080030032002409d801b26362cec5938119252a2cd2000c01d00020e5c007807901d5003e007800502d600740008049015a01bc389401d801e000403a8003000a05ac01480e9016a007402980c9122602b400a865700fe00ac4c2822e805300040c7401d8012003c002816b00020e5c01a800300a604fc03f808b16422cd459d8205164d003e03e800181ae0004007805d0062166402f400f80ba00240008003005251a40078005044e0074474803b002a00940168c0106be031a00ec01b022a03d4156803702420094339400f8002195c0578712800311cc00180e9016a11bc27e850507de003c00e805d000200f404e401d81d2007402ec00502d500760c28009042200ec389835f0c220074600400f8036002408a8005044e088c0b58185001e0ab45ff912300760d7c600400f8a0a13f42cc80008007015c02e800300e200140b5806f001e000c038805700ba00140b580ad00df16642b0872700dd01c6001805d00ae017c038800f8012006c08a81310272000c2e2805d00ae00a4237847309fa140c1f180e9221e05742ac800f11b20a02038c057015a015c001805d00bf0014389816b054d000e02f839700e2000c0648079811a022c0dd407180ba015c074818e80bf017c39580090036017c02b8139026200e43938bf3142600a4028405f80ba015c02f800502d6006c004811500760dcc0d68139244a47fc07a835f19fd017e004801b022a015c2a98083036600e401d929502620dcc5f683c9035a03dc90f405d81ae015e09a8008809f04c40044027816a55c200cc009028204d409d8b3680230504004c0270012020c02e80108013017c004807900ad004602787370022002400c800502d6009c10e401980e2006403cc0270012028a00cc01b01fa003407f8071022200241c58015004e00640b3818b01fa013c299800d0076002400a81a100ca497c393816f04fa448415540718012015e0a380278e4e013a00fc01b00ae009a008c04f0e4e013c0048079003600240c38011003e07cc07f93170481007e004813302ed00460048553035e001402780710022007c1a78240803f006c0888009035e269441585df00f6007c3558e6080f7013c00483410145007e027807100fe007c38440798e6e051a02fc737009d0176004829080a702a403c818f01d201f2027c03b0012017c00d8053014a045403d805d0126154c2a381d9026e20ac41692e70e260204355820f0d9213d43668269009e04cc157823b0402139c1a7810106aa0224140405380361834052800500ba024c02980ab0136151c103825d045604dc02280f1016302d400a802b0c5502ae30680a500ba002402f801b0a8e06d410340a58036001403d809300a60e5c04d8111014a04dc054807d005202b4238816b01d202aca3481e903a2084c4c289f28157026c0498137000a014c054807d02d61c4c05580af8c2208ba055c1f10136024c029860b026e02b2052c09b0266024a051c34d03e5026e004805f80be041203dc09b0126020c06d807b00a5026e00d80930106036c088805d0a8e2e8c4158009013603fc04082408137006c049808301b6044402e8547174620ac040809b01fe006c049808301b6044402e8547174620a43e18239249e073204dc01b00ba) (ReplayFast.packedGroup 5 0x64133804f006632fc003860d1886007401580030fc621640048043195a038c00b4007800e15c401181f103ed003623c805d00de000465680391f19001e009800d005a00bc0128006802b004400d800e800f0044007803b0e4e082400a8007003701f401882c701b9005600880050e4e082438981f70d26003408f81c90dbe0d5432b81f1002a05ec2bc80270112027c0454007801e1c9c003801a805f061c016c00d0026008c012c107024a052c19d87110d51008e0088005001e05ac01d87270e26084c0e88049003700dc065803304cd004e002803b003605ac53281d30022003c083812502a21c9c10981d10d1a004c0118071005600dc62140238022003c0e8803704ce097c01982c305e24462009c2fb00c2004c0c184a88037003c00287270032099c0278cbf0c56003c0188072803300dc0074013801e00dc12f40118226003e01d800f0026004459d8019167a0134197801b073e0374047401b801e004c0088b3b00322cf40268b33017201d403c80e7164d00663958013001e2c9400e802300362ccc00c80168037026400d4023801e004c59b805d00222cec0498ba3105a2084103860d0e261aac06e81d68033004c395801880371cac0098019000a003c009872b166e01740088b3b01262e8c4148801015602844178859018e2c840b5802880231cdc002800f00262cdc3938b3d00362ccc000802128822cd40528011002d006e009800f00362c92009c00f0025002e1f1800a802f02a400040138106005c009803b1226316407f8cb501fa01441c58065188600ac0178cbf005a0324056808d0d920692009c005002e020c0098023006a0234043800b0b8a03fc65a8c59004a32fc37c81a4806b020c0538001002e32b407f80971969009604d8511005a1ad49e884448027004c01280628027005c04180ff196a316402a806d00d6029c0518c11006a004c09091ea802f004402e80ff001a03f4028838b00ca005c00e803d18ae0294068808d010e06441e380e5015217141238c54807b00ec07f800d00a203f41c58065002e00ac00e8033005e00f441588350bbe1f9400180e9005a019c05e8cb8807b024c02e8ba3134a32e2017c0830a66497492f803d05e60e148fd806103be030402c401780ba31041fd80a501a244440468087078e311c17980e4801f003c00b40298456061c02280f0802f001405f8039018a00bc00b80010e4e00847138a1301fe00a413b8041014e028c01d826700a200cc013806923f9010600b800100ae02a200bc02f0072005c3938e26802f00bc01c803b00ae03fc006805101fa043400b809f011a019c043894b00c209f476880cf04cd))) (q (ReplayFast.packedGroup 3 0x46358c430212209c9714003800a05ac007800b0002000c1a4804f006e08ac0148c6b0012028436780bb19590036007804f006e3042005c00f009e00dc0018cc08003003c02780050022003c00c803b000e000c660832f001a3044040800b195a000400b8021011e06aca20801f1969002e0078011000a00640068c1100ee00ec0018cc10e1e244c037809d03860384066824d01a6214c44181ab010a201c36b807f0b8a02bc01f800a801b001401d801900063304003816b001a32b40668883100e035c0508028801b0014003816b0032244c004c005016200a2003c053001d000e00780530e4e003c01d800d002a) (q (ReplayFast.packedGroup 2 0x1f407180c30e56001465d929518be05d40198cb3016e3122002c32f011d000e000872b000a000400387370076331c001816b035a00441978c5d08ca074404a400380021cdc48d803b005200240508cb101ae4b540664001801e014c0078001006e013c001807b18d5000e0078003001a002c01d804f006e) (ReplayFast.packedGroup 0 0x1e013c0078001000e01d402f803b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35829 : (runProg 6 (evenMask 217) (s35829,get4 s35829 0) p35829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h70 h78 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s35829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z6851 u94 94),(R u1 Z3 1)⟩,⟨Z1102,Z4678,(R Z7771 u94 94),Z1102⟩,⟨Z1849,(R (R Z5195 u79 79) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z5542 u87 87),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z188,Z3883,Z7072,Z188⟩,⟨Z1226,Z4801,Z1226,Z1226⟩,⟨Z2053,(R (R Z5265 u79 79) u93 93),Z2053,Z2053⟩,⟨(R u128 Z2871 128),(R Z5635 u90 90),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R Z4214 u79 79),Z7465,(R u78 (R u74 Z503 74) 78)⟩,⟨Z1410,Z4879,Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R Z5348 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3090 128),(R Z5738 u93 93),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4460 u90 90),Z7641,(R Z983 u87 87)⟩,⟨Z1582,(R Z4979 u90 90),Z1582,Z1582⟩,⟨(R u113 Z2519 113),(R Z5437 u90 90),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,Z5832,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z6889 u70 70),(R u1 Z42 1)⟩,⟨Z1122,Z4728,Z7798,Z1122⟩,⟨Z1878,(R Z5212 u79 79),Z1878,Z1878⟩,⟨(R u126 Z2774 126),(R Z5569 u87 87),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z300,Z4012,Z7147,Z300⟩,⟨(R Z1252 u87 87),(R Z4821 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2069,(R Z5284 u79 79),Z2069,Z2069⟩,⟨(R u49 Z2902 49),(R Z5662 u93 93),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4252 u79 79),Z7514,(R u74 Z605 74)⟩,⟨Z1427,(R Z4921 u79 79),Z1427,Z1427⟩,⟨(R u107 Z2269 107),(R Z5372 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3244 128),Z5762,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z1000,(R Z4536 u93 93),Z7661,Z1000⟩,⟨(R (R Z1623 u79 79) u87 87),Z4998,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2554 113),(R Z5460 u93 93),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3519,Z5867,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R (R Z6950 u70 70) u94 94),(R u65 Z118 65)⟩,⟨Z1157,Z4750,Z1157,Z1157⟩,⟨Z1962,(R (R Z5229 u79 79) u87 87),Z1962,Z1962⟩,⟨Z2807,(R Z5597 u90 90),Z2807,Z2807⟩⟩,⟨⟨Z353,(R Z4056 u79 79),Z7415,Z353⟩,⟨Z1316,Z4839,Z1316,Z1316⟩,⟨Z2091,(R Z5306 u79 79),Z2091,Z2091⟩,⟨(R u126 Z2983 126),Z5683,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z797 16),Z4342,Z7558,(R u16 Z797 16)⟩,⟨Z1459,(R Z4939 u90 90),Z1459,Z1459⟩,⟨(R u45 Z2309 45),Z5392,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3307 128),Z5782,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z1026,Z4570,Z7694,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5016,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),Z5481,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3570,Z6780,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z166,Z3845,(R (R Z6983 u70 70) u94 94),Z166⟩,⟨Z1205,Z4784,Z1205,Z1205⟩,⟨Z2017,(R (R Z5247 u79 79) u93 93),Z2017,Z2017⟩,⟨Z2846,(R Z5617 u90 90),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),Z4110,Z7445,(R u16 Z370 16)⟩,⟨Z1388,Z4860,Z1388,Z1388⟩,⟨(R Z2178 u10 10),(R (R Z5329 u87 87) u93 93),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u107 Z3045 107),(R Z5712 u93 93),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z921,(R Z4412 u87 87),(R Z7600 u94 94),Z921⟩,⟨Z1521,Z4959,Z1521,Z1521⟩,⟨(R u49 Z2499 49),(R (R Z5418 u87 87) u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3357,Z5803,Z3357,Z3357⟩⟩,⟨⟨Z1057,Z4612,Z7742,Z1057⟩,⟨Z1782,Z5037,Z1782,Z1782⟩,⟨Z2660,Z5507,Z2660,Z2660⟩,⟨Z3616,Z6811,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,Z6857,(R u1 Z18 1)⟩,⟨Z1106,Z4689,(R Z7776 u94 94),Z1106⟩,⟨Z1858,(R Z5199 u79 79),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z5546 u87 87),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z192,Z3974,(R Z7086 u94 94),Z192⟩,⟨Z1240,Z4805,Z1240,Z1240⟩,⟨Z2057,(R Z5270 u79 79),Z2057,Z2057⟩,⟨Z2876,(R Z5640 u90 90),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z522 43),(R Z4222 u79 79),Z7475,(R u43 Z522 43)⟩,⟨Z1414,Z4884,Z1414,Z1414⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5353,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3102,(R Z5744 u93 93),Z3102,Z3102⟩⟩,⟨⟨(R Z988 u87 87),Z4476,Z7646,(R Z988 u87 87)⟩,⟨Z1586,(R Z4983 u90 90),Z1586,Z1586⟩,⟨(R u49 Z2524 49),(R Z5443 u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z5842,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z6933 u70 70),(R u65 Z65 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4737 u87 87),Z7809,(R (R Z1142 u70 70) u94 94)⟩,⟨Z1885,(R Z5216 u79 79),Z1885,Z1885⟩,⟨(R u126 Z2778 126),(R Z5580 u87 87),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z315,Z4026,Z7164,Z315⟩,⟨Z1260,(R Z4826 u90 90),Z1260,Z1260⟩,⟨Z2079,(R Z5289 u79 79),Z2079,Z2079⟩,⟨(R (R Z2942 u105 105) u125 125),Z5666,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u16 Z729 16),Z4274,Z7526,(R u16 Z729 16)⟩,⟨Z1431,(R Z4925 u79 79),Z1431,Z1431⟩,⟨(R u107 Z2273 107),Z5376,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z5767,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z1005,(R Z4544 u93 93),Z7665,Z1005⟩,⟨(R u16 Z1631 16),(R Z5003 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2558 113),Z5466,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R Z6719 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R Z6961 u70 70),(R u65 Z128 65)⟩,⟨Z1161,(R (R Z4771 u79 79) u90 90),Z1161,Z1161⟩,⟨Z1967,(R (R Z5234 u79 79) u87 87),Z1967,Z1967⟩,⟨Z2821,(R (R Z5601 u90 90) u93 93),Z2821,Z2821⟩⟩,⟨⟨Z357,(R Z4072 u90 90),Z7420,Z357⟩,⟨Z1325,Z4845,Z1325,Z1325⟩,⟨Z2095,(R Z5314 u90 90),Z2095,Z2095⟩,⟨Z2999,Z5693,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,Z7574,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1463 u90 90),Z4943,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u45 Z2334 45),Z5399,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z5789,Z3317,Z3317⟩⟩,⟨⟨Z1030,Z4575,(R Z7702 u94 94),Z1030⟩,⟨Z1742,Z5021,Z1742,Z1742⟩,⟨Z2636,Z5490,Z2636,Z2636⟩,⟨Z3578,Z6786,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z174,Z3859,(R (R Z7001 u70 70) u94 94),Z174⟩,⟨Z1210,(R Z4788 u93 93),Z1210,Z1210⟩,⟨Z2029,(R Z5252 u79 79),Z2029,Z2029⟩,⟨Z2853,(R Z5621 u90 90),Z2853,Z2853⟩⟩,⟨⟨Z385,(R Z4190 u79 79),Z7450,Z385⟩,⟨Z1392,Z4864,Z1392,Z1392⟩,⟨(R u74 Z2201 74),(R Z5334 u87 87),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R Z3073 u64 64),(R Z5717 u93 93),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z932,(R Z4430 u90 90),Z7607,Z932⟩,⟨(R (R Z1544 u14 14) u62 62),Z4963,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u113 Z2507 113),(R Z5422 u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z5810,Z3375,Z3375⟩⟩,⟨⟨Z1067,Z4630,Z7746,Z1067⟩,⟨(R u107 Z1815 107),Z5042,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2669,(R (R Z5513 u87 87) u90 90),Z2669,Z2669⟩,⟨Z3632,(R Z6820 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,Z6863,(R u65 Z26 65)⟩,⟨Z1110,Z4696,(R Z7782 u94 94),Z1110⟩,⟨Z1864,(R Z5203 u79 79),Z1864,Z1864⟩,⟨(R Z2756 u62 62),(R Z5552 u87 87),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3986,Z7110,(R u1 Z206 1)⟩,⟨Z1244,Z4809,Z1244,Z1244⟩,⟨Z2061,(R Z5274 u79 79),Z2061,Z2061⟩,⟨(R u128 Z2881 128),(R Z5646 u90 90),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4232 u79 79),Z7484,(R u107 Z558 107)⟩,⟨Z1418,Z4891,Z1418,Z1418⟩,⟨(R u43 Z2245 43),Z5362,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z5753,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z992,Z4498,Z7650,Z992⟩,⟨Z1590,(R Z4987 u90 90),Z1590,Z1590⟩,⟨(R u49 Z2529 49),Z5448,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z5847,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z6937 u70 70) u94 94),Z88⟩,⟨(R (R Z1147 u70 70) u94 94),Z4741,Z7815,(R (R Z1147 u70 70) u94 94)⟩,⟨Z1889,(R Z5221 u79 79),Z1889,Z1889⟩,⟨Z2787,(R Z5588 u90 90),Z2787,Z2787⟩⟩,⟨⟨Z322,Z4031,Z7403,Z322⟩,⟨(R (R Z1304 u73 73) u90 90),(R Z4830 u90 90),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨Z2083,(R Z5295 u79 79),Z2083,Z2083⟩,⟨Z2960,Z5671,Z2960,Z2960⟩⟩,⟨⟨(R u16 Z783 16),Z4304,(R Z7534 u94 94),(R u16 Z783 16)⟩,⟨Z1445,(R Z4929 u79 79),Z1445,Z1445⟩,⟨(R u107 Z2277 107),Z5381,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3296 128),Z5771,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z1009,Z4555,Z7678,Z1009⟩,⟨(R u16 Z1639 16),(R Z5007 u93 93),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2588 49),Z5470,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3545,(R Z6724 u70 70),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z157,Z3825,(R Z6966 u70 70),Z157⟩,⟨Z1165,(R Z4775 u79 79),Z1165,Z1165⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R Z5238 u79 79) u90 90),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨(R Z2835 u87 87),(R Z5608 u90 90),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u16 Z361 16),Z4084,Z7429,(R u16 Z361 16)⟩,⟨Z1360,(R Z4850 u93 93),Z1360,Z1360⟩,⟨Z2099,Z5318,Z2099,Z2099⟩,⟨(R u107 Z3028 107),Z5699,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4378 u87 87) u93 93),(R Z7588 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1468,Z4951,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5405,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3325,Z5793,Z3325,Z3325⟩⟩,⟨⟨Z1034,Z4586,(R Z7733 u94 94),Z1034⟩,⟨Z1769,Z5025,Z1769,Z1769⟩,⟨Z2646,Z5495,Z2646,Z2646⟩,⟨Z3596,Z6794,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z178,Z3863,(R (R Z7005 u70 70) u94 94),Z178⟩,⟨Z1216,Z4792,Z1216,Z1216⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z5257 u79 79),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z2862 u64 64),(R Z5626 u90 90),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4198 u79 79) u87 87),(R Z7455 u94 94),(R (R Z400 u70 70) u80 80)⟩,⟨Z1397,Z4869,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z5339 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3077 u64 64),(R Z5722 u93 93),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z957,(R Z4438 u90 90),Z7619,Z957⟩,⟨Z1574,(R Z4969 u87 87),Z1574,Z1574⟩,⟨(R u113 Z2511 113),(R Z5426 u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z5819,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),Z4640,Z7755,(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨(R u107 Z1828 107),Z5047,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2674,(R (R Z5518 u87 87) u90 90),Z2674,Z2674⟩,⟨Z3649,Z6833,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,Z6871,(R u1 Z36 1)⟩,⟨Z1114,Z4708,(R Z7788 u94 94),Z1114⟩,⟨Z1873,(R (R Z5208 u79 79) u87 87),Z1873,Z1873⟩,⟨(R Z2760 u62 62),(R Z5558 u87 87),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z270,Z4004,Z7134,Z270⟩,⟨(R Z1248 u87 87),(R Z4814 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2065,(R Z5279 u79 79),Z2065,Z2065⟩,⟨Z2885,(R Z5653 u93 93),Z2885,Z2885⟩⟩,⟨⟨(R Z589 u10 10),(R Z4240 u79 79),Z7502,(R Z589 u10 10)⟩,⟨Z1423,Z4897,Z1423,Z1423⟩,⟨(R u43 Z2249 43),(R Z5367 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),Z5757,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z996,(R Z4514 u93 93),(R Z7655 u94 94),Z996⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z4994,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2549 113),(R Z5454 u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,Z5857,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z6941 u70 70),(R u1 Z101 1)⟩,⟨Z1152,Z4745,Z7835,Z1152⟩,⟨Z1944,(R (R Z5225 u79 79) u87 87),Z1944,Z1944⟩,⟨Z2795,(R Z5592 u90 90),Z2795,Z2795⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4040,Z7411,(R (R Z348 u69 69) u79 79)⟩,⟨Z1309,(R Z4834 u90 90),Z1309,Z1309⟩,⟨Z2087,(R Z5300 u79 79),Z2087,Z2087⟩,⟨(R Z2971 u62 62),Z5676,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z787 16),Z4324,Z7541,(R u16 Z787 16)⟩,⟨Z1449,(R Z4933 u79 79),Z1449,Z1449⟩,⟨(R u45 Z2299 45),Z5385,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z5776,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨Z1019,Z4562,Z7685,Z1019⟩,⟨(R u128 Z1658 128),Z5012,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2605 113),Z5476,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3553,Z6740,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z162,Z3829,(R (R Z6973 u70 70) u94 94),Z162⟩,⟨Z1172,(R Z4779 u79 79),Z1172,Z1172⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z5242 u79 79) u90 90),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2840,(R Z5612 u90 90),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4102,Z7436,Z366⟩,⟨Z1382,(R Z4855 u93 93),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5322,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3037 107),(R Z5708 u93 93),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z904,(R Z4392 u87 87),Z7595,Z904⟩,⟨(R Z1489 u13 13),(R Z4955 u93 93),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z5411,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3339,Z5798,Z3339,Z3339⟩⟩,⟨⟨Z1040,Z4600,(R Z7737 u94 94),Z1040⟩,⟨Z1778,Z5031,Z1778,Z1778⟩,⟨Z2651,Z5500,Z2651,Z2651⟩,⟨Z3608,Z6800,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z184,Z3875,(R Z7017 u70 70),Z184⟩,⟨Z1221,Z4796,Z1221,Z1221⟩,⟨Z2049,(R (R Z5261 u79 79) u93 93),Z2049,Z2049⟩,⟨Z2867,(R Z5631 u90 90),Z2867,Z2867⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4206 u79 79),(R Z7459 u94 94),(R (R Z405 u70 70) u80 80)⟩,⟨Z1404,Z4875,Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R Z5344 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3083 128),(R Z5727 u93 93),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z962,(R Z4452 u90 90),Z7633,Z962⟩,⟨Z1578,(R Z4974 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2515 113),(R (R Z5432 u90 90) u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,Z5827,Z3434,Z3434⟩⟩,⟨⟨Z1098,Z4662,Z7761,Z1098⟩,⟨Z1840,Z5053,Z1840,Z1840⟩,⟨Z2678,(R Z5529 u87 87),Z2678,Z2678⟩,⟨Z3656,Z6843,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R Z6852 u94 94),(R u1 Z4 1)⟩,⟨Z1103,Z4680,(R Z7772 u94 94),Z1103⟩,⟨Z1850,(R Z5196 u79 79),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z5543 u87 87),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z189,Z3884,(R Z7073 u94 94),Z189⟩,⟨Z1227,(R Z4802 u93 93),Z1227,Z1227⟩,⟨Z2054,(R (R Z5267 u79 79) u93 93),Z2054,Z2054⟩,⟨Z2872,(R Z5637 u90 90),Z2872,Z2872⟩⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),(R Z4216 u79 79),Z7466,(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨Z1411,Z4880,Z1411,Z1411⟩,⟨(R u107 Z2238 107),(R Z5349 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3091 128),(R Z5739 u93 93),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4466 u90 90),(R Z7643 u94 94),(R Z984 u87 87)⟩,⟨Z1583,(R (R Z4980 u90 90) u93 93),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R Z5438 u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,Z5834,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R (R Z6892 u70 70) u94 94),(R u1 Z45 1)⟩,⟨Z1125,(R Z4734 u79 79),Z7800,Z1125⟩,⟨Z1879,(R Z5213 u79 79),Z1879,Z1879⟩,⟨(R u126 Z2775 126),(R Z5572 u87 87),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z308,Z4016,Z7149,Z308⟩,⟨Z1254,(R Z4822 u87 87),Z1254,Z1254⟩,⟨Z2072,(R Z5286 u79 79),Z2072,Z2072⟩,⟨(R u113 Z2921 113),Z5663,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z606 74),Z4254,(R Z7522 u94 94),(R u74 Z606 74)⟩,⟨Z1428,(R Z4922 u79 79),Z1428,Z1428⟩,⟨(R u107 Z2270 107),Z5373,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3246 128),Z5763,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z1002,(R Z4538 u93 93),Z7662,Z1002⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z4999,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2555 113),(R Z5461 u93 93),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3524,Z5870,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R Z6954 u70 70),(R u65 Z125 65)⟩,⟨Z1158,(R Z4768 u79 79),Z1158,Z1158⟩,⟨Z1964,(R (R Z5230 u79 79) u87 87),Z1964,Z1964⟩,⟨Z2809,(R (R Z5598 u90 90) u93 93),Z2809,Z2809⟩⟩,⟨⟨Z354,Z4062,Z7417,Z354⟩,⟨Z1318,Z4841,Z1318,Z1318⟩,⟨Z2092,(R Z5307 u79 79),Z2092,Z2092⟩,⟨(R u126 Z2984 126),Z5686,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R Z7569 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1460 u90 90),Z4940,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5393,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u128 Z3308 128),Z5783,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z1027,Z4572,Z7695,Z1027⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5017,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,Z5483,Z2626,Z2626⟩,⟨Z3572,Z6783,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z167,Z3849,(R (R Z6992 u70 70) u94 94),Z167⟩,⟨Z1206,(R Z4785 u87 87),Z1206,Z1206⟩,⟨Z2018,(R Z5248 u79 79),Z2018,Z2018⟩,⟨Z2847,(R Z5618 u90 90),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),Z4112,Z7447,(R u16 Z371 16)⟩,⟨Z1389,Z4861,Z1389,Z1389⟩,⟨(R Z2179 u10 10),(R Z5330 u87 87),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨Z3047,(R Z5713 u93 93),Z3047,Z3047⟩⟩,⟨⟨Z922,(R Z4420 u87 87),(R Z7601 u94 94),Z922⟩,⟨Z1524,Z4960,Z1524,Z1524⟩,⟨(R u49 Z2500 49),(R Z5419 u87 87),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3359,Z5806,Z3359,Z3359⟩⟩,⟨⟨Z1063,Z4624,Z7743,Z1063⟩,⟨Z1784,Z5038,Z1784,Z1784⟩,⟨Z2662,(R (R Z5509 u87 87) u90 90),Z2662,Z2662⟩,⟨Z3617,Z6812,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,Z6858,(R u65 Z19 65)⟩,⟨Z1107,Z4691,(R Z7777 u94 94),Z1107⟩,⟨Z1859,(R Z5200 u79 79),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z5547 u87 87),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z193,Z3976,(R Z7098 u94 94),Z193⟩,⟨Z1241,Z4806,Z1241,Z1241⟩,⟨Z2058,(R Z5271 u79 79),Z2058,Z2058⟩,⟨(R u128 Z2877 128),(R Z5642 u90 90),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4224 u79 79),Z7477,(R u43 Z531 43)⟩,⟨Z1415,Z4888,Z1415,Z1415⟩,⟨Z2242,Z5357,Z2242,Z2242⟩,⟨(R u45 Z3117 45),(R Z5746 u93 93),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z989,Z4492,Z7647,Z989⟩,⟨Z1587,(R Z4984 u90 90),Z1587,Z1587⟩,⟨(R u49 Z2525 49),Z5444,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z5843,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3759,(R Z6934 u70 70),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1143 u94 94),(R Z4738 u90 90),Z7810,(R Z1143 u94 94)⟩,⟨Z1886,(R Z5217 u79 79),Z1886,Z1886⟩,⟨Z2779,(R Z5581 u87 87),Z2779,Z2779⟩⟩,⟨⟨Z318,Z4028,Z7399,Z318⟩,⟨Z1261,(R (R Z4827 u90 90) u93 93),Z1261,Z1261⟩,⟨Z2080,(R Z5291 u79 79),Z2080,Z2080⟩,⟨Z2946,Z5667,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z732 16),Z4294,(R Z7531 u94 94),(R u16 Z732 16)⟩,⟨Z1432,(R (R Z4926 u79 79) u93 93),Z1432,Z1432⟩,⟨(R u107 Z2274 107),Z5377,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z5768,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z1006,(R Z4550 u93 93),Z7673,Z1006⟩,⟨(R u16 Z1633 16),(R Z5004 u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2575,Z5467,Z2575,Z2575⟩,⟨Z3540,(R Z6721 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R (R Z6962 u70 70) u94 94),(R u65 Z130 65)⟩,⟨Z1162,(R Z4772 u79 79),Z1162,Z1162⟩,⟨Z1969,(R (R Z5235 u79 79) u90 90),Z1969,Z1969⟩,⟨Z2827,(R (R Z5602 u90 90) u93 93),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z358 16),(R Z4078 u93 93),Z7424,(R u16 Z358 16)⟩,⟨(R Z1330 u10 10),Z4846,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2096,Z5315,Z2096,Z2096⟩,⟨(R u43 Z3005 43),Z5694,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4368,Z7576,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1464,Z4947,Z1464,Z1464⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5400,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,Z5790,Z3318,Z3318⟩⟩,⟨⟨Z1031,Z4576,(R Z7703 u94 94),Z1031⟩,⟨Z1754,Z5022,Z1754,Z1754⟩,⟨Z2639,Z5491,Z2639,Z2639⟩,⟨Z3579,Z6787,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z3860,(R (R Z7002 u70 70) u94 94),Z175⟩,⟨Z1211,Z4789,Z1211,Z1211⟩,⟨Z2032,(R Z5253 u79 79),Z2032,Z2032⟩,⟨Z2856,(R Z5622 u90 90),Z2856,Z2856⟩⟩,⟨⟨Z386,(R Z4192 u79 79),Z7451,Z386⟩,⟨Z1393,Z4865,Z1393,Z1393⟩,⟨(R (R Z2202 u105 105) u110 110),(R Z5335 u87 87),(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,⟨(R Z3074 u64 64),(R Z5719 u93 93),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4432 u90 90),Z7609,(R Z933 u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),Z4965,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u113 Z2508 113),(R Z5423 u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,Z5811,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),Z4632,Z7748,(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨(R u107 Z1818 107),Z5043,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2670,(R (R Z5514 u87 87) u90 90),Z2670,Z2670⟩,⟨Z3633,Z6821,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,Z6865,(R u65 Z27 65)⟩,⟨Z1111,Z4698,(R Z7783 u94 94),Z1111⟩,⟨Z1866,(R Z5204 u79 79),Z1866,Z1866⟩,⟨Z2757,(R Z5554 u87 87),Z2757,Z2757⟩⟩,⟨⟨Z263,Z3988,Z7112,Z263⟩,⟨Z1245,Z4810,Z1245,Z1245⟩,⟨Z2062,(R Z5276 u79 79),Z2062,Z2062⟩,⟨Z2882,(R Z5647 u90 90),Z2882,Z2882⟩⟩,⟨⟨Z565,(R Z4234 u79 79),(R Z7492 u94 94),Z565⟩,⟨Z1419,Z4893,Z1419,Z1419⟩,⟨(R u43 Z2246 43),(R Z5363 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z5754,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z993,Z4500,(R Z7652 u94 94),Z993⟩,⟨Z1591,(R Z4988 u90 90),Z1591,Z1591⟩,⟨(R u49 Z2530 49),Z5449,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z5853,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z6938 u70 70),(R u1 Z89 1)⟩,⟨Z1149,Z4742,Z7818,Z1149⟩,⟨(R u45 Z1892 45),(R (R (R Z5222 u79 79) u87 87) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2790,(R Z5589 u90 90),Z2790,Z2790⟩⟩,⟨⟨Z323,Z4032,Z7405,Z323⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R Z4831 u90 90),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨Z2084,(R Z5297 u79 79),Z2084,Z2084⟩,⟨Z2961,Z5672,Z2961,Z2961⟩⟩,⟨⟨(R u16 Z784 16),(R Z4316 u87 87),(R Z7535 u94 94),(R u16 Z784 16)⟩,⟨Z1446,(R Z4930 u79 79),Z1446,Z1446⟩,⟨(R u107 Z2278 107),Z5382,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u128 Z3299 128),Z5773,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z1016,Z4556,Z7679,Z1016⟩,⟨(R u16 Z1642 16),(R Z5008 u93 93),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2602 113),Z5472,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,(R Z6725 u70 70),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z6967 u70 70),Z159⟩,⟨Z1166,(R Z4776 u79 79),Z1166,Z1166⟩,⟨(R (R Z1992 u70 70) u101 101),(R (R Z5239 u79 79) u90 90),(R (R Z1992 u70 70) u101 101),(R (R Z1992 u70 70) u101 101)⟩,⟨(R Z2836 u87 87),(R Z5609 u90 90),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z363,Z4088,Z7430,Z363⟩,⟨Z1362,(R Z4851 u93 93),Z1362,Z1362⟩,⟨Z2100,Z5319,Z2100,Z2100⟩,⟨(R u107 Z3031 107),Z5701,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z883,(R Z4382 u87 87),Z7589,Z883⟩,⟨Z1471,(R Z4952 u87 87),Z1471,Z1471⟩,⟨Z2435,Z5407,Z2435,Z2435⟩,⟨Z3328,Z5795,Z3328,Z3328⟩⟩,⟨⟨Z1036,Z4588,(R Z7734 u94 94),Z1036⟩,⟨Z1770,Z5026,Z1770,Z1770⟩,⟨Z2647,Z5496,Z2647,Z2647⟩,⟨Z3598,Z6796,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z179,Z3864,(R (R Z7006 u70 70) u94 94),Z179⟩,⟨Z1217,Z4793,Z1217,Z1217⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R Z5258 u79 79) u93 93),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R Z2864 u64 64),(R Z5627 u90 90),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4200 u79 79) u87 87),(R Z7456 u94 94),(R (R Z401 u70 70) u80 80)⟩,⟨Z1398,Z4870,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R (R Z5341 u90 90) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3078 u64 64),(R Z5724 u93 93),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z958,(R Z4440 u90 90),Z7623,Z958⟩,⟨Z1575,(R Z4970 u87 87),Z1575,Z1575⟩,⟨(R u113 Z2512 113),(R Z5427 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,Z5823,Z3388,Z3388⟩⟩,⟨⟨Z1095,Z4648,Z7756,Z1095⟩,⟨(R u107 Z1830 107),Z5048,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2675,(R (R Z5520 u87 87) u90 90),Z2675,Z2675⟩,⟨Z3652,(R Z6839 u94 94),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,Z6872,(R u1 Z38 1)⟩,⟨Z1115,Z4710,(R Z7791 u94 94),Z1115⟩,⟨Z1874,(R (R Z5209 u79 79) u90 90),Z1874,Z1874⟩,⟨(R u126 Z2768 126),(R Z5561 u87 87),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4006 u93 93),(R Z7137 u94 94),(R Z271 u14 14)⟩,⟨(R Z1249 u87 87),(R (R Z4815 u87 87) u93 93),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2066,(R Z5280 u79 79),Z2066,Z2066⟩,⟨(R u128 Z2886 128),(R Z5655 u93 93),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4242 u79 79),Z7504,(R u74 Z593 74)⟩,⟨Z1424,Z4898,Z1424,Z1424⟩,⟨(R u43 Z2250 43),(R Z5368 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3235 u64 64),Z5758,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z997,(R Z4516 u93 93),(R Z7656 u94 94),Z997⟩,⟨(R (R Z1620 u87 87) u93 93),Z4995,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),(R Z5455 u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,Z5859,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z6942 u70 70),(R u65 Z115 65)⟩,⟨Z1153,Z4746,Z7837,Z1153⟩,⟨Z1949,(R (R Z5226 u79 79) u87 87),Z1949,Z1949⟩,⟨Z2796,(R Z5593 u90 90),Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),Z4046,Z7412,(R (R Z349 u69 69) u87 87)⟩,⟨Z1311,(R Z4835 u90 90),Z1311,Z1311⟩,⟨Z2088,(R Z5302 u79 79),Z2088,Z2088⟩,⟨(R Z2972 u62 62),Z5679,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u16 Z794 16),Z4330,Z7543,(R u16 Z794 16)⟩,⟨Z1456,(R Z4934 u79 79),Z1456,Z1456⟩,⟨(R u45 Z2300 45),Z5387,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z5778,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z1020,Z4564,(R Z7688 u94 94),Z1020⟩,⟨(R u128 Z1660 128),Z5013,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2613 113),Z5477,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3563,Z6742,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R Z6974 u70 70),Z163⟩,⟨Z1173,(R Z4780 u79 79),Z1173,Z1173⟩,⟨Z1996,(R (R Z5243 u79 79) u90 90),Z1996,Z1996⟩,⟨Z2841,(R Z5613 u90 90),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z367 16),Z4104,Z7441,(R u16 Z367 16)⟩,⟨Z1383,(R Z4856 u93 93),Z1383,Z1383⟩,⟨Z2155,Z5323,Z2155,Z2155⟩,⟨(R u107 Z3041 107),(R Z5709 u93 93),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z905,(R Z4400 u87 87),(R Z7597 u94 94),Z905⟩,⟨(R Z1490 u13 13),Z4956,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u49 Z2490 49),Z5412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z5799,Z3351,Z3351⟩⟩,⟨⟨Z1041,Z4602,(R Z7738 u94 94),Z1041⟩,⟨Z1779,Z5032,Z1779,Z1779⟩,⟨Z2652,Z5502,Z2652,Z2652⟩,⟨Z3613,Z6801,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z185,Z3880,(R Z7023 u70 70),Z185⟩,⟨Z1222,Z4798,Z1222,Z1222⟩,⟨Z2050,(R (R Z5262 u79 79) u93 93),Z2050,Z2050⟩,⟨(R u128 Z2868 128),(R Z5632 u90 90),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),(R Z4208 u79 79),Z7462,(R (R Z429 u10 10) u13 13)⟩,⟨Z1407,Z4876,Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z5345 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3085 128),(R Z5728 u93 93),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z970,(R Z4454 u90 90),(R Z7634 u94 94),Z970⟩,⟨Z1579,(R Z4975 u87 87),Z1579,Z1579⟩,⟨(R u113 Z2516 113),(R Z5433 u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,Z5828,Z3437,Z3437⟩⟩,⟨⟨Z1099,Z4664,Z7764,Z1099⟩,⟨Z1841,Z5055,Z1841,Z1841⟩,⟨Z2679,(R (R Z5532 u87 87) u93 93),Z2679,Z2679⟩,⟨Z3658,(R Z6848 u94 94),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R Z6853 u94 94),(R u1 Z8 1)⟩,⟨Z1104,Z4682,(R Z7773 u94 94),Z1104⟩,⟨Z1853,(R (R Z5197 u79 79) u93 93),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z5544 u87 87),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z190,Z3885,Z7074,Z190⟩,⟨Z1238,Z4803,Z1238,Z1238⟩,⟨Z2055,(R Z5268 u79 79),Z2055,Z2055⟩,⟨(R u128 Z2874 128),(R Z5638 u90 90),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z512,(R Z4218 u79 79),Z7469,Z512⟩,⟨Z1412,Z4882,Z1412,Z1412⟩,⟨(R u107 Z2239 107),(R Z5351 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3095 128),(R Z5742 u93 93),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4468 u90 90),Z7644,(R Z985 u87 87)⟩,⟨Z1584,(R Z4981 u90 90),Z1584,Z1584⟩,⟨Z2522,(R Z5439 u90 90),Z2522,Z2522⟩,⟨Z3464,Z5836,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3739,(R Z6893 u70 70),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1128,Z4735,Z7803,Z1128⟩,⟨Z1882,(R Z5214 u79 79),Z1882,Z1882⟩,⟨Z2776,(R Z5577 u87 87),Z2776,Z2776⟩⟩,⟨⟨Z309,Z4020,Z7152,Z309⟩,⟨Z1255,(R Z4823 u87 87),Z1255,Z1255⟩,⟨Z2076,(R Z5287 u79 79),Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z5664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z607 74),Z4256,Z7523,(R u74 Z607 74)⟩,⟨Z1429,(R (R Z4923 u79 79) u87 87),Z1429,Z1429⟩,⟨(R u107 Z2271 107),Z5374,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3263 u111 111) u125 125),Z5764,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z1003,(R Z4540 u93 93),Z7663,Z1003⟩,⟨Z1625,Z5001,Z1625,Z1625⟩,⟨(R u113 Z2556 113),Z5464,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3525,(R Z6713 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z6959 u70 70),(R u65 Z126 65)⟩,⟨Z1159,(R Z4769 u79 79),Z1159,Z1159⟩,⟨Z1965,(R (R Z5231 u79 79) u87 87),Z1965,Z1965⟩,⟨Z2810,(R (R Z5599 u90 90) u93 93),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z355 16),Z4064,Z7418,(R u16 Z355 16)⟩,⟨Z1320,Z4843,Z1320,Z1320⟩,⟨Z2093,(R Z5309 u79 79),Z2093,Z2093⟩,⟨(R u126 Z2989 126),Z5687,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,Z7570,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1461 u90 90),(R Z4941 u93 93),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2330 45),Z5394,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3309 128),Z5785,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z1028,Z4573,(R Z7697 u94 94),Z1028⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5018,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z5484,Z2628,Z2628⟩,⟨Z3574,(R Z6784 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,Z3854,(R Z6993 u70 70),Z172⟩,⟨Z1208,(R Z4786 u90 90),Z1208,Z1208⟩,⟨Z2020,(R Z5249 u79 79),Z2020,Z2020⟩,⟨Z2850,(R Z5619 u90 90),Z2850,Z2850⟩⟩,⟨⟨Z372,Z4118,Z7448,Z372⟩,⟨Z1390,Z4862,Z1390,Z1390⟩,⟨(R u74 Z2196 74),(R Z5332 u87 87),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨Z3052,(R Z5714 u93 93),Z3052,Z3052⟩⟩,⟨⟨(R Z930 u90 90),(R Z4424 u90 90),(R Z7602 u94 94),(R Z930 u90 90)⟩,⟨Z1530,Z4961,Z1530,Z1530⟩,⟨(R u49 Z2505 49),(R (R Z5420 u87 87) u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,Z5807,Z3372,Z3372⟩⟩,⟨⟨Z1064,Z4626,Z7744,Z1064⟩,⟨(R u43 Z1789 43),Z5039,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,(R (R (R Z5510 u87 87) u90 90) u93 93),Z2664,Z2664⟩,⟨Z3619,Z6813,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z6859,(R u65 Z22 65)⟩,⟨Z1108,Z4692,(R Z7778 u94 94),Z1108⟩,⟨Z1862,(R Z5201 u79 79),Z1862,Z1862⟩,⟨Z2734,(R Z5548 u87 87),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R Z3982 u79 79),Z7102,(R u1 Z195 1)⟩,⟨Z1242,Z4807,Z1242,Z1242⟩,⟨Z2059,(R Z5272 u79 79),Z2059,Z2059⟩,⟨Z2879,(R Z5643 u90 90),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z547 107),(R Z4228 u79 79),Z7479,(R u107 Z547 107)⟩,⟨Z1416,Z4889,Z1416,Z1416⟩,⟨(R u43 Z2243 43),Z5358,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),(R Z5747 u93 93),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z990,Z4494,Z7648,Z990⟩,⟨Z1588,(R Z4985 u90 90),Z1588,Z1588⟩,⟨(R u49 Z2526 49),Z5445,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z5844,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3760,(R Z6935 u70 70),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4739,Z7812,(R (R Z1145 u70 70) u94 94)⟩,⟨Z1887,(R Z5218 u79 79),Z1887,Z1887⟩,⟨(R u126 Z2780 126),(R Z5585 u87 87),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z320,Z4029,Z7401,Z320⟩,⟨Z1276,(R Z4828 u90 90),Z1276,Z1276⟩,⟨Z2081,(R Z5293 u79 79),Z2081,Z2081⟩,⟨Z2949,Z5668,Z2949,Z2949⟩⟩,⟨⟨(R Z750 u13 13),Z4296,(R Z7532 u94 94),(R Z750 u13 13)⟩,⟨Z1433,(R Z4927 u79 79),Z1433,Z1433⟩,⟨(R u107 Z2275 107),Z5378,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z5769,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨Z1007,Z4553,Z7674,Z1007⟩,⟨Z1636,(R Z5005 u93 93),Z1636,Z1636⟩,⟨(R u49 Z2576 49),Z5468,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3542,(R (R Z6722 u70 70) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3816,(R Z6963 u70 70),Z139⟩,⟨Z1163,(R (R Z4773 u79 79) u93 93),Z1163,Z1163⟩,⟨Z1981,(R (R (R Z5236 u79 79) u90 90) u93 93),Z1981,Z1981⟩,⟨Z2830,(R (R Z5603 u90 90) u93 93),Z2830,Z2830⟩⟩,⟨⟨Z359,(R Z4080 u93 93),(R Z7425 u94 94),Z359⟩,⟨(R Z1331 u10 10),Z4848,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2097,(R Z5316 u93 93),Z2097,Z2097⟩,⟨(R u43 Z3009 43),Z5697,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4370 u87 87) u90 90),(R Z7579 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1465 u90 90),Z4948,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5403,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3320,Z5791,Z3320,Z3320⟩⟩,⟨⟨Z1032,Z4578,Z7706,Z1032⟩,⟨Z1755,Z5023,Z1755,Z1755⟩,⟨Z2642,Z5493,Z2642,Z2642⟩,⟨Z3589,Z6788,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z176,Z3861,(R (R Z7003 u70 70) u94 94),Z176⟩,⟨Z1212,Z4790,Z1212,Z1212⟩,⟨Z2041,(R Z5254 u79 79),Z2041,Z2041⟩,⟨Z2859,(R Z5624 u90 90),Z2859,Z2859⟩⟩,⟨⟨Z389,(R Z4194 u79 79),(R Z7453 u94 94),Z389⟩,⟨Z1394,Z4867,Z1394,Z1394⟩,⟨(R u43 Z2211 43),(R Z5336 u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3075 u64 64),(R Z5720 u93 93),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4434 u90 90),Z7610,(R Z934 u90 90)⟩,⟨Z1572,(R (R Z4966 u87 87) u90 90),Z1572,Z1572⟩,⟨(R u113 Z2509 113),(R Z5424 u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z5813,Z3382,Z3382⟩⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z4636,Z7749,(R (R Z1091 u69 69) u87 87)⟩,⟨(R u107 Z1819 107),Z5044,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2671,(R (R Z5516 u87 87) u90 90),Z2671,Z2671⟩,⟨Z3635,Z6823,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3713,Z6869,(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1112,Z4700,(R Z7784 u94 94),Z1112⟩,⟨Z1867,(R Z5205 u79 79),Z1867,Z1867⟩,⟨(R Z2758 u62 62),(R Z5555 u87 87),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z268 u14 14),(R Z3998 u90 90),Z7120,(R Z268 u14 14)⟩,⟨Z1246,Z4812,Z1246,Z1246⟩,⟨Z2063,(R Z5277 u79 79),Z2063,Z2063⟩,⟨(R u128 Z2883 128),(R Z5649 u90 90),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4236 u79 79),Z7493,(R u16 Z570 16)⟩,⟨Z1420,Z4894,Z1420,Z1420⟩,⟨(R u43 Z2247 43),(R Z5364 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,Z5755,Z3211,Z3211⟩⟩,⟨⟨Z994,Z4504,(R Z7653 u94 94),Z994⟩,⟨Z1592,(R Z4990 u90 90),Z1592,Z1592⟩,⟨(R u49 Z2531 49),Z5451,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,Z5854,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z6939 u70 70),(R u1 Z91 1)⟩,⟨Z1150,Z4743,Z7833,Z1150⟩,⟨(R u45 Z1898 45),(R (R Z5223 u79 79) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2792,(R Z5590 u90 90),Z2792,Z2792⟩⟩,⟨⟨Z333,Z4036,Z7406,Z333⟩,⟨(R (R Z1306 u73 73) u93 93),(R Z4832 u90 90),(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,⟨Z2085,(R Z5298 u79 79),Z2085,Z2085⟩,⟨Z2962,Z5674,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z785 16),(R Z4320 u90 90),(R Z7536 u94 94),(R u16 Z785 16)⟩,⟨Z1447,(R Z4931 u79 79),Z1447,Z1447⟩,⟨(R u45 Z2297 45),Z5383,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z5774,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z1017,Z4558,Z7682,Z1017⟩,⟨(R Z1647 u64 64),(R Z5009 u93 93),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2603 113),Z5473,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3547,Z6736,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3827,(R Z6968 u70 70),Z160⟩,⟨Z1167,(R Z4777 u79 79),Z1167,Z1167⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R Z5240 u79 79) u90 90),(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,⟨(R Z2837 u87 87),(R Z5610 u90 90),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z364 16),Z4092,Z7434,(R u16 Z364 16)⟩,⟨Z1371,(R Z4853 u93 93),Z1371,Z1371⟩,⟨Z2101,Z5320,Z2101,Z2101⟩,⟨(R u107 Z3033 107),Z5702,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z894,(R Z4384 u87 87),Z7591,Z894⟩,⟨Z1477,(R Z4953 u90 90),Z1477,Z1477⟩,⟨(R Z2456 u64 64),Z5408,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3335,Z5796,Z3335,Z3335⟩⟩,⟨⟨Z1038,Z4592,(R Z7735 u94 94),Z1038⟩,⟨Z1771,Z5028,Z1771,Z1771⟩,⟨Z2648,Z5498,Z2648,Z2648⟩,⟨Z3601,(R Z6797 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z180,Z3866,(R (R Z7007 u70 70) u94 94),Z180⟩,⟨Z1219,Z4794,Z1219,Z1219⟩,⟨(R Z2047 u111 111),(R (R Z5259 u79 79) u93 93),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2865 u64 64),(R Z5628 u90 90),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4202 u79 79) u90 90),(R Z7457 u94 94),(R Z402 u70 70)⟩,⟨Z1399,Z4871,Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R Z5342 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3079 128),(R Z5725 u93 93),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z959,(R Z4448 u90 90),Z7624,Z959⟩,⟨Z1576,(R Z4972 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2513 113),(R Z5428 u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3401,Z5824,Z3401,Z3401⟩⟩,⟨⟨Z1096,Z4652,Z7757,Z1096⟩,⟨Z1833,Z5050,Z1833,Z1833⟩,⟨Z2676,(R (R Z5521 u87 87) u93 93),Z2676,Z2676⟩,⟨Z3653,Z6841,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3721,Z6874,(R u1 Z39 1)⟩,⟨Z1117,Z4712,(R Z7792 u94 94),Z1117⟩,⟨Z1875,(R Z5210 u79 79),Z1875,Z1875⟩,⟨(R u126 Z2769 126),(R Z5563 u87 87),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4008 u93 93),(R Z7141 u94 94),(R Z272 u14 14)⟩,⟨(R Z1250 u87 87),(R Z4816 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2067,(R Z5281 u79 79),Z2067,Z2067⟩,⟨Z2889,(R Z5657 u93 93),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z594 74),(R Z4244 u79 79),Z7507,(R u74 Z594 74)⟩,⟨Z1425,Z4900,Z1425,Z1425⟩,⟨(R u43 Z2251 43),(R Z5369 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3236 u64 64),Z5760,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z998,(R Z4532 u93 93),(R Z7658 u94 94),Z998⟩,⟨(R (R Z1621 u79 79) u93 93),Z4996,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2551 113),(R Z5458 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z5863,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z6943 u70 70),(R u65 Z116 65)⟩,⟨Z1154,Z4747,Z7843,Z1154⟩,⟨Z1956,(R (R Z5227 u79 79) u87 87),Z1956,Z1956⟩,⟨Z2797,(R Z5594 u90 90),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),Z4048,Z7413,(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1312,(R Z4837 u90 90),Z1312,Z1312⟩,⟨Z2089,(R Z5303 u79 79),Z2089,Z2089⟩,⟨(R u126 Z2973 126),Z5681,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z795 16),Z4332,Z7552,(R u16 Z795 16)⟩,⟨Z1457,(R Z4936 u79 79),Z1457,Z1457⟩,⟨(R u45 Z2306 45),Z5389,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z5779,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z1021,Z4566,Z7689,Z1021⟩,⟨(R u128 Z1669 128),Z5014,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2614 113),Z5478,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3564,Z6745,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3831,(R Z6976 u70 70),Z164⟩,⟨Z1201,(R Z4781 u79 79),Z1201,Z1201⟩,⟨Z2003,(R (R Z5244 u79 79) u90 90),Z2003,Z2003⟩,⟨Z2843,(R Z5614 u90 90),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z368 16),Z4106,Z7442,(R u16 Z368 16)⟩,⟨Z1385,(R Z4858 u93 93),Z1385,Z1385⟩,⟨Z2176,Z5324,Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z5710 u93 93),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z906,(R Z4404 u87 87),(R Z7598 u94 94),Z906⟩,⟨(R Z1492 u13 13),Z4957,(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨(R u49 Z2491 49),Z5414,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,Z5801,Z3352,Z3352⟩⟩,⟨⟨Z1042,Z4604,(R Z7739 u94 94),Z1042⟩,⟨Z1780,Z5033,Z1780,Z1780⟩,⟨Z2653,Z5503,Z2653,Z2653⟩,⟨Z3614,Z6803,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z186,Z3881,(R Z7027 u70 70),Z186⟩,⟨Z1223,(R Z4799 u87 87),Z1223,Z1223⟩,⟨Z2051,(R (R Z5263 u79 79) u93 93),Z2051,Z2051⟩,⟨Z2869,(R Z5633 u90 90),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R (R Z4210 u79 79) u93 93),Z7463,(R u78 (R u74 Z496 74) 78)⟩,⟨Z1408,Z4877,Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R Z5346 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3087,(R Z5731 u93 93),Z3087,Z3087⟩⟩,⟨⟨Z971,(R Z4456 u90 90),Z7635,Z971⟩,⟨Z1580,(R Z4976 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2517 113),(R Z5434 u90 90),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,Z5829,Z3439,Z3439⟩⟩,⟨⟨Z1100,Z4674,(R Z7769 u94 94),Z1100⟩,⟨Z1844,(R Z5193 u79 79),Z1844,Z1844⟩,⟨Z2680,(R (R Z5537 u87 87) u93 93),Z2680,Z2680⟩,⟨Z3672,(R Z6849 u94 94),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z6856,(R u1 Z11 1)⟩,⟨Z1105,Z4684,(R Z7774 u94 94),Z1105⟩,⟨Z1856,(R Z5198 u79 79),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z5545 u87 87),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,Z3886,Z7079,Z191⟩,⟨Z1239,Z4804,Z1239,Z1239⟩,⟨Z2056,(R Z5269 u79 79),Z2056,Z2056⟩,⟨(R u128 Z2875 128),(R Z5639 u90 90),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4220 u79 79),Z7474,(R u43 Z519 43)⟩,⟨Z1413,Z4883,Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R Z5352 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3096 128),(R Z5743 u93 93),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z986,Z4474,Z7645,Z986⟩,⟨Z1585,(R Z4982 u90 90),Z1585,Z1585⟩,⟨(R u49 Z2523 49),(R Z5442 u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z5838,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z6895 u70 70),(R u65 Z64 65)⟩,⟨Z1134,Z4736,Z7805,Z1134⟩,⟨Z1884,(R Z5215 u79 79),Z1884,Z1884⟩,⟨(R u126 Z2777 126),(R Z5578 u87 87),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z310,Z4024,Z7158,Z310⟩,⟨Z1258,(R Z4825 u87 87),Z1258,Z1258⟩,⟨Z2077,(R Z5288 u79 79),Z2077,Z2077⟩,⟨(R u113 Z2934 113),Z5665,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4264 u90 90),Z7525,(R Z616 u80 80)⟩,⟨Z1430,(R (R Z4924 u79 79) u90 90),Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z5375,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z5765,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z1004,(R Z4542 u93 93),Z7664,Z1004⟩,⟨(R u16 Z1628 16),(R Z5002 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2557 113),Z5465,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R Z6716 u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R Z6960 u70 70),(R u65 Z127 65)⟩,⟨Z1160,(R (R Z4770 u79 79) u87 87),Z1160,Z1160⟩,⟨Z1966,(R (R Z5232 u79 79) u87 87),Z1966,Z1966⟩,⟨Z2816,(R (R Z5600 u90 90) u93 93),Z2816,Z2816⟩⟩,⟨⟨Z356,(R Z4070 u90 90),Z7419,Z356⟩,⟨Z1322,Z4844,Z1322,Z1322⟩,⟨Z2094,(R Z5311 u79 79),Z2094,Z2094⟩,⟨(R Z2996 u90 90),Z5688,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4356,Z7573,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1462 u90 90),Z4942,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u45 Z2331 45),Z5396,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3315 128),Z5787,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z1029,Z4574,(R Z7701 u94 94),Z1029⟩,⟨Z1731,Z5020,Z1731,Z1731⟩,⟨Z2633,Z5485,Z2633,Z2633⟩,⟨Z3575,Z6785,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,Z3858,(R Z6996 u70 70),Z173⟩,⟨Z1209,Z4787,Z1209,Z1209⟩,⟨Z2021,(R Z5250 u79 79),Z2021,Z2021⟩,⟨Z2852,(R Z5620 u90 90),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z373 16),Z4120,Z7449,(R u16 Z373 16)⟩,⟨Z1391,Z4863,Z1391,Z1391⟩,⟨(R u74 Z2197 74),(R Z5333 u87 87),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨Z3067,(R Z5716 u93 93),Z3067,Z3067⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4428 u90 90) u93 93),(R Z7603 u94 94),(R Z931 u90 90)⟩,⟨(R Z1540 u14 14),Z4962,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u113 Z2506 113),(R Z5421 u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z5808,Z3373,Z3373⟩⟩,⟨⟨Z1065,Z4628,Z7745,Z1065⟩,⟨Z1807,Z5041,Z1807,Z1807⟩,⟨Z2666,(R (R Z5511 u87 87) u90 90),Z2666,Z2666⟩,⟨Z3620,Z6819,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z6860,(R u65 Z23 65)⟩,⟨Z1109,Z4694,(R Z7779 u94 94),Z1109⟩,⟨Z1863,(R Z5202 u79 79),Z1863,Z1863⟩,⟨Z2750,(R Z5550 u87 87),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),(R Z3984 u79 79),(R Z7109 u94 94),(R u1 Z200 1)⟩,⟨Z1243,Z4808,Z1243,Z1243⟩,⟨Z2060,(R Z5273 u79 79),Z2060,Z2060⟩,⟨(R u128 Z2880 128),(R Z5644 u90 90),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4230 u79 79),Z7480,(R u107 Z548 107)⟩,⟨Z1417,Z4890,Z1417,Z1417⟩,⟨(R u43 Z2244 43),Z5360,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),(R Z5749 u93 93),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z991,Z4496,Z7649,Z991⟩,⟨Z1589,(R Z4986 u90 90),Z1589,Z1589⟩,⟨(R u49 Z2528 49),Z5447,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,Z5846,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R Z6936 u70 70),(R u65 Z71 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4740 u93 93),Z7813,(R (R Z1146 u70 70) u94 94)⟩,⟨Z1888,(R Z5219 u79 79),Z1888,Z1888⟩,⟨Z2783,(R (R Z5587 u90 90) u93 93),Z2783,Z2783⟩⟩,⟨⟨Z321,Z4030,(R Z7402 u94 94),Z321⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R Z4829 u90 90),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨Z2082,(R Z5294 u79 79),Z2082,Z2082⟩,⟨Z2950,Z5669,Z2950,Z2950⟩⟩,⟨⟨(R u16 Z782 16),Z4302,(R Z7533 u94 94),(R u16 Z782 16)⟩,⟨Z1444,(R Z4928 u79 79),Z1444,Z1444⟩,⟨(R u107 Z2276 107),Z5379,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u128 Z3295 128),Z5770,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z1008,Z4554,Z7675,Z1008⟩,⟨(R u16 Z1637 16),(R Z5006 u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2579 49),Z5469,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3543,(R Z6723 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R Z6965 u70 70),Z141⟩,⟨Z1164,(R Z4774 u79 79),Z1164,Z1164⟩,⟨(R (R Z1990 u101 101) u110 110),(R (R Z5237 u79 79) u90 90),(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,⟨Z2834,(R (R Z5604 u90 90) u93 93),Z2834,Z2834⟩⟩,⟨⟨Z360,Z4082,Z7426,Z360⟩,⟨(R Z1333 u10 10),(R Z4849 u93 93),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2098,Z5317,Z2098,Z2098⟩,⟨(R u43 Z3018 43),Z5698,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4372 u87 87) u90 90),Z7585,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1467,Z4949,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5404,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3322,Z5792,Z3322,Z3322⟩⟩,⟨⟨Z1033,Z4580,Z7710,Z1033⟩,⟨Z1768,Z5024,Z1768,Z1768⟩,⟨Z2645,Z5494,Z2645,Z2645⟩,⟨Z3591,Z6790,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z177,Z3862,(R (R Z7004 u70 70) u94 94),Z177⟩,⟨Z1214,Z4791,Z1214,Z1214⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z5255 u79 79),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R Z2861 u64 64),(R Z5625 u90 90),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z398,(R Z4196 u79 79),(R Z7454 u94 94),Z398⟩,⟨Z1395,Z4868,Z1395,Z1395⟩,⟨(R u43 Z2212 43),(R Z5337 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3076,(R Z5721 u93 93),Z3076,Z3076⟩⟩,⟨⟨Z941,(R Z4436 u90 90),Z7613,Z941⟩,⟨Z1573,(R Z4967 u87 87),Z1573,Z1573⟩,⟨(R u113 Z2510 113),(R Z5425 u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z5818,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1093 u69 69) u93 93),Z4638,Z7754,(R (R Z1093 u69 69) u93 93)⟩,⟨(R u107 Z1827 107),Z5046,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2673,(R (R Z5517 u87 87) u90 90),Z2673,Z2673⟩,⟨Z3641,Z6824,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z6870,Z35⟩,⟨Z1113,Z4706,(R Z7787 u94 94),Z1113⟩,⟨Z1870,(R Z5207 u79 79),Z1870,Z1870⟩,⟨(R Z2759 u62 62),(R Z5556 u87 87),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4000 u90 90),Z7132,(R Z269 u14 14)⟩,⟨Z1247,(R (R Z4813 u87 87) u90 90),Z1247,Z1247⟩,⟨Z2064,(R Z5278 u79 79),Z2064,Z2064⟩,⟨(R u128 Z2884 128),(R Z5651 u90 90),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4238 u79 79),Z7496,(R u16 Z582 16)⟩,⟨Z1422,Z4895,Z1422,Z1422⟩,⟨(R u43 Z2248 43),(R Z5365 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3232 u64 64),Z5756,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z995,Z4510,(R Z7654 u94 94),Z995⟩,⟨Z1594,Z4992,Z1594,Z1594⟩,⟨(R u49 Z2532 49),Z5453,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,Z5856,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z6940 u70 70),(R u1 Z100 1)⟩,⟨Z1151,Z4744,Z7834,Z1151⟩,⟨Z1943,(R (R (R Z5224 u79 79) u87 87) u93 93),Z1943,Z1943⟩,⟨Z2793,(R Z5591 u90 90),Z2793,Z2793⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),Z4038,Z7408,(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1308,(R Z4833 u90 90),Z1308,Z1308⟩,⟨Z2086,(R Z5299 u79 79),Z2086,Z2086⟩,⟨Z2966,Z5675,Z2966,Z2966⟩⟩,⟨⟨(R u16 Z786 16),Z4322,Z7539,(R u16 Z786 16)⟩,⟨Z1448,(R Z4932 u79 79),Z1448,Z1448⟩,⟨(R u45 Z2298 45),Z5384,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z5775,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z1018,Z4560,Z7683,Z1018⟩,⟨Z1656,(R Z5011 u93 93),Z1656,Z1656⟩,⟨(R u113 Z2604 113),Z5475,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3550,(R Z6739 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z161,Z3828,(R Z6972 u70 70),Z161⟩,⟨Z1168,(R Z4778 u79 79),Z1168,Z1168⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R Z5241 u79 79) u90 90),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,⟨(R Z2838 u87 87),(R Z5611 u90 90),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z365,Z4096,(R Z7435 u94 94),Z365⟩,⟨Z1381,(R Z4854 u93 93),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5321,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3035 107),Z5704,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z901,(R Z4388 u87 87),Z7592,Z901⟩,⟨(R Z1487 u13 13),Z4954,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨(R u128 Z2478 128),Z5409,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3337,Z5797,Z3337,Z3337⟩⟩,⟨⟨Z1039,Z4596,(R Z7736 u94 94),Z1039⟩,⟨Z1775,Z5030,Z1775,Z1775⟩,⟨Z2650,Z5499,Z2650,Z2650⟩,⟨Z3604,Z6798,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z182,Z3868,(R Z7013 u70 70),Z182⟩,⟨Z1220,Z4795,Z1220,Z1220⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R Z5260 u79 79) u93 93),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R Z2866 u64 64),(R Z5629 u90 90),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4204 u79 79) u90 90),(R Z7458 u94 94),(R Z404 u80 80)⟩,⟨Z1403,Z4872,Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z5343 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3082,(R Z5726 u93 93),Z3082,Z3082⟩⟩,⟨⟨Z960,(R Z4450 u90 90),Z7630,Z960⟩,⟨Z1577,(R Z4973 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2514 113),(R Z5430 u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,Z5825,Z3432,Z3432⟩⟩,⟨⟨Z1097,Z4656,Z7760,Z1097⟩,⟨Z1837,Z5051,Z1837,Z1837⟩,⟨Z2677,(R Z5522 u87 87),Z2677,Z2677⟩,⟨Z3654,Z6842,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3722,Z6875,(R u1 Z41 1)⟩,⟨Z1121,Z4726,Z7797,Z1121⟩,⟨Z1876,(R (R Z5211 u79 79) u93 93),Z1876,Z1876⟩,⟨Z2772,(R Z5567 u87 87),Z2772,Z2772⟩⟩,⟨⟨(R Z273 u14 14),Z4010,(R Z7142 u94 94),(R Z273 u14 14)⟩,⟨(R Z1251 u87 87),(R Z4818 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2068,(R Z5282 u79 79),Z2068,Z2068⟩,⟨Z2893,(R Z5658 u93 93),Z2893,Z2893⟩⟩,⟨⟨Z599,(R Z4250 u79 79),Z7512,Z599⟩,⟨Z1426,Z4902,Z1426,Z1426⟩,⟨(R u43 Z2252 43),(R Z5370 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3237,Z5761,Z3237,Z3237⟩⟩,⟨⟨Z999,(R Z4534 u93 93),Z7660,Z999⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z4997,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2552 113),(R Z5459 u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,Z5865,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z6949 u70 70),(R u65 Z117 65)⟩,⟨Z1155,Z4748,Z1155,Z1155⟩,⟨Z1959,(R (R Z5228 u79 79) u87 87),Z1959,Z1959⟩,⟨Z2801,(R Z5595 u90 90),Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R Z4054 u79 79),(R Z7414 u94 94),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1314,(R Z4838 u93 93),Z1314,Z1314⟩,⟨Z2090,(R Z5304 u79 79),Z2090,Z2090⟩,⟨(R u126 Z2978 126),Z5682,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z796 16),Z4338,Z7557,(R u16 Z796 16)⟩,⟨Z1458,Z4937,Z1458,Z1458⟩,⟨(R u45 Z2307 45),Z5390,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z5780,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z1022,Z4568,Z7691,Z1022⟩,⟨(R (R Z1672 u80 80) u94 94),Z5015,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2616 113),Z5480,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3569,Z6779,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z165,Z3843,(R Z6978 u70 70),Z165⟩,⟨Z1203,(R Z4783 u79 79),Z1203,Z1203⟩,⟨Z2006,(R (R Z5246 u79 79) u90 90),Z2006,Z2006⟩,⟨Z2844,(R Z5616 u90 90),Z2844,Z2844⟩⟩,⟨⟨Z369,Z4108,(R Z7444 u94 94),Z369⟩,⟨Z1387,Z4859,Z1387,Z1387⟩,⟨(R Z2177 u10 10),Z5326,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u107 Z3044 107),(R Z5711 u93 93),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z907,(R Z4408 u87 87),(R Z7599 u94 94),Z907⟩,⟨Z1520,Z4958,Z1520,Z1520⟩,⟨(R u49 Z2495 49),Z5416,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3353,Z5802,Z3353,Z3353⟩⟩,⟨⟨Z1044,Z4608,Z7741,Z1044⟩,⟨Z1781,Z5035,Z1781,Z1781⟩,⟨Z2654,Z5505,Z2654,Z2654⟩,⟨Z3615,(R Z6809 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z187,Z3882,Z7068,Z187⟩,⟨Z1224,(R Z4800 u90 90),Z1224,Z1224⟩,⟨Z2052,(R (R Z5264 u79 79) u93 93),Z2052,Z2052⟩,⟨Z2870,(R Z5634 u90 90),Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R (R Z4212 u79 79) u93 93),Z7464,(R u78 (R u74 Z498 74) 78)⟩,⟨Z1409,Z4878,Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z5347 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3089 128),(R Z5732 u93 93),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z972,(R Z4458 u90 90),Z7638,Z972⟩,⟨Z1581,(R Z4978 u87 87),Z1581,Z1581⟩,⟨(R u113 Z2518 113),(R Z5435 u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,Z5831,Z3460,Z3460⟩⟩,⟨⟨Z1101,Z4676,(R Z7770 u94 94),Z1101⟩,⟨Z1847,(R (R Z5194 u79 79) u87 87),Z1847,Z1847⟩,⟨Z2681,(R (R Z5541 u87 87) u93 93),Z2681,Z2681⟩,⟨Z3675,(R Z6850 u94 94),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35829 ok35829)
