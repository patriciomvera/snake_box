import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s39071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224522429) (lf 57349) (lf 57349)) (node (lf 1908901) (lf 102264245534736) (lf 1908901) (lf 1908901)) (node (lf 44535120437257) (lf 950356289807319082) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 6936768496512700645414) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 3277077) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637904994319) (lf 1080959575597105180) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 7674593206973476683784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 8707709976285125509168) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 3375437) (lf 1187857) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 123156845821996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1990867) (lf 8781505941087655018510) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 9445831947411052724284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 139651667968076) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826971) (lf 9003074038853966594068) (lf 1826971) (lf 1826971)) (lf 68727329169461))) (node (node (node (lf 1204359) (lf 115457138711704186097745982) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 8265069165716397735952) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 1062972119417978928) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 6567833617236861780010) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3326245) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221931) (lf 15033171996) (lf 131403519221931) (lf 131403519221931)) (node (lf 62127843434573) (lf 6936777487219280986120) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 8781695110963702595632) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114910844559503) (lf 3490133) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 139649654702126) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 9002749779680795328532) (lf 729159) (lf 729159)) (node (lf 70926084186217) (lf 9003056057440805912656) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6509813777) (lf 1597464) (lf 6509813777) (lf 6509813777)) (node (lf 69823216705583) (lf 7600977402648716738632) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 9445498667844487168036) (lf 6241755165) (lf 6241755165)) (lf 17114783987))) (node (node (node (lf 11074084997) (lf 70927023841377) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 426008) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 1044957721713770556) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 8781496949281563050026) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3211569) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1080987063388209180) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843385361) (lf 8707745983091911983112) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167116) (lf 8560172053591711318066) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 17046683700) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 7231916391796985692180) (lf 2023623) (lf 2023623)) (lf 141303419363561)) (node (node (lf 10773348923200854310916) (lf 14228676692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 950373879711924232) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 9002812838871671652388) (lf 1826975) (lf 1826975)) (lf 8523849851))) (node (node (node (lf 13355786375) (lf 3162371) (lf 13355786375) (lf 13355786375)) (node (lf 12685025453) (lf 1135030259721961496) (lf 12685025453) (lf 12685025453)) (node (lf 121510062301381) (lf 1153052361456877678) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 8781713122063677227050) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431687) (lf 3506491) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155862660481040) (lf 123155906297886) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353741) (lf 9445471634152094990350) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 8781532987974186729532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677893641) (lf 3211631) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 131953878499386) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777865) (lf 7674692292762348781588) (lf 1777865) (lf 1777865)) (lf 9445818464107210014928)) (node (node (lf 127005338427527) (lf 79168461307920) (lf 127005338427527) (lf 127005338427527)) (node (lf 7822338331541218279556) (lf 950356289404665892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 9445615761434799013924) (lf 1892581) (lf 1892581)) (lf 68727329366077)))) (node (node (node (node (lf 90119) (lf 139104127525053) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 116557896908816) (lf 15637815433) (lf 15637815433)) (node (lf 99135754527527676485877828) (lf 1004406082405629994) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 7674692302657953431590) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004101) (lf 3490073) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 131948911951900) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 7231889363602151653384) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 8707718983484380266544) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288473615) (lf 3490125) (lf 3288473615) (lf 3288473615)) (node (lf 92487031319406406267060242) (lf 11677368366) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632900) (lf 9002947934765865107470) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372022478413690945710) (lf 8781587032269226901566) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014032031887) (lf 3539325) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900734477227950124) (lf 138552290541646) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2056395) (lf 6936723459416915230756) (lf 2056395) (lf 2056395)) (lf 16980549875))) (node (node (node (lf 1597579) (lf 141304358985919) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 3624108056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7969930299079227113608) (lf 950362887414054962) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 8560081977201117233194) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611021451) (lf 3260711) (lf 11611021451) (lf 11611021451)) (node (lf 105015240155279) (lf 918844280247222300) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523123217) (lf 7674692286165279014920) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639757) (lf 9003074054247129382960) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936845489248256136) (lf 3424599) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 9371900848231422787630) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 7674593213570546450452) (lf 974871) (lf 974871)) (node (lf 70926084186161) (lf 9445795929609149972560) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6509764625) (lf 10940039198) (lf 6509764625) (lf 6509764625)) (node (lf 69823216672799) (lf 8855365006862502707272) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980386013) (lf 7231916400593078714404) (lf 16980386013) (lf 16980386013)) (lf 17249001705))) (node (node (node (lf 1613957) (lf 1729453183732678752) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 13422362648) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1062972120223285308) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800420) (lf 8707718980185845383210) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 43433863553039) (lf 3162419) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 1144046255204073500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573325) (lf 9002947931467330224136) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298226494919463764140) (lf 9445669812326908952626) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558232961156) (lf 3342691) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 13690830902) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 9002803822876323872788) (lf 1777753) (lf 1777753)) (lf 141303419363505)) (node (node (lf 15369347237) (lf 15033983072) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 950373880114577422) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 7674692301558441803812) (lf 141302345474257) (lf 141302345474257)) (lf 16980599027))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 1080950779503951900) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513101) (lf 6493920521460625080328) (lf 15906513101) (lf 15906513101)) (node (lf 16175145161) (lf 9445804915917683802154) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938911371) (lf 3162431) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702673) (lf 9298167906335885885470) (lf 11879702673) (lf 11879702673)) (node (lf 123709085524113) (lf 6936741461720796839950) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 8707800054874742849596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1946378259) (lf 3375473) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 112163608428616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007699) (lf 9002857866071852417044) (lf 1007699) (lf 1007699)) (lf 9445818464106941382832)) (node (node (lf 11208532105) (lf 918813493921284112) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 950362886474530852) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9002947946860493013028) (lf 1876131) (lf 1876131)) (lf 114852675792889672121417788)))) (node (node (node (node (lf 548875) (lf 9445872513899808129212) (lf 548875) (lf 548875)) (node (lf 32438747504683) (lf 139647641436176) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 1062965521945559082) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 9002857875967457067046) (lf 7852564517) (lf 7852564517))) (node (node (lf 1812062219) (lf 3522845) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 12482723868) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 8781415865796572561416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 8707746005082144538672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957257) (lf 3457359) (lf 5435957257) (lf 5435957257)) (node (lf 133052920774802) (lf 102266258800686) (lf 133052920774802) (lf 133052920774802)) (node (lf 134705007206549) (lf 6493992585651732906004) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946257) (lf 8707800059272789360708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552459918) (lf 3441023) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138551150198956) (lf 138552693194836) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321749) (lf 6936741473815424745508) (lf 6510321749) (lf 6510321749)) (lf 16980549845))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 113254932381720) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 1062972119552196658) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 9445525692740786323498) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758505093) (lf 3195179) (lf 13758505093) (lf 13758505093)) (node (lf 96218744414351) (lf 1080976068271767580) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 9002857859474782650376) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 9445831940813982957616) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403094675) (lf 3440987) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161703) (lf 1080966172666970164) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777863) (lf 9445480644649884631060) (lf 1777863) (lf 1777863)) (node (lf 62129454063665) (lf 8781713156148537688168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 417827) (lf 1335348) (lf 417827) (lf 417827)) (node (lf 140200551866543) (lf 8855446073854818779212) (lf 140200551866543) (lf 140200551866543)) (node (lf 1135030266232471756) (lf 8781442902787499622436) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 2105589))) (node (node (node (lf 1105927) (lf 17249067249) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 15033171992) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285802504266) (lf 1153024867290472508) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621357445551784008) (lf 8707746001783609655338) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 81605370723237347941498886) (lf 3506485) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 95668115193886) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 9445795890026731372552) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574767) (lf 7231979464182001549372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14228299908) (lf 3309929) (lf 14228299908) (lf 14228299908)) (node (lf 103916399648923) (lf 16107044918) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 7231925398996240449556) (lf 6510288969) (lf 6510288969)) (lf 132507057856689)) (node (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1004399483859370004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942032) (lf 9002857874867945439268) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17114816747))) (node (node (node (lf 40133852209157) (lf 3211529) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 918828887084204060) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 6272631650169745866760) (lf 15906611405) (lf 15906611405)) (node (lf 8255283307) (lf 7674647272159237783600) (lf 8255283307) (lf 8255283307))) (node (node (lf 113811198697607) (lf 3178821) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686381) (lf 11543150636) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 6936777490517815869454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191861423) (lf 8707908141265799938108) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671579283) (lf 3228021) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 8560172037099036901396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577896691)) (node (node (lf 15637815463) (lf 1134986279256293392) (lf 15637815463) (lf 15637815463)) (node (lf 15503794375) (lf 1062972118612672548) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 9445777891021384646692) (lf 1892515) (lf 1892515)) (lf 139105067245805)))) (node (node (node (node (lf 1204357) (lf 70927023792239) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 8855337954478412857360) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311039013061) (lf 950362887279837232) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 8781713119864653971494) (lf 15638241477) (lf 15638241477))) (node (node (lf 1269899) (lf 3195173) (lf 1269899) (lf 1269899)) (node (lf 91277957943850287122169870) (lf 13422362652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 7674638242969750470664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 8781587024572645507120) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11879456911) (lf 3375445) (lf 11879456911) (lf 11879456911)) (node (lf 33538661834773) (lf 116559910174766) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 7231862348601457147924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 8781713136357328388164) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080612369) (lf 3244417) (lf 2080612369) (lf 2080612369)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 8560054952304818077732) (lf 6241820749) (lf 6241820749)) (lf 8523800631))) (node (node (node (lf 4630683653) (lf 9445881518900173848766) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 10603446296) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181295691) (lf 1004417078730031164) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 7231970447087142141994) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648376964) (lf 3326251) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 131403384971407) (lf 1080977167783411740) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 8560145008904202862600) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 8560136024794692288562) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 14227767348) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 8707628896098669903892) (lf 2023635) (lf 2023635)) (node (lf 132507192107241) (lf 9445831971600308535400) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 139650796044462) (lf 8855446074954330406990) (lf 139650796044462) (lf 139650796044462)) (node (lf 778271) (lf 7010564478907416199204) (lf 778271) (lf 778271)) (lf 2105561))) (node (node (node (lf 4765048839) (lf 17249050849) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884139) (lf 1144024264971190296) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027432139) (lf 1062965524495695952) (lf 14027432139) (lf 14027432139)) (node (lf 15638257865) (lf 8781587021274110623786) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 3506487) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369155862660497452) (lf 109961766567966) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132505178595473) (lf 6272631653468280750094) (lf 132505178595473) (lf 132505178595473)) (node (lf 110621361578709332567834670) (lf 9445588753031174275132) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 9002812830075578630164) (lf 14564368585) (lf 14564368585)) (lf 141303419314385)) (node (node (lf 10847144912192639614982) (lf 9663873040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 1062965520469164052) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 7674728330355460833316) (lf 876647) (lf 876647)) (lf 2072701))) (node (node (node (lf 9740205143286557491204) (lf 3162383) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060971) (lf 918829986595848220) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 7674584199774221926408) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 7010609521500759752752) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842263877932630150) (lf 3342661) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 8707709957593427836942) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773452463) (lf 8781713131959281877052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12550627467) (lf 3187075) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 116561923440716) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056413) (lf 8781587009179482718228) (lf 2056413) (lf 2056413)) (lf 16846315699)) (node (node (lf 1450149) (lf 95667175669776) (lf 1450149) (lf 1450149)) (node (lf 8486430125394151096454) (lf 1153044111160246308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 9445804912619148918820) (lf 1990851) (lf 1990851)) (lf 141304224719069))))) (node (node (node (node (node (lf 90117) (lf 139104664527069) (lf 90117) (lf 90117)) (node (lf 15637717129) (lf 109960827043856) (lf 15637717129) (lf 15637717129)) (node (lf 48933166948361) (lf 1004399485335765034) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 9002803832771928522790) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3293461) (lf 13490004103) (lf 13490004103)) (node (lf 61027123601455) (lf 1144009971319816220) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644899552838074382) (lf 6494019600652427411464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 8781496952580097933360) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 3391821) (lf 1140973577) (lf 1140973577)) (node (lf 92487031319406406334308386) (lf 131952938975276) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728659) (lf 9445588727742406836238) (lf 1728659) (lf 1728659)) (node (lf 8855513644349823500462) (lf 7674728344649111994430) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4228112399) (lf 3441021) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 116562057658446) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728715) (lf 9445795896623801139220) (lf 1728715) (lf 1728715)) (lf 13724936101522781798452))) (node (node (node (lf 1597575) (lf 115457138711701987074490430) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 8855364976076177129488) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 1153037514895786032) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 6936768498711723900970) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3162407) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 16107044892) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 7674647250169005228040) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 9003056039848619868208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879456905) (lf 3539285) (lf 11879456905) (lf 11879456905)) (node (lf 33538661720085) (lf 7822347324439237607470) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 9445471637450629873684) (lf 974937) (lf 974937)) (node (lf 62129722695761) (lf 9445777915210640457808) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946361873) (lf 1335324) (lf 1946361873) (lf 1946361873)) (node (lf 69823216705567) (lf 8265060189303468556360) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369885) (lf 6567833613938326896676) (lf 8389369885) (lf 8389369885)) (lf 17114783975))) (node (node (node (lf 13221568645) (lf 70927023743073) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 123151745187864) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 1062952873400885308) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 9445579735936314867754) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204103) (lf 3244337) (lf 17043571204103) (lf 17043571204103)) (node (lf 7010555477762724118670) (lf 1135030259721961500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 8560226073697495678984) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167084) (lf 8781532982476628590642) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 3162467) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 1135030259721961524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 7674638249566820237332) (lf 1630359) (lf 1630359)) (lf 132507192074449)) (node (node (lf 10773348927598900822020) (lf 15033172003) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 1004417075240370184) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 9445534696641506197540) (lf 1843297) (lf 1843297)) (lf 8389615675))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 10603446300) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 6936615357632695353352) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908965) (lf 9003074050948594499626) (lf 1908965) (lf 1908965))) (node (node (lf 96217938927759) (lf 3522875) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 131951999451166) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 6936723447322287325198) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090831) (lf 9002893916859104002108) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573011789929414664) (lf 3244399) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 8560136008302017871892) (lf 761931) (lf 761931)) (lf 9445818464107210014896)) (node (node (lf 1035923583015338118) (lf 837748699420655632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1004399484933111844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 8560226089090658467876) (lf 1925349) (lf 1925349)) (lf 114852675792889672658419804)))) (node (node (node (node (lf 155655) (lf 9445872513900345131228) (lf 155655) (lf 155655)) (node (lf 1908873) (lf 123154966773776) (lf 1908873) (lf 1908873)) (node (lf 99135164195684672269221896) (lf 950367284923760682) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 8560136018197622521894) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490069641) (lf 3522841) (lf 13490069641) (lf 13490069641)) (node (lf 61026049810471) (lf 442396) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 7674611221371986198536) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 9445588746434104508464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957263) (lf 3359055) (lf 5435957263) (lf 5435957263)) (node (lf 133603213598867) (lf 954858784151732270) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 9445669792535699652622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 9445669818923978719294) (lf 1974385) (lf 1974385))) (node (node (lf 105014031999119) (lf 3359103) (lf 105014031999119) (lf 105014031999119)) (node (lf 95509714816837451367415836) (lf 139651802185806) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1663131) (lf 9445480653445977653284) (lf 1663131) (lf 1663131)) (lf 16443662549))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 229400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 846774592856358962) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 8707655929791062081578) (lf 1892455) (lf 1892455))) (node (node (lf 13758505099) (lf 3309863) (lf 13758505099) (lf 13758505099)) (node (lf 131404458762415) (lf 927851479636181020) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 8560136001704948105224) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 9445795912016963928112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (node (lf 11363464594523139899412) (lf 442420) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038938879508502) (lf 8560036929110215540756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722499121) (lf 9003083079038570184784) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 303139) (lf 13087522846) (lf 303139) (lf 303139)) (node (lf 11732696719070832541742) (lf 8855446071655795523656) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 14832804045) (lf 7674638258362913259556) (lf 14832804045) (lf 14832804045)) (lf 2105591))) (node (node (node (lf 11074183301) (lf 17249067261) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 13690830872) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 1071972722408276028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 9445588743135569625130) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43433863667727) (lf 3195187) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 774706000816341022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595533) (lf 9445669789237164769288) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 9003074055346641010738) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14228299922) (lf 3178857) (lf 14228299922) (lf 14228299922)) (node (lf 105016045559963) (lf 13825065014) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288981) (lf 9445525680646158417940) (lf 6510288981) (lf 6510288981)) (lf 132507191877809)) (node (node (lf 15369281669) (lf 16107462768) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 950349691261059092) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 8560136017098110894116) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 16980599019))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 1134993975837704220) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629957) (lf 6936642379230459625480) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908937) (lf 9445831937515448074282) (lf 1908937) (lf 1908937))) (node (node (lf 113811198697611) (lf 3277119) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686383) (lf 783720896652492844) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 8707628892800135020558) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058031) (lf 8781587031169715273788) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1946378251) (lf 3457393) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 113263120072776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 9445579723841686962196) (lf 1007691) (lf 1007691)) (lf 9445818463007429755056)) (node (node (lf 15637733541) (lf 927820693310242832) (lf 15637733541) (lf 15637733541)) (node (lf 5302198343) (lf 1004406082002976804) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 9445669804630327558180) (lf 1925351) (lf 1925351)) (lf 114852675792886373586534460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9335178535360133824700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 7527172381168909221904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 1071972721200316458) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 9445579733737291612198) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3473695) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585063) (lf 918836583665713180) (lf 61027123585063) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 6936768480020026228744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 9445615768031868780592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398537) (lf 3490127) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376418857106) (lf 109962840309806) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 6567779561946705330196) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 9002947964452679057476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999903581552427150) (lf 3473791) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16912982202) (lf 139652204838996) (lf 16912982202) (lf 16912982202)) (node (lf 6510321741) (lf 7010528450110397169700) (lf 6510321741) (lf 6510321741)) (lf 16443547861))) (node (node (node (lf 2483101701) (lf 9445881521099734106302) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 123151744991256) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1099000916571226162) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 6936777505910978658346) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758734481) (lf 3244331) (lf 13758734481) (lf 13758734481)) (node (lf 131403384971431) (lf 1135019264605519900) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 9445579717244617195528) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 7010609522600271380530) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 13422362676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023641) (lf 6494019607249497178132) (lf 2023641) (lf 2023641)) (node (lf 70926083956785) (lf 9003074085033454960744) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1351843) (lf 116559171977270) (lf 1351843) (lf 1351843)) (node (lf 140200551866527) (lf 9298167931624653324364) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 9002803831672416895012) (lf 794719) (lf 794719)) (lf 2007273))) (node (node (node (lf 1006706695) (lf 17249067233) (lf 1006706695) (lf 1006706695)) (node (lf 11611234469) (lf 16107044888) (lf 11611234469) (lf 11611234469)) (node (lf 12249124504285601153092) (lf 1153037515701092412) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175145191) (lf 9445615764733333897258) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723245044590043142) (lf 3359031) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62125695688721) (lf 10603626526) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858284177) (lf 6493920524759159963662) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856700463) (lf 8560145037491505184828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 16912449590) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288921) (lf 7674647256766074994708) (lf 6510288921) (lf 6510288921)) (lf 141303419347153)) (node (node (lf 10846928735012479320070) (lf 17046986878) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 950357387842568212) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909264) (lf 9445579732637779984420) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 17114816699))) (node (node (node (lf 40133852274697) (lf 3227913) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 1080958476085461020) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 6493992579054663139336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 8560090987698906873904) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198828687) (lf 3195205) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030833297) (lf 1080958476085526572) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 7231970431693979353102) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773485263) (lf 8781695117560772362300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 3277173) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504365) (lf 138551887888456) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827037) (lf 8781532965983954173972) (lf 1827037) (lf 1827037)) (lf 16846332147)) (node (node (lf 1368201) (lf 1143993478645252112) (lf 1368201) (lf 1368201)) (node (lf 13490512007) (lf 1098994318561935396) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 8781713118765142343716) (lf 1990891) (lf 1990891)) (lf 139105067245757)))) (node (node (node (node (lf 1335429) (lf 70927023726655) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 7600977371862391160848) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 1004406082808283184) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 9445795906519405789222) (lf 15638241445) (lf 15638241445))) (node (node (lf 1400971) (lf 3227941) (lf 1400971) (lf 1400971)) (node (lf 97318524510375) (lf 13690830876) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 8560081958509419560968) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 9002947953457562779696) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14026940559) (lf 3391829) (lf 14026940559) (lf 14026940559)) (node (lf 64325524299827) (lf 123156980039726) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 7674584206371291693076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084202577) (lf 9445795923012080205892) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6509813789) (lf 10939924496) (lf 6509813789) (lf 6509813789)) (node (lf 34638576148511) (lf 138554572243056) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 8707628904894762926116) (lf 8389369941) (lf 8389369941)) (lf 2023667))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 1134993975837704216) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1044938474622967868) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 7674692304856976687146) (lf 16577847527) (lf 16577847527))) (node (node (lf 112161729937546) (lf 3506477) (lf 112161729937546) (lf 112161729937546)) (node (lf 105015105872015) (lf 1144027563506122780) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 8781505937789120135176) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590605) (lf 8781496953679609561138) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 34638710399019) (lf 15033172020) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 9445498659048394145812) (lf 1728663) (lf 1728663)) (node (lf 141303419363565) (lf 9445804952201567518828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1351717) (lf 13691543628) (lf 1351717) (lf 1351717)) (node (lf 139650796044446) (lf 8855446078252865290324) (lf 139650796044446) (lf 139650796044446)) (node (lf 1843423) (lf 7674647265562168016932) (lf 1843423) (lf 1843423)) (lf 1908953))) (node (node (node (lf 9597689991) (lf 141304224686305) (lf 9597689991) (lf 9597689991)) (node (lf 15906218155) (lf 1144026463994478616) (lf 15906218155) (lf 15906218155)) (node (lf 130305886871749) (lf 1153049062921994344) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908967) (lf 9002947950159027896362) (lf 1908967) (lf 1908967))) (node (node (lf 113809185431691) (lf 3359035) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914795126800) (lf 112160789856286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556937) (lf 6936714440123032567822) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 7674728343549600366652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276699) (lf 113262180548666) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777877) (lf 9445534687845413175316) (lf 1777877) (lf 1777877)) (lf 141303419314353)) (node (node (lf 88859811120685952352403462) (lf 1080943082922508304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1153044110086504468) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 8560172045895129923620) (lf 942187) (lf 942187)) (lf 70926889558125))) (node (node (node (lf 9740205143287027277830) (lf 3244303) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34637904994343) (lf 927837185984806940) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 7231970450385677025328) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574581174410) (lf 3375433) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 32439284441139) (lf 112161729380396) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 8781496933888400261134) (lf 696403) (lf 696403)) (node (lf 131407143362735) (lf 9003074060844199149628) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 837756402512576650) (lf 3219847) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860077) (lf 123158993305676) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 9002947938064399990804) (lf 1810587) (lf 1810587)) (lf 9224480056519836713138)) (node (node (lf 11879620745) (lf 9664102416) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 950352991003951142) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 9445831934216913190948) (lf 1990819) (lf 1990819)) (lf 141304224719037))))) (node (node (node (node (node (lf 155653) (lf 139104664527037) (lf 155653) (lf 155653)) (node (lf 1450121) (lf 112159850332176) (lf 1450121) (lf 1450121)) (node (lf 57729259970569) (lf 950357389318963242) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 7010609516003201613862) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907717) (lf 3408153) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060943) (lf 426012) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300559) (lf 6936741458422261956616) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 9002857881465015205936) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3440973) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 138550008840236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 8707800029585975410702) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 8560172060188781084734) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86441664369572064459407374) (lf 3473789) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570745373) (lf 123159127523406) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056403) (lf 9003083046053221351444) (lf 2056403) (lf 2056403)) (lf 13724904574675183108148))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 8855446040869469945872) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035209) (lf 1153044111965552688) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 7010555475006696325162) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3211559) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 16912449564) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 7010609499510527197192) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 9445777897618454413360) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026940553) (lf 3359063) (lf 14026940553) (lf 14026940553)) (node (lf 64325524299813) (lf 8855364992568851546158) (lf 64325524299813) (lf 64325524299813)) (node (lf 680007) (lf 6494001592850987663380) (lf 680007) (lf 680007)) (node (lf 62129722695729) (lf 8781713142954398154832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6509797401) (lf 1597468) (lf 6509797401) (lf 6509797401)) (node (lf 34638307647519) (lf 8855355999663247949896) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305045) (lf 6936768495413189017636) (lf 15101305045) (lf 15101305045)) (lf 16577896681))) (node (node (node (lf 1220741) (lf 70926889525345) (lf 1220741) (lf 1220741)) (node (lf 59927477723173) (lf 442392) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 1062965523153518652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 7231979454286396899370) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603766799) (lf 3309873) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 1144037459110920220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 8707800026287440527368) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8855504637150434525356) (lf 8781587025672157134898) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980840616371454885892) (lf 3195235) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 12482723894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 8560081965106489327636) (lf 2023575) (lf 2023575)) (lf 132507192074417)) (node (node (lf 88255274414894044026257412) (lf 15033720928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 950352989393338382) (lf 1630403) (lf 1630403)) (node (lf 8657838161) (lf 7010609514903689986084) (lf 8657838161) (lf 8657838161)) (lf 8523833403))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 927828389891653660) (lf 15906250925) (lf 15906250925)) (node (lf 14027432133) (lf 7674485120582419595272) (lf 14027432133) (lf 14027432133)) (node (lf 16175145161) (lf 9445795908718429044778) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124972175) (lf 3178813) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524526737) (lf 138549069316126) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178579089) (lf 8707610878401625505806) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090799) (lf 9445615774628938547260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 139650460008506) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007709) (lf 8707709960891962720276) (lf 1007709) (lf 1007709)) (lf 8892402629997261095088)) (node (node (lf 11879637157) (lf 9663905808) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 950357388916310052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 8707800041680603316260) (lf 1990885) (lf 1990885)) (lf 114852675792889672658419772)))) (node (node (node (node (lf 548871) (lf 9445872513900345131196) (lf 548871) (lf 548871)) (node (lf 1044931881714614408) (lf 131951059927056) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99135754527527676485877768) (lf 950373881993625642) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 8707709970787567370278) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3391773) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61027123585067) (lf 112155286749212) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 8560054936911655288840) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 7674728336952530599984) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 3408207) (lf 44533509398543) (lf 44533509398543)) (node (lf 102266595197074) (lf 1080959575597154350) (lf 102266595197074) (lf 102266595197074)) (node (lf 102762974726248130400632852) (lf 8781713106670514438158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 9445804926912800079934) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999886538786652302) (lf 3383707) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021037) (lf 123159530176596) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056347) (lf 6494019616045590200356) (lf 2056347) (lf 2056347)) (lf 139104664576213))) (node (node (node (lf 1597587) (lf 140204578824383) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 109955994845208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 1004406082942500914) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 8781442906086034505770) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758734475) (lf 3326247) (lf 13758734475) (lf 13758734475)) (node (lf 131403519221903) (lf 1080973869248479260) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412305) (lf 8707709954294892953608) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 9003083061446384140336) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764785684) (lf 12482723892) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777875) (lf 8707610881700160389140) (lf 1777875) (lf 1777875)) (node (lf 70926084153425) (lf 9445804936808404729936) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 319523) (lf 11678277678) (lf 319523) (lf 319523)) (node (lf 11732696719070832476190) (lf 8265069198701746569292) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16980353237) (lf 8560081973902582349860) (lf 16980353237) (lf 16980353237)) (lf 2023657))) (node (node (node (lf 13221666949) (lf 141304359002353) (lf 13221666949) (lf 13221666949)) (node (lf 11879686315) (lf 13825064984) (lf 11879686315) (lf 11879686315)) (node (lf 12249052440094493458500) (lf 1071979319478042684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621353597059760200) (lf 7674728333653995716650) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81604190059559036492267526) (lf 3277107) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 94568603549726) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 8707908112678497615880) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 9445795913116475555890) (lf 1957999) (lf 1957999))) (node (node (lf 116558232961156) (lf 3211625) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001528627387) (lf 14227767350) (lf 138001528627387) (lf 138001528627387)) (node (lf 5973385289) (lf 6936777493816350752788) (lf 5973385289) (lf 5973385289)) (lf 141303419347177)) (node (node (lf 1026915284114751620) (lf 16107724912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 950352989795991572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 8707709969688055742500) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 16980598971))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 11543085084) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 7674512142180183867400) (lf 14832738501) (lf 14832738501)) (node (lf 1925227) (lf 6936777509209513541680) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 3350935) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849681) (lf 9371729710346070769708) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 6936768483318561112078) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 9002947960054632546364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3959660571) (lf 3482023) (lf 3959660571) (lf 3959660571)) (node (lf 9224218816401005428890) (lf 116561655005256) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 9445588731040941719572) (lf 614427) (lf 614427)) (lf 1990771)) (node (node (lf 1450151) (lf 1008885487810871312) (lf 1450151) (lf 1450151)) (node (lf 4899528711) (lf 1004417077119418404) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 8707908128071660404772) (lf 1990887) (lf 1990887)) (lf 141304224768237)))) (node (node (node (node (lf 1106053) (lf 9445872510601273245884) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 7600959357463881646096) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035271) (lf 1098994318964588586) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 9002947947960004640806) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 3490079) (lf 5033287691) (lf 5033287691)) (node (lf 61026049777679) (lf 1008908577555300380) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 7010555456314998652936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 8560226095687728234544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5436219409) (lf 3539279) (lf 5436219409) (lf 5436219409)) (node (lf 1089973376418857106) (lf 112161863598126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 6936714443421567451156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084202601) (lf 9445669822222513602628) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140077751713934) (lf 3506559) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16912982188) (lf 131956428636256) (lf 16912982188) (lf 16912982188)) (node (lf 8389402717) (lf 7231889378995314442276) (lf 8389402717) (lf 8389402717)) (lf 139104664461525))) (node (node (node (lf 4630585349) (lf 9445881521099733975230) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 131948911755288) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 950367286131720252) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 8707664936990316838954) (lf 6912794663) (lf 6912794663))) (node (node (lf 94567664795780) (lf 3260715) (lf 94567664795780) (lf 94567664795780)) (node (lf 105015105904783) (lf 1144026463994478620) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388905489) (lf 7231979435594699227144) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091597) (lf 7231970451485188653106) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 13690830900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777815) (lf 6936741465019331723284) (lf 1777815) (lf 1777815)) (node (lf 111225898279995991999184976) (lf 9445795942803289505896) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1368227) (lf 12483584058) (lf 1368227) (lf 1368227)) (node (lf 140200551768223) (lf 8855392031758801862734) (lf 140200551768223) (lf 140200551768223)) (node (lf 778319) (lf 9445525689442251440164) (lf 778319) (lf 778319)) (lf 2007257))) (node (node (node (lf 2617319431) (lf 141304358904033) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 16912449560) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504260) (lf 1153024867290570812) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132506789404873) (lf 8560226092389193351210) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723245044522893318) (lf 3408183) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695672337) (lf 10603642910) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353743) (lf 6936642382528994508814) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324303) (lf 8707718990081450033212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691192343) (lf 3178861) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 17046683702) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 8560090972305744085012) (lf 5973286937) (lf 5973286937)) (lf 141303419347121)) (node (node (lf 10847144912193109418018) (lf 79166716444688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713432342661) (lf 950362885400789012) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 8707718976887310499876) (lf 843877) (lf 843877)) (lf 16846315707))) (node (node (node (lf 9739988966106397196292) (lf 3293449) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34637904994347) (lf 11677319196) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 6936714436824497684488) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 8707664940288851722288) (lf 7449960491) (lf 7449960491))) (node (node (lf 6420178585566483398790) (lf 3227973) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 1135001672419278892) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 7674692289463813898254) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773485231) (lf 9003056046445689634876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550660251) (lf 3252619) (lf 12550660251) (lf 12550660251)) (node (lf 33539064504349) (lf 139651399532616) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810643) (lf 9002893894868871446548) (lf 1810643) (lf 1810643)) (lf 16443662515)) (node (node (lf 1908903) (lf 86871082516496) (lf 1908903) (lf 1908903)) (node (lf 15503843527) (lf 1099000915631702052) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 9003074047650059616292) (lf 1925315) (lf 1925315)) (lf 139105067180221)))) (node (node (node (node (lf 1597573) (lf 115457138711704186634747998) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 8265060158517142978576) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 1004417077924724784) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 9003083055948826001446) (lf 16443613413) (lf 16443613413))) (node (node (lf 1663115) (lf 3260709) (lf 1663115) (lf 1663115)) (node (lf 105015240155307) (lf 13825064988) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523156041) (lf 8707655911099364409352) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 9445669811227397324848) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 97316511015049) (lf 3424597) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 131953073193006) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 8560027921910960783380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084202545) (lf 8707908152260916215888) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2080579601) (lf 13087408144) (lf 2080579601) (lf 2080579601)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820701) (lf 8781415881189735350308) (lf 6241820701) (lf 6241820701)) (lf 2089207))) (node (node (node (lf 1122437) (lf 2105473) (lf 1122437) (lf 1122437)) (node (lf 59927477723179) (lf 11543085080) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 1044951124644003900) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8560136020396645777450) (lf 16040911047) (lf 16040911047))) (node (node (lf 112161729888388) (lf 3522863) (lf 112161729888388) (lf 112161729888388)) (node (lf 131404458746023) (lf 1008922871206674460) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192777) (lf 9445588724443871952904) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 9002857882564526833714) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 3473761) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 16107044916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 6567833605142233874452) (lf 1827015) (lf 1827015)) (node (lf 132507192107217) (lf 9445831973799331790956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10773132750418740527108) (lf 13691805772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 139650795946142) (lf 9372026969911710318676) (lf 139650795946142) (lf 139650795946142)) (node (lf 1827023) (lf 8560090981101837107236) (lf 1827023) (lf 1827023)) (lf 1153056760913527000))) (node (node (node (lf 10134560903) (lf 17248952545) (lf 10134560903) (lf 10134560903)) (node (lf 11879686309) (lf 1144030862041055256) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 1099008065611399276) (lf 13758980293) (lf 13758980293)) (node (lf 16175145189) (lf 9445669807928862441514) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365063) (lf 3391803) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914795126800) (lf 113260301500446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579145) (lf 8560027918612425900046) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567638062) (lf 8560172059089269456956) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86871553228934) (lf 3342701) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 7010609506107596963860) (lf 15101272265) (lf 15101272265)) (lf 132506789224625)) (node (node (lf 11745419399) (lf 783705503086903312) (lf 11745419399) (lf 11745419399)) (node (lf 117111747289221) (lf 950352990869733412) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 8707745998485074772004) (lf 876611) (lf 876611)) (lf 70926889558077))) (node (node (node (lf 9740205143287027277828) (lf 3293455) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941189316623) (lf 954858784151683100) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 8707601867903835865096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 7674692308155511570480) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842271574581174406) (lf 3408201) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 63225610018867) (lf 113261241024556) (lf 63225610018867) (lf 63225610018867)) (node (lf 1745107) (lf 9002857862773317533710) (lf 1745107) (lf 1745107)) (node (lf 140203773255855) (lf 9445795918614033694780) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4093878293) (lf 3375485) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860061) (lf 131955086458956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827019) (lf 9445669795834234535956) (lf 1827019) (lf 1827019)) (lf 2007157)) (node (node (lf 15637815461) (lf 1008885487811067920) (lf 15637815461) (lf 15637815461)) (node (lf 40136939708425) (lf 950362886608748582) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 6936741474914936373286) (lf 1597603) (lf 1597603)) (lf 141304224653533))))) (node (node (node (node (node (lf 548869) (lf 139104664395965) (lf 548869) (lf 548869)) (node (lf 1908913) (lf 113259361976336) (lf 1908913) (lf 1908913)) (node (lf 57729796874249) (lf 950362886877184042) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 7231970444888118886438) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3424537) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637770743847) (lf 123151745187868) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967751) (lf 7010528434717234380808) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 9445579739234849751088) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3457357) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 139649520484396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 8781587005880947834894) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762097385646) (lf 8560226103384309628990) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 87421577519247) (lf 3506557) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658617006051033448476) (lf 131955220676686) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1728667) (lf 9445831925420820168724) (lf 1728667) (lf 1728667)) (lf 112434676543674628493180980))) (node (node (node (lf 1335435) (lf 141304358985967) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 3489890328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443769540) (lf 846774592051052594) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 7674638261661448142890) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3227943) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 17046683676) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434569) (lf 7231970428395444469768) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 8781713125362212110384) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14027202705) (lf 3408215) (lf 14027202705) (lf 14027202705)) (node (lf 64325524299797) (lf 8855392014166615818286) (lf 64325524299797) (lf 64325524299797)) (node (lf 974919) (lf 6936723450620822208532) (lf 974919) (lf 974919)) (node (lf 70926084186193) (lf 9003074071839315427408) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6509797393) (lf 131954482479132) (lf 6509797393) (lf 6509797393)) (node (lf 69823216672815) (lf 8265069196502723313736) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 7010555471708161441828) (lf 15101305037) (lf 15101305037)) (lf 2023669))) (node (node (node (lf 1351813) (lf 1729453183866896480) (lf 1351813) (lf 1351813)) (node (lf 11068532865974057410596) (lf 12482723864) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1679437) (lf 1062952873400983612) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8560145027595900534826) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3326257) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 1135039055815114780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858317001) (lf 8781587002582412951560) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368015970476) (lf 9002947954557074407474) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10000416900) (lf 3228003) (lf 10000416900) (lf 10000416900)) (node (lf 105016045559987) (lf 13422362678) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002143725928598) (lf 8707655917696434176020) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303419363537)) (node (node (lf 11611185285) (lf 15033172035) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 1004406080526581774) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 7231970443788607258660) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 17114833147))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 1008893184392282140) (lf 12684992677) (lf 12684992677)) (node (lf 14832771277) (lf 6051198663690790535176) (lf 14832771277) (lf 14832771277)) (node (lf 1974505) (lf 9003083058147849257002) (lf 1974505) (lf 1974505))) (node (node (lf 113811198713999) (lf 3244349) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849709) (lf 139648580960286) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 6494019603950962294798) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 8560226102284798001212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080612379) (lf 3342703) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029098) (lf 9298167921729048674362) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 8781496937186935144468) (lf 680011) (lf 680011)) (lf 9445818464107209818288)) (node (node (lf 1368229) (lf 900799095143366672) (lf 1368229) (lf 1368229)) (node (lf 8412670172895966150788) (lf 1004400584444756004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 8781587017975575740452) (lf 1876163) (lf 1876163)) (lf 114852675792889672658288700)))) (node (node (node (node (lf 155659) (lf 9445872513900345000124) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1044951123436044330) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 8781496947082539794470) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3490077) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 123151745204252) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 8707628889501600137224) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930667) (lf 8560172052492199690288) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3288473609) (lf 3440975) (lf 3288473609) (lf 3288473609)) (node (lf 133053390676130) (lf 11677384750) (lf 133053390676130) (lf 133053390676130)) (node (lf 121510330671253) (lf 6272631656766815633428) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084202605) (lf 9445831948510564352062) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 999903581552459926) (lf 3408255) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685099180) (lf 131955623329876) (lf 12685099180) (lf 12685099180)) (node (lf 9224371956932425629850) (lf 6567806592340562624548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980549861))) (node (node (node (lf 7158066364012550996100) (lf 140204310388927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 112155286536216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8560262142083443769480) (lf 1062965522482430002) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 9002803834970951778346) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611021445) (lf 3162411) (lf 11611021445) (lf 11611021445)) (node (lf 105015105904807) (lf 927853678659469340) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434513) (lf 8781496930589865377800) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 9445804919216218685488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1008908577555300404) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 8781397857995132813332) (lf 1827033) (lf 1827033)) (node (lf 70926084153393) (lf 9445831958406169002064) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 105015911243935) (lf 8855365009061525962828) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 8707655926492527198244) (lf 16980353229) (lf 16980353229)) (lf 17248985321))) (node (node (node (lf 13221798021) (lf 141304359002337) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 14227767320) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688531386436) (lf 1099000917242314812) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621357445551800392) (lf 8560172049193664806954) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 81605370651179753903570950) (lf 3375413) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189365777) (lf 783713200071098398) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573321) (lf 9003074032256896827400) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 9445831941913494585394) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116558232961156) (lf 3228009) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 15033172022) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 7010564470111323176980) (lf 5973385241) (lf 5973385241)) (lf 132507057856721)) (node (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 950356288330924052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942040) (lf 8781496945983028166692) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17114816755))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 900814488306286620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 9445399573259522048008) (lf 15906480325) (lf 15906480325)) (node (lf 7449976939) (lf 7231925414389403238448) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 3547567) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686289) (lf 837764092583641132) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966728) (lf 8707655914397899292686) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735727) (lf 9445669817824467091516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3959676955) (lf 3506545) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 123158724870216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 7674728321559367811092) (lf 1007643) (lf 1007643)) (lf 7852679219)) (node (node (lf 11879637129) (lf 1080943082922541072) (lf 11879637129) (lf 11879637129)) (node (lf 13893181639) (lf 1062965521542905892) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 8781695104366632828964) (lf 1892547) (lf 1892547)) (lf 141304224768189)))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8265042144118633463824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 1153037514493132842) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 8781695105466144456742) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3178789) (lf 1171595) (lf 1171595)) (node (lf 61027123585039) (lf 1080966172666970140) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125265038) (lf 7231916385199915925512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 8707800048277673082928) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956873) (lf 3244369) (lf 9731956873) (lf 9731956873)) (node (lf 33538661834789) (lf 113261375242286) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 7010501419716539875348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 8707908145663846449220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080612377) (lf 3178881) (lf 2080612377) (lf 2080612377)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 7674611236765148987428) (lf 6510321693) (lf 6510321693)) (lf 1135041812513980628))) (node (node (node (lf 2483200005) (lf 9445881521099197104318) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 138546786828312) (lf 59926672416811) (lf 59926672416811)) (node (lf 5167996939) (lf 950373883201585212) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 7010609518202224869418) (lf 16040927463) (lf 16040927463))) (node (node (lf 112159850840196) (lf 3309867) (lf 112159850840196) (lf 112159850840196)) (node (lf 131404458746027) (lf 1008919572671741980) (lf 131404458746027) (lf 131404458746027)) (node (lf 62128917192781) (lf 7674701293364533772296) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 7674692309255023198258) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 13825065012) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 7231889370199221420052) (lf 1728711) (lf 1728711)) (node (lf 111225898279995991998988336) (lf 9445804950002544263272) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 105015844126878) (lf 9371900865823608832078) (lf 105015844126878) (lf 105015844126878)) (node (lf 1040479) (lf 6936777502612443775012) (lf 1040479) (lf 1040479)) (lf 2105577))) (node (node (node (lf 2617368583) (lf 17249050865) (lf 2617368583) (lf 2617368583)) (node (lf 12684992683) (lf 17046683672) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082885) (lf 1153044112770859068) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 8707800044979138199594) (lf 16175145191) (lf 16175145191))) (node (node (lf 87420906365067) (lf 3424567) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369121227842879504) (lf 102265185058846) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573265) (lf 9445399576558056931342) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438094895) (lf 8781505966376422457404) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691241495) (lf 3195245) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393259) (lf 109963645616186) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272277) (lf 8707664924895688933396) (lf 15101272277) (lf 15101272277)) (lf 132507057660081)) (node (node (lf 10847144907794593103878) (lf 79168327057424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 1004406080929234964) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 9445588739837034741796) (lf 876645) (lf 876645)) (lf 16846250171))) (node (node (node (lf 9740205138888510980100) (lf 3326217) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941189349391) (lf 900815587817930780) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 7231862342004387381256) (lf 44535523139599) (lf 44535523139599)) (node (lf 7181262891) (lf 9445534703238575964208) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600770206283894702214) (lf 3293509) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1080961229026328720) (lf 11543167020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906933904) (lf 8560136005003482988558) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773452495) (lf 9445777904215524180028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 3449251) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 113263388508236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810635) (lf 8707800032884510294036) (lf 1810635) (lf 1810635)) (lf 16577880243)) (node (node (lf 15637733513) (lf 94567664025616) (lf 15637733513) (lf 15637733513)) (node (lf 13893165191) (lf 1153037514090479652) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 9445795905419894161444) (lf 1925283) (lf 1925283)) (lf 141304224719085)))) (node (node (node (node (lf 1138823) (lf 115457138711704186634616894) (lf 1138823) (lf 1138823)) (node (lf 129204361732267) (lf 8855355968876922372112) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668906181) (lf 1062965522348212272) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 9445804913718660546598) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3309861) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 14227767324) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 8781442887394336833544) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824868412175078228012) (lf 8707908134668730171440) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697059465) (lf 3473749) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 138550143057966) (lf 64324987412517) (lf 64324987412517)) (node (lf 729171) (lf 8707601874500905631764) (lf 729171) (lf 729171)) (node (lf 62129856716849) (lf 8781695128555888640080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509813785) (lf 1335320) (lf 6509813785) (lf 6509813785)) (node (lf 34638576082975) (lf 139654889193596) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369933) (lf 9002776810074652622884) (lf 8389369933) (lf 8389369933)) (lf 2023655))) (node (node (node (lf 10000343173) (lf 70927023841393) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 11677319192) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 1044938474623066172) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 8707709972986590625834) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729937540) (lf 3178801) (lf 112161729937540) (lf 112161729937540)) (node (lf 131403384938639) (lf 1080980466318344220) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 7674728314962298044424) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 9445579740334361378866) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232299) (lf 16912449588) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826967) (lf 6936768486617095995412) (lf 1826967) (lf 1826967)) (lf 132507192107185)) (node (node (lf 10773348927599370608674) (lf 13826023502) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1144019321196232862) (lf 950352988990685192) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2089183) (lf 8707664933691781955620) (lf 2089183) (lf 2089183)) (lf 2056315))) (node (node (node (lf 11208302727) (lf 1157564759124345056) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 1080987063388209176) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480331) (lf 1099008066416705644) (lf 15906480331) (lf 15906480331)) (node (lf 16175145189) (lf 8707908131370195288106) (lf 16175145189) (lf 16175145189))) (node (node (lf 96216999387271) (lf 3440955) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369155862660497424) (lf 116558836432926) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 114912724066449) (lf 8707601871202370748430) (lf 114912724066449) (lf 114912724066449)) (node (lf 110621361578709332299202606) (lf 8707746011679214305340) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1677910025) (lf 3162479) (lf 1677910025) (lf 1677910025)) (node (lf 138001528610987) (lf 123157785346106) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843417) (lf 7231970434992514236436) (lf 1843417) (lf 1843417)) (lf 141303419117745)) (node (node (lf 15503581351) (lf 79168327090192) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 1004396186398179364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 8781532974780047196196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 70926889492541))) (node (node (node (lf 9731907719) (lf 3227925) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060967) (lf 1008901980485435420) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 6936723444023752441864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 8560136023695180660784) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842271574514024582) (lf 3424585) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 63225878454323) (lf 116559775957036) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728707) (lf 9445579720543152078862) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 9445804925813288452156) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10478164998020038606868) (lf 3391869) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33538661785629) (lf 138552156323916) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056415) (lf 9445777882225291624468) (lf 2056415) (lf 2056415)) (lf 64329148440629)) (node (node (lf 1351817) (lf 9664118800) (lf 1351817) (lf 1351817)) (node (lf 57729796874309) (lf 1004406082137194534) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 9002776811174164250662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p39071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20527fac5050a0e0f9c65f4ff387860f9a7f7c06b0a8d3f5e4b289729f531a6c16c8f9d92ae3d1e4bd88c085ff1ec4665426983663ea2006cfd7036600343128fda801b33240068f9d194500361008cc30c0a079c640862f1fae09a400681f903660bfc17d832118da012c0e686210c4e331465f83c11e8e322c7cb867303aa177c452897b12893d1e7a38269001a3f8619b81b3013608b27cecfd704d2003419b81b31f393f5e134800d03663f846518fd7066e0c3c1868775026633241938c6c9fc3094c6458269001a0cf47ebc267195121a6434895c9fab25e44514269835a09a24a4c7b3198500367f9825300190bf622389550d39072e45f82d8801b3fcc7f082011986079c640862f1fde072c6518c8b1fae3f5417e88b110ca22940eb800d1fea331430189489feb09ac7f9c0471fe53e967d288a29fe73f841008cc303ce32043178fef0396328c0fc8c99036607342f186010c42189c3128cc5197e332439283c10ede0c6c65489491916026c11680b50692040465b82db065e230c0ea886790ce229a4a4c3130ce622e42ef886912913f860fc8c99036608c47f98fe119153fce11882011986079c640862f1fde072c65181f9193206cc04d8ff3198e011c0e685e30c0218843138625045a331465f8cc9048619bc1e0876f1952177c1a48945196e219419788a503a93fce04d823103ce32047f781cb194606cc342822b05720adc6328cb700ae0cbc0e988a310c6252c7ed82011986079c640862f03f232643008621198a3fc639286489fdf07e47f781e71f2d3fbe13881f9193206cc0f38c8104fe09f46638c650d0a02847f6c25304553fae1e28067091e18f41fc426983ce32020e5c1b3039631b40258269039a17947a14fe5846e090c7d5cfab19150c4e339821484d3072c6368133009607e464c81b304620c4c6458fe503ce08046408f9719863f543178f43115e22c445985ed0be617e43b687750faa218c4328867199222fc45289470c0a075c7cd800d00a231942ef802f0cea19cc0bc8cc7198a09a41b582c105b21c2c39787011056332a7f4c6c11fcf19ec33e858e9fab08c47ea4fe5839631b409981b306193f5e645823103f23f5a189c1cb18da04cc0d9830d04aa33141188133009607e464c81b306b2088465b83130bf200bc02881e704023204661827b0c5e1c940eb8fe385b23f1e4518979117d0c4e0d98f42839707e464c81cb19160c4c118825104aa32a466283271992079c1008c81198618bc30187251f8e0d6465b827b05b23f664618867129e19227e3c77503660c3a189c1b31f8e178c2f2862519920c9c654834f062600941164fc78366073400b80191f8e0c4c2f9822c9f8f0d3c65483271fb233227d3c34f1f8d072e0fc8c9903663e9c0e58fe1846e33147cfc0470c4207320e5cfa70402330c10781f903ce3e5c64c81b31fba179431081cb1f3e0c446628447004a19cc3928215115e02e443181011fbf22fc16d4fdd83663f6e02381cc9fb306cc3128775039a00641884fa7841e07e464c823103ce08046408f97198618bc1358cc50ce6180c3928fa704293f5e0f3820119023e5c661862f03aa229443288b11fab08547e9c67304d633127e8c97b11613f3e09683009f9b20143614fcb8786013c31383e29f930f0c027862707c93f1e33f822c9f8b156c28d4fc392f222ba7e0c1d506063efe452897b11953ef64ba88f49f771dd41894fb9853a089a7dbc25d1f6b011c05a4fb392b23ec64ba889a9f5f183401b81c49f5b1a24053822c9f570d3c6544fa98c4a1dd4189801903993e9e4578fa590c6252c3244fa384fa09fc6328cc701423e86342822a9f3f18043108cc50ce61c9410a869d115e25e44aa4f9d861a0c3c00c85e503991b2e2d285570b991b1e36385e30d953e6e0d780570512075a07ec61f101503ee07d801f01f932ee63c8ca9064631b250aca151f3632ec259849d144528567ce8cbb1432128450a4f9d9f3a2e942518ba89f3b12ec2578ba09f37130425a84a9175d32ee50d8a1f094e284a64fcc9f1a3a0c9c6e54c9f864a0ca46b14c9580aa18bc0eb4c91992232ec64a828d193d32ee13c8275197532466418c910506321a7ccc0a70b1d3e5e6408c9904e6322a7cac5bb0aba13a42e64f938b7613f42ab85469f2316ec2af885d0b9d3e3e2de8f6e9f1b026c12680b4883f0acc7c54411883e10442a34f8b8d0a1c0a7c4c82f0e093e1e343822a9f0b0db47c1c7d70faa17fa7c0cf59032a3dfe0b9802e88630fc41f981e283b318bc0ec442b886214c42154f7d8786144c31183e69ef71a0c340858e9ef324e4328c9811235193e32885d50c9d3dde4c089389eeb10d4226491388861262435c86b12253dce2de83ef0876131c2494f718f9a08741c6836a9edf0fbc24b4f6d87de16ec26784929ed71f4c41b4f698b76136c2d385ca9ecf1f344094f65887611ca7b1ca47075e28fa383c685045d1c1638385eb0e093d860b6837506853d7e344858e86cf0d54052822c86cb0d9c2c683649ebb19cc34d4f5b8c5a19d436d4f5982b205c40ca4f57857e078a7aac6a90d7617fa7a9c6ab0d7a17fa7a8c175031d3d3e0aa814102c53d3638b87111de13d2e6638cc50e2632627a4c099013a163a7a3c5f70bc6012c0e64f45835e0a3419d82149e8704cc1884f418356070279fc045016d) (ReplayFast.packedGroup 6 0x25e4457833b012631947ab82bb198e32dc7a2c6751e8920566618c99070e20547cb800d18f20acc6638719204e32a411f901ea04f06e418785f304ae08b280fc68f202f22647a382d8902b06e4012830c8677003463c823f0356085c8108675067620546634f97837209c47cb8fa7803e00940f185ed06293e5e13881b91f2e078c0108065062a31942f98277204d3e5e13885eb0c7e08bc663827919150e1e64c81b919020e1c138827d1f2e09fc13d8c65198e32dc050868506b208ba1c3cc99001a31e40d5838712f2225c3478ca91f4e3fdc0e08031006e31b409981469fef003480f8c789f4f06e40068c79046208cc1208c8b198a026c7d3468f8372003463c81ab06e208fc3478cc90eea405c662860d1fee06fa80bc1b90eea003463c81ab1fea06f47fbcf4319753fd630e800d18f200c401d8037197e31b41e185131fed1a3e0d58611064a06fa1c3cc81193206e40068c79070e0c3418885e50be61dd46649017001a31e43088337115e06ac5658c8b069e32a419281bf1132226c4bd89751182239c16c868f07121c2c66287d904b61b0a565c8af1146085410985d90012075a347c337001a31e40d583130823322c1a78ca90fc20e221c3c8af190232640dc800d18f206ac0128019005a04ac09b8135026631b401b868f070e0c3c2f285f30eda1ddc3ba8cc90c220ca40e1889b113a25d44b2895912e640a4565822d1fea32a412c8cc508221e1c3ec83928823003463c861117822f0c2828507197e0f941f38411088e330c392869c9feb003463c83290c22096c66287e11fea1a7a815ccbf1ff711ac1f34acb801a31e401b81ab065218440e1889d12ca25cc44088af114632646458fed042a085c31786310012024c6618cc703a63194565902b195209bc7fd878706fa0512815c00d18f200dc0d583290c22070c44c897b118209b466282d90e521edc6654acb97862bac1608cb70736063c5655029801a31e41188233045a322a1c3c00d18f20e1c80bc23f04663eaa1c3c337001a31e4636803703560854645834f195232ec0de889b12ea239c0be83868d1f003463c813318da00dc00c8025115e228c6408c990356175c2ec81d503ae002402b8c65202e0cdc8108c8b069e32a465d823f0386226444d897b12ea230447382d905ae0e24080868f016a096c6625021835608cc1095017801a04cc6368135004a32640dc830f0bda1de43bb87751992408466290170419408633686732042409e1178c8aa02f003463c83290cda2f045e19027045e322c33a8cc70e721c0c2479016a04f003463c81ab0cda2f0c8128c8b0cea08cc6638213058232dc19d839d19522d0441a87ff0725409612d822ca0471c2c36050218ce619bc64582b9198d407e30886091292332280ec60d1e81406e3048948a03315642a350178f76151a80ac00d18f20c7c3d98cc8a02718247a05011a01a32fa807c6430a8d40360068c79063a0c7c6368cc91fb701347be4fd3836a003463c8ca919760c5c1928ca319921dd47a1400d83ce0032008c2170022177a4a7c8c310c725d44a741cb8cf21b0a0d8c17902ee00ba006c1b10396322c64081f91f2e0804661862f1fa63fb443188bf19320b643928cc504d606c40068af09fa7072c64581b30ce633143108fdb03963f4c645500b871e32a27f6c1af114622bc0eb8009042d3f862d7880e9f9f17941884f9f9166219c7cd4b318cea331a586c5f30e012bce430801295df0ac4032822b0bd6078a472c28305b1072e12981ca839b228c4bc88bf05ad072e0e686851fc2072a0e6c201198607e464c8cc70e32072c19b81b1001a06cc1298af30eca188433f81cd002e08b2432c7751991072e0f38c81039623944328255161923960e58201198607e464c8cc70e3200344728255043a1d9459848e58402330c0fc8c990396331c38c81b1001a06cc5798f9f0ec9072e0e58ca30402330c0f38c810c5e06b40d8800d03f232643428fa318ca015c13e81d71146218c45f88e504a62bbc1a78ca905b20e2438587250fb2331431086c29f471a140d980a105723fb2586c1f9193208046618cc50e4a079c640800d198e1d9413f8b0c8397079c6408201198618bc0e5886311463f041298865836200340fc8c9903663e8c57541cb83ce32040e5832f196e080466181b1001a07e464c81b310ca011c04d81cd0bc618841158cc5056e1c943b28af290cb252c0f38c810402330c31781f9201632620e5c1cb03ce32040d6800d03660c0c7e7876f18da3324025862504a607320e5c1e719020804661862f119621944528fc11192218c4a581f9193206cc0e5827d04fe319466380a10d0a08ac805c255198a1c9430186488397079c6408201198618bc4658865114a3f044648863036200340fc8c9915d60954662872503953f960c580f49f8306b413881d503ae0cbc02b8cb7056a31920d8c00d03f232640d982312006178c30d86210c4a330c6628cc9046e090c6458ca9013608ac1168271066e3f941a48ca3196e06c43b781e7190218bc1978fc0a01318b438c8648a00f1a1c2c7500592ea2562801c2311fb940060d981cc8feb20243fa8f489fff3f1c16f4ffd821231927fdc5050a0e32fc7fcc3c31fef11bc1f3488b8782183c28383d088d711ac22d858e90db21b44454ff58f0e111c7fa4815857a32da406c80d0af2)) (q (ReplayFast.packedGroup 6 0xc01b821918da22cc7a189750eda20521f3c35b198a04ac4a38cc9018606e40068c7917822f0c2088031007600dc65f8c6d07863d0c2f2877911ee32a441987e115ea204c2d785ad07cd23de1a88395029e16b43c2c58f1e921e12208c12b128e33240068c7908220ca44a18c6c8f0b117405e441186b633140068c790256251c664861101860cdc0d581c5113625d44738411113625d44ac889712f222bc1ad8cc5001a31e40958947199218440618337002206ac3398313043209c43c28093196e31941a3811919520bdc3f0870b1eb91fd67e1889686b7003463c812b128e332430880c3066e00440d588f70fea05e41a8836102ea0d6c6548c8b196e20cc11c878512e2071444b8979115e3d141098cc7012631941328119055a02d400a80f492e3003463c8031007632fc23782650179251e0dc8775062123de095888383721de418847f597822f0c1c487f490ff24d447b4865853e08aa3fac01104ca1fd2419c1b9001a31e41928865062120564b887828feb06e43fa867f102a026c11548158cfe04ac00881b905d63f3c36248099faa225a3fac12b018600440dc800d18f22f0464587f5002e205411c8ca9068e01240228311196e32fc63685e50be61dd43c286c90d8a332440483290a0e02ec28e82ed161520563fa80311916030c19b8011001a31e40d5883306d621fc0f68c81102a225c4bc88af11060bdc565828902323192441c00d18f206ac13882ab1662085240ac12b0372220c6618615102921fe0068c7903561d4439f8cc3198e220c33a889712f222bc10a828b061d20ce09580c3002206e41a38311196e17942f987770f0a1b2436287ff0e7e332c4198cc710360bac57647f5825606e45e08bc3017a21fc18885e50be61fd4364487f817a023c64580c3066e00440dc800d18f206ac654823910fe1b1c3a8873f1986331c30486750c5a086445989751136251c4418007006e177c636876d1e85220e006901318f121fe645800d18f232a411c80bd001a31e45e08bc31e92200c664832515e1205636285f3062104ae061800d18f22f045e18025003204dc0958231102a32a41a78353191608ec3c38cc4902b08c4061800d18f22f045e18239048a322c66283630f0f02f41c4c45f08e2163a095c00d18f204cc636803701860c2c09b812b005a006419b8011037206ac5e08bc3102a32a465d8389198a05f43c38cc90c3a220c3ec87cd0716239c4ba889b10fe07140a286130a0a40aa441c00d18f200dc0d587970f66141466181450c12220c0e28935113d1e1e0068c79006e06ac30881c5113a259444081450a0a141c3c38cbf0cf6187c1f285ff0ac2081c3efc3f1085d0e26099800d102a32ec6548c6d01860cdc63c81ab1f5e226c4ba88e7071233243f0817d07150e26099800d102a32ec63c81ab18da3ebc44d897511ce32a406183370f62332c3ef8388902b003463c813318da00dc0618337002206ac7fb834f068e322c65b8785102a0ca46648aeb198a0c4c459897511360702575c26312e720141ca4815801a31e40d581c5112e25e44578313042a084c66286750126098c6638c65055a2baa3c3cbc1178614142838cbf0c3e3fea3c2c287061f07b464040c3802206e40068c7903562054187830d0bca17e43b68775003204cc6648c6d0c2200dc19481c5113622744ba896512b225cc0618ca9071e0e4c12582630fb2322c66287870ce61414283869f0f0a32fa061c011001a31e40dc830f0eea3324186813318da0ca440a80c2959f04cc4a1c045028d205600881b9001a31e4118833b191608e4805433b8462402c0068c79048a331404d867f06751f7602b81da8f0b111c1f3438787f6193219dc24d04590a0e1f9802e81871db42f985e5001a31e40d58611006e071444e896512e61e0c3c287d90fba1f842838ccb198a32fc3aa846f0d81004e1e08507079d004664c81b9001a31e40d5838700260cdc1418271102a322c11980c3159e0cec65481f51fee0d4c6618f970bf21db4185877519923f4c44b8979115e250c81080110126331c15f8c649fa7003463c81ab17822f0c0df81c1065200c401d8c6d005e32fc7a4850f029d3e5e0068c79046609c40dc81ab1e863e5c6368cc7006e0afc0e08c65112e024c4bc88af04252b3e0068c790bda18fc31c8cc7198618247cb40c3866e00540108065159e31943ba80c31991205664c838700260a0c138800d18f20acc1a78cc7195208fc80f871903ea330a141c3370372003463c8815159e078c0fa863f1986331c30487191f2e322c1a78359195232dc11f8283203d3e5e0dc800d18f206ac11982790cea085445989751136070401b8f4318d92b3e0dc8021062121860499020902b0cdc0dc8bc30bda0c2c3ba81e319920054034806518ca030c645834f06b20d847e98cb7032a0a040c18ace8187003463c8611035609dc1198093042622cc4ba889b037e0ca40a38c6c80270e1c0dc80130d1e17b406181e28d1f06e418745dd837217ac2f981e300420c52061c0210619004e64c83871f2e06e40068c7903562f0c0fa8cc30c1220546458233061e0c343b68775025604dc09a8133199231b401b8329037a225c44c897912f6218445789431182004466382bd057e06546328093042e177400982d701862b4a008c6750c5a004219dc00d18f208cc0dc868f112e) (q (ReplayFast.packedGroup 6 0x6ac1548c6503b2320415f82b1198e322c33a821505ff22c44bd88c105ad076619782d7118625d40ec83908553030c64c8007196e09c40088ca3001a31e40d582a919020cbc02b82d71f8e074a154c0111946003463c82a919960c0c4ba82ff060b0c7c3d88cc88607030c64c827111860b5a17fc89b03790aa609580c31932001c65b8271001a31e415488bf12f222bc474886119160acc663881b03060eb2154c0c31932098e13882d683b71854362412b800e32dc0088ca30682322c19b83391952095c1c740c3800e32dc13880111946003463c81ab0256332418f86110ede030c19b8341191606dc14f829b054231946408cc700ae0cbc31881db114622944bc897b112e232c182800506760712061c30f04c6322c0088ca3025633243b7800d18f20c7c0038cb704e206ac1978303119a259445488b5018631941568cc70cea18c41a540c38126015c061821a84c70044651812b19921dbc0068c79063e001c65b827103560a7c14d82a118ca3204663832f00ae18c41818fbf03b507662ea81ab114e0752095c00d18f204ac80d81d88257001c65b82710022328c0068c79035619b42ec826319020cbc1548cc705420ab417f8c8b18ca33141a080570126187439f81db114a25ec4588213025608c47e68ca8855300446518007196e19d43378c8b198a0aa419b83391f4e32a2154c271001a31e40d58263190217640088ca3000e32dc197867519160a7c632805703b622944bd88cb0cde331412785db06060c5c4b98ca884c70a6c1538b31191507660ec8263198e0a9c1548c8084c718b44a441d983b2331417f8263198d0bfe0038cb704e20044651800d18f206ac15082a7055a322c6408c6507ce0cbc02b88b310ce076a131c1d9198a001c65b82710022328c0068c7903560bfc4bd88b107ce322c14f829b18ca320402b832f03b6229c4ba896304c50f9e0d5834104760c4a17fc1d9198a001c65b827112c2098e3d88ccb10361c3c36c41d9800e32dc13880111946003463c81ab1fea18743d98cc307ce32a4131880503b2322c1a08acb19020a9c1528cc718ca024c10d88b112f6258417f881b0e2a1b62565c007196e0044651861d0f66330c7fa83e71952098c40281d919160d04138800d18f206ac19781d5114622944bc897b112e22c40e1821b063a023c0498c6d18ca01144aec119016907660038cb704e20044651800d18f206ac14f829b054219fc6328c81198e1b0c02b832f0e161d540ec8ccb0fbb229c40d897512c61b621f3c007196e0044651800d18f206ac18b83e70472322c14f829b18ca320402b832f03b220240e143e78022328c0068c79062e001c65b833904e206ac0e2889712f2228c457821515da322c640829f065e1f74632434b83b6002410d40078022328c0068c790356001c64082a3055e0af415d8c991916331c63282330cea23dc45988b912ea23b444d895d037a0c7c664901b0022328c0068c79037a0c7c664831d18da06ac0e0803100763fd465f8cc51e963df40dfc4470d39001e13880111946003463c81ab1f56322c0038cc50c1a19cc11d81bf063e33241a582fb072225d44598217000600240e0880903a50e460d5889b114e070400081d28697003463c823b0c1a06ac1898acb116625e44ba8897114e070400081d7055318bc4a44007872232a47d58c8b04e2003463c81ab000e0cdc1a5823319320aa41558c65198e024c33a86311f3e086a1a5c3911952001c1a6834b066e3eac64582710022328c0068c79035606fc565831d063e25e46368cc9112e2bac7fa81c087233eac64580111946003463c8317047206fa003c0111946003463c8007037e0c7c6648805072506fe7d58c8b001a31e40de88e7112e31944bc82c107ce331a003cfab19160044651800d18f206ac118823319320aa41558c65198e19d43188f9b114622944bc897b112e25141c881bf199218443b781c3000e177a1c8c0111946003463c831f07223ebe4028cc89f570044651800d18f206dc14e82b71932331c3188fc1114625e44aa88971f5608fc1208ca9198a0d247cb4fab998e0044651800d18f206ac0de831f062e332465483491f4e33147a5860d0cde1a740e08447007640427d3c259037f20141c841bd801a31e40d581bd037e00c401d80370c1a184465f8c6d198a33242378f7c9f2f19fc04d90249e8f3d1c44c49718c7225c27a2c8050c3a1b22575c00d18f22f045e18aea997702942c74b0b81363ee257ac1b91f4d02fe30e880e817702ec00b80be95db09c414d812b19152bae309860d197e3314026846b1ef925c603281e287cf19d41f348f78cea0a3c049821691cf015c14481ab11ce075c2ea85d9037e1fd420848e78356228c452897912f6225c45881bf0bae1042432c1a7145520ce0cc8a2a902b18dc380441181260a2410b43e7851618c47f6438b8b4a14621adc0a110c904ae0068c79047206ac7a28213198e024c1568c64818717640ed40118186003463c835b198a0044122823b1f5500461ad8cc5001a31e40958947199218440618337002206ac1f38261049a32a464588330fc219cc20881c5112e226c4bc8975115e256447382190d3e0e2c0478093088e319408c80b7008a05f4636441186b6331400883e7049a322c339812b128e33241308ca90fc220cc0068c790c22030c19b81b90356) (ReplayFast.packedGroup 6 0x17422e6c5bb0b99172e2dd85ca8a3b13f428e451789fa145a28dc4fd0a3511161e3844487c30f0c1f043e387860f8a249c5bd0925174e2dd85d287f30f141fc422f836e08ba114c1b7045108b60db822c845706dc11544958b7a1252248c5bd0921125e2de8496893316f424c483b8b7e20ea418c5bf106120de2df8836801b003463c40118022328a18ac1b906290c460dc8310861b06e41864f4383723d0a0c9c5c1032506362e0818c831f17040c748358b7e20d241cc5bf107140162ae9004a07f1f1c81f4f778f423dda7cbc1b71f2d3eb60db8fac9ed315747b44f598b823d622e7c5bb0aba173a840c5bb0abe173a0cac5c1032941fe1f88546a0fb12dc3488f28a0f70fbc269842ea0f310d422550778042053283ac56110ae41ce33287bca0e3038c834c175075e06462e0819087cf1e8c1f350658b7a0fbc2a349618b8225823f3c7810fcd40162dd9064923b16ec2b0885d20d123d634e900511e9142e2a684fb0b461a441e590710a16241648e8977120a1152838c5a302fa1fa422a906f930e24264a089088fcf13ec2d183830fcd41b6490898691470fac7ba840b1113222448147e78fce050c451506b911a1022834c4e70ba5419e06b80dd005d41962d384db0b99418e21d90618b4e1324239505f8f961f242ff505d899a11ca82dc57b0b1a204a47fc97711fd41662ff83570f361ef282bc6af20ad22464778890a09716a4825500f8b52403a82bc6a30bfd262e4c685b71316207a7fec5bb1ff923763e285b7073a1e6440f46cb8d96237282ac7c5073a40324fbc1a313ed403e2dd900e998f17041f784d3198d23ee48588fa9edf17047b75053816200ba7b7c0f31edd145627d850a87af145465f83d70d8941462dd85ce881b0fac20645198ab61462827c3cb081124864a0892092172634485504d807a02d24a4c1b71291412e42d90148a3313f428c4cbf89fa32fa184c4fd061125ae4b6896aa09316bc35a880aa08f1e7c32987bca08b19743578762a08716bc40550418f9a0ecc81fc5bf10961e7441a45198f22146281ec8570ecd3d462e08f50a077215c46550398b5e204245ec8ef117940de2688f8ea06b069451e50338876163a818c3770fcd40be24580fa91ab2354816c98111b940ae27d83cb0a1140a63e088b4a04f00f405c48d3931a234a812c6f52035407e1f58925931a2494295501b8f421e8c2ff50158b76139c2ae85caa023264c488c96d1221403e27685d0a01b0bec7b0500b8b820ecc7a84ffd8b52173a7fdc551097a171a7fbc0e51ee53fd6280858e9fdb1f244074fd389b2125a7e7c65d0bfe3f3635187cb101514662d685189f8b039c7b9438b89fa0e2a7e0c5a709c617327dfc58d101d3ee61928dc29f5f0ccc46bc97711ad3eae49d888792ee221a7d3c79f0f3617fa7d0c7d10f9e17fa7ccc045028e3df601280bc9eef14043e7877a9e9713f47e24f45851e3a0a664c5bf0fa60ecc41d4cc781ca124a661c4fd0a3132fe1e98514990318543614c6589fa145249fc941127d076e33c873903b52f0e099830c978316fc1da86ef10712cc60ad83f30a8d2bb62d4880e95d71bd437c85fe92ff21443ce85bf0f121e3c3e3897e9597185c3cb497f9062258e37086e70bfd25860b980d70319252633f822a923724dc47ec98d131523363e688cb8b5e1ad440848c982ea17047a8836902b20c4245ac5b70f320ea440f433b8b760cea458c3ef085d22be1c887e6914f26044bf48a393062214286489b923a1f9c4bb8982912b0bec196488d923622264c088fc910b25dc48e486192fe1b2e4c0898e8bb7246c4c088848677157c19d43e78c6e20c21c8cf7712fd0d9e27e87931ef617fa1abc7890f1e17fa1a5c94111290d064c0888c867716a442c85ce86731f043f3430f8b761b2a0e0c03b03810c262d583d30a2d0c1e2218f6c860b026c1598fa0860701dc0ecc8a312f221ba0dfc6850e0106f630286488257251c3ba802d0bfd030e3cf900e801f06dc1b38f99045500160088ca3001a31e40d58bc11786030c64c812b000a08c41198241047e322c6628ca9036e19fc7cb809b06ce0d5c1c4800b18da00dc18e812d001e070c44b897911920c1c3b78f451991003e5e18bc1018632640068c79000a09046628233191608fc6548231036e19fc1b38f9706ae0e2430086111f5e1b22005c0450179001609580c3193209c40088ca3001a31e40d581d9000a002c64081bd112e25e445788c9037e0c1c0079021060506fe00280c31932003463c81bf198606f444c897b1182225c4bc88af0016320409582710356176c10a8c8b0566331c38c82d88607322c1588ffc84af250444441bf800a002c0fa8c80800b001464081f50022328c0068c79062e32a40ec81010256030c64c82710356330c30481bf1996001c46188bf12ea25e444d88af038200c400190211916095c0eac09b016906fe0068c7900220c1465140078e5e0b62002c0111946003463c831f199204ac0618c99000e32dc13881ab065e0c0c66186090c5e0e440ea8975114622944ac897912f6225c46581c1000a00ec7fa8309197e33142ed900d0e4a06fa181c011202a328a180c04505533d2405a400b801a31e40088ca3000e32dc197812b04e206ac0de889712f2228c46481d300160c020ecc12b018632640038cb704e20044651800d18f2)))) (q (q (ReplayFast.packedGroup 6 0x453618d831f1ba5451e6fd91471e01452e35a86b7017141b63cc898b931616ca627c62104d640021dfc5c10b7e0efa619c3cb0a2930b683683388427024c13b821297eb13542e84be797ce313c5f5831f18592f9e5fa8c33064a2f9a5fac31b062e2fd28a4c25b1291451e18b8ecea28b08741b54921844617fa468c92111a122561bb8894a28723741ce815505f61e647d7cfaf132123560aa82fb073a1e6482a88d50665450616c8fd19fa2230289fc3ef09a210ba894d129084d44f6434869c9317262c49b41518b5e1ad4239414b82a200640a5513b8ac2199421351398a9a426a477c0a111dd44de30a880ca26b03cc24c51338f821f9a898c66b09f144be3ab85caa25b224c240512b813608aa894c0431fe5449e1e3858ea24b1bbc63c51238dda1242890c3cb1db5447e31b8fa0a1730e8485c511d8cf217fa818c7c32061446e3e98368a2330afc38151178ada114288ac22506d5444e47c88a0a2233a4c2838d4aa21f1bdc37985fea21b187c1f1510b87f2151a884c0c715f524164828508a20f16647ba90990a1144164848994a2071e040a183831ad1440631183de93130d0c471c8e3131143fe04b80b4a1fb1f4c41d50fb87de124287ccf5520be202a87bc2b91f1543d621a892ca1e71ad4272876aa1e301241f050ef8092188c1f250ed87d63d5a875c19501d303a4076802e8b8f01942e34f6589963d92874c84b0f8e439e3ce8830a1cb1e6484a50e38cc617fa870c6271fe5437e488893ca1bb0fbc27a4a6d91fa242c3e086cf103a149c2404a3d8df21bd41ab49f78cf21b124baca6d147a25d44fb50db9222264c41150d982aa058a86bc04907c543563bc8f42925716dc0aa87991256265440e50d388f6404440e50d1812e02e2867c545031d43362ae85cca19711442b587e2a193166c0a087810a19431e3359082a18b016c04650c3876642fa860c021028d42fe3e988349127244444950bda0be163a85dc469017142e63688820a16f1f0440e50b588e601241f250b3808a02d2858c56b103925e62ab8978a15f1a744a2894ca15b0d8c2c750ab82ea0652854c03f0119429e0128146911b223428450a5807a02e4851c01f011912367bd848d088942861f78492a117411c57ed05f101d2bee1f5847c95f3010c1f04af18c3a1b0a566c43d0b1d25d68458afb12ea126c51e8af105ea29b484f8af9093a2bf40cb8acd01ca04a404280bd12c202742a18492a13f0bd40458669025210ac0248b03812e02f2580c55f10ba174a578cb0112ea422c57d8a3d160612cc2508af915fa3e542bb8cc715e1422e580907b8abe3eea583c55f10b2172a582c04901792bfe04585610cd641ea578cacd032e29b24bad08b1602138c57d84d715fa10d42748af907d628f42aa84ed1606157c19d8b050b3e1a44578909b15fe1694828883d10a62c1c3e086cf12ea4276808847aa1370f2c28a844b2133241c48f506b876a40fa4b7c599079641ac28a486b90d625ba444c4091112112a578ca3d15e204f4536509782b200ba84ac7c10b71424e0c98933831a05d41dc416982d224ca848c6910e6d423e31183e2a11728f4580830f15fe153c845508d8da61202845c30f15fe157c19d85d3160a20f44298b0714da1f043f38af0a1133d047a382e0a06b3de42864b01960240d4536413982b204e2843c92512314216060847ca10718641f150458e1a11ea7e9c09b01793f3e027862720013e063e388309eaf10d423d4f4f809a0f8a598c43b09252c2e36883a710452bde367847a95e719ac2154aef8c320f7a4c6c03f0086145a4c0c3db18c925ee30e861f0f7a150421349798b4a172a4bbc04b0a3525d640e879915ed25b6250869112cf112c23d890b120125963298fce86cf1e2c1b343d789fa0f5a419c5c11f0104ae0dc812a833b0674419495f8a9e3d3a4abc5bd1fa5254e42b90448383184c0e049418b822cc2477c1b715dd207e1268b0a882306b42084313835e0c4a0e9c1ad03a5171e0da8f5683af06b40eb4217835e085a109c1af042508660d78218842b06bc10a421b835e086a1e6c3c107990f3e1e083ce87a30f041e841c58356071223ec5b508f9143627d850c8a1313ec28445b38b66171a2dcc5b7103d06162dc8184904316dc410481d8b6e2072412c5b71049120e2da8482890316d4240447b8b6a11ea23fc5b508fd070e0d581c291c723bc471492f928224ba495c9411255223e4a0888e90e725d443945df92f6177a479c97b11e522664bd8898928b25ec4ab490792da241a295c9770a5524a64c0892892072604481492d931a24b246dc98d11b523b64768966926b23b44a948f991da23e243ec93510f921d649a887491d72594475488192ca2202499c97915e524c64bc895e91d325e4474487992f221e22efc9450bbd15c64988570925f24cc2b8492d925a15c2494c92f0ae114ae494852a925724ac2954927924e14aa7fdc5b31ff5403e3ba8fc1826a0c4265fc5590b5632fa411c5b710450f9e2df83e69f7716ec7e04f8790b6403a5e1c1b91785222e01c888a92e306d44b848f7835e23da1adc1b706b50c160db83049ed706e47dd4431836a10c220fc63f083d328e0db8f8698f316fc7b549138b7a244a383c1b70e0d0f7e1e183de87cb0f0c1f2477b8a021dea09cc5030271078e0da81e2844f06dc11345d18b76) (q (ReplayFast.packedGroup 6 0x4242957c6cd0c8e1d8a94fc5a50a2d48b61d890bea1c7196c87147eb8c6e1a042ff47e585aa30222b2c7e50aca1faa604c6930e6d300e050868524592f8e1f2847297bf2f8c6018c09047e2f7a601c235253d2f8e60d8be30472300a94dc01f0169308694d92af047e091461052af97c6090c5f84ff98092187c7fc4c1d97f2315c11f8c2497db30745f652ad8dd61b942ff52ab8b0215fc2df85c1077a0dac8a4c09b22914aa60dc81b706d94a9e3bd85fea4531a2c2ff4c9580ae48a20d6c1ad19294a960ee806c983b307411f8c38a547049405a52a1a32a192294fc23317d54a7600d80bca537312460d824117d54a660fa8764a52f026c11352958cea0852949c87311654a4603b928f90ea227a946c5eb0d894a2e43c80d095d311e451141a183422a82530cae9032e2982940d28115c126ae4e489ab03362692944caa1033e28aa943c197250b066c52841e18bde0784017528380be016c1635281834a28e293fcadf07962b6293ed26115cd49ee1d18b44a4f3225c7e188f6a4ef19cc10b52759636066c568527383362a92063cb17018e27e2938c66f0d3949be23c8f5aa4db29d40d28a3ea4d72c6c4208b20a4d30fec2774783901249423b7c6110ede1e0a933c5810afe16fc2e083bb077a08741b6526587520e7456b526380aa492a930c39b16c9497e0d38ae0a4bb101c325525b824a13d292cc675042d495e38c92558c5a192a929c101016d494602b82952495493e3168648a49b18dc2de85bf0cf21ce437f524b8c62075a917c675245d49263859218a48f27644fa819713c949160508706a48721cc461524183ae48fe325923d926a22b291dc05b01ed48e60498277245f48bc16b523781420ac41155235846648ce0198f4086b719fc127835aa4633ecc34e51198cf218fc39e848b223148be7e88216a457015c915522d857208aa915c62f245309f47e3c2db1f8e075a913c5d50bb21a72912c07711f221da911c6d7104148862a28831106a487e31f82bd03c5487601e811723a12ea65d48ba5094a2eba5d0c4b71741486e25084a717452e8625584bd17412ea624f84b11751486633c86c0a0fb211483e52178ab616b43c88c64a42b1ba41fa8490a42716ac21d84cb0d6248461ed8472a17b16bc85e44218842186402183e4920b1534482520f8c2a18743de520d8aa212942d9409f8262027c017520b8aa248262ca85b2a40f292465f8a4aa1731f1485c520580ca470a290c993132a244449f847b0a4216ca901c6cf15ee1e6486d5201813608ba8ffc0430c3210841f151fd8cfe188412a86c4a3f7094c02380bca3f30a8411551f792d624f28fac5ad0b5e3fca8f9c61f0c4620328f8c019016d47be8f78e3d1b9608cc73f51efa3de08d411f8d98a3df36b411c8e28a3db1a1489551eb8b5e1aec40851e98232049c2494e21802e38828f3c029003a02f26d3cda723ce37541218dc4a3cf08fc1208ed49b4f369c74482451cf1479626485caa3c7006c05a40fd8b5a1e5407e8c649b3f367c6fa82371b6539d618f8d869c6b1a141144d8f9b1e38d473a82331b7d38d611b823b1b453886012814e9b1f38d471082411b1d4786022814ea3bf16840bf45c78c7e171a8eec5a50aae4142513c1a7144d476e41b88390f463e828ecc5930b65475e2c984b70b6547562c984b10b65474e02491d1812e02da8e7c09b016d473627891cb8ed6122c3b151c9836a06cc10651c78096013c28b51c58bc61c0a8e1c1e30f4618fc41d51c189ba1ad43b5513f8ab244fa32bc6570dd61da28dfc56b08f5441621a86cf08a2441440e51bb98ca46ec66151bd9986319409991bb809a051a8dcc5790af60daa8dbc4eb0cd210ba8dac1df0c8946ce00a80b6a363030c0f151af9eb246b40ca88330b160fdc24951ad8a86056c24991ab888600ba184c559061146a62ac842ea34f01140248516a13b1b5c1f58435213a2092833d18b20cd43561b590d506c9469630a820ca34707741615067a0ce3dfe8c581930322056c7bf51a1a03620e206cc0d901be00ba8cfc08500fe00ba627c047189d467604b80f8a3373e84812c835204a20da8ccc08b0251465e3259195926a22828c9c58908e546460ba8190a31f14d42a1842c81c30fdc0708492a31b022c8b0518b82e205640c7518986360cca8c3d113079904e60b88138a30b16bc35f8810a307192c8c0c07722ff21d44a8509f89d6427a8bed0550d9623728bdc1710b1d45e624584f4a2ef00f405b5175893e45ce21a847ea2e31adc408516d843a0d9284dc1770621425e0ad909695ef12cc21a83eb15ed41162598435208a426a4ccc64910c626626a7c5a722d9142e259850a8adf15bc0bf4bb7862e353a594cbb70da62ca280fc5b5203d45be2ae84e90ba545b627185d0a2d71f0c34887e8a2d3157427385d2a2cf0fac84351658be61b128b1c2fb07360ddc759512d819644b40c249058b320f2c48248d1925e261a196c50d11a20cb244ac8d11129458633484eb0855457e29a9050a2bb08cc120823f1c7d456e11c823b1d0141de00a9076a2b3012c8abc625200145560268ff2a2a7039c094491b8b3210d44b787212135108e411891b0b65105621184150a8d454637f82c6a29b4534249514f8b2214328a6c2c1092144de30b9136835f06bc11981c0a28f08e411f8e309f73451c8a68fb91d7d) (ReplayFast.packedGroup 6 0x12fc25e8a0ca7af1ad426e8472a7ab039c9e9c4cd27a310ec24a53cf8d7e204a9e6c3910fd1226e3e18693113540ce2de903281e30f7428b40eb81d603c29e5c64b079a4f26479894c898f10ec26390faa78f0ec48124ff58bfe3e0c7fa53a5897a4e929e2c37916bd4f0e2558b6aa783066c4d153bf86e2477a86dc6cf21b63d5a98cc59326314ef625b92faa7773ddc4b153b9921e23fc9c653b786f225d29dac6cf15394ece3e3884d11954ec609f850ca75f04fc59c53ad803600ac0a353ab9e9202f22b4c4b315ee1b3c21a83eb121e434c2b4852aa753330c28e85591f954b469688834a74f12f425b8b68a74b12945c353a389622c4a9d0c61f1fe54e7e09d8162a4c349ec9308b54a73b23b4456539b9eaa204a9ccc2e5043a0b0a8ccc2f523314e5e0dc81b706c94e5642687c720914e4e07386f112ad4e462bc8834a71f03840d8538d87d61274205538b8c3e187463253898a8214cc3349342a70f1334598538583362a629c1c5eb0d8506160ab8184a703238c3f4537f8bee1b0a14cc6d3053142361f5908c91370dec3f4459b8b36226a9bec05b005d086e147821aa6f721548b4537988ca43c29bbc4e3061d4dd62bb8f6c925f24bc47053738b4e13842e640f580ca03d29b8d1a7016d4d3e225934f0fc52fd65fa86ed09aa15dc2bc84910a8220c2876c49d21d942a683b90a8a6df0f4c215536d899217329b5c4e9061d4da60d8858e8d1717fc352843d044a1a2a9b3c8ed11414d962438546930b25ac4c2536389d61daa93dc3a924f54d86129930ea6bf187c1ef510993262444884504f8966413a9aec55d099e172a9adc68908894d662518f74a6af0b4c51f5109896a10d488453558bc21c0a892c3b122490e2e2ab838aa2e315741f784cf08510a0e1e2828288a71f8c2b5845290b7216c8b850cb9206229c865486b89760b4c435532f8aae469c9975353899e0fbc2ae91291c554d4630f8615084d2fd642a8bf4a69f0f243be92caa69b135c187489b8282226a9a5c2331ba54d263e087c316c9102621a8408a68f077410653458f2a1af440948938942032c0c2889325e14d0e045842ea683244448f5031886a242c49685258a4a3d5a4c4c98920614c9e2f09326a2a306d48a852c58bde0f142fa83c725894cfe00a80b8a67b025c99dc05b01e9438602790e08ae314ac2b85339a3e60f7a99bc09701e94cd62f485f70d894cce5ef8f48a6633bec754823f1be94cbe2ab838b211e4a7a96fc6fd25bd4cb6053822ea2cb17948b24563847e37da22ac67f0459113e227856308a9037e06f81dd058d420e20d9082a65704cc1b453298c3e19f436053278bd61b0252ec3f3010610b252cca5d07962962992c26b0d8d4c8e126930ea643188c0248ff2a63f0994363452f8a5e163a98ec5bf1f5a026c2c787d104594c6e2f285f30d814c6621a849f0dae148441151738dae03248b9531787e610ba98ac67f04514c4e24f91d8a6231884800530f813602e2986ce431c6208fc6d0530b87ee1262984c7c710214c1e0738494a60b16f41f79018a607028416540f181e200ba980c2111c614bfe35385fea5fb3bbc72e823d1e514bee24f8b86a1bb10b486e842a93171f044c552f987de036a97bc49509320fbc27c4a198962286297ac08108550d16108834487af15641eb486b8da64bc44358736a5e712ec36992f110d64242978c6d322e54bbe00a801701e938ae2ae84cf116133ae6d7915b1c55337e67c8cdf047233aa8a8c5f1036e17dc8a852ed845a178c80052e98d2a1cda555d2e9093e2aaa975c0a9015e00ba974c49d09622ada6cfcd9f1cc74ba412082331cc54ba6754823b1c5d4b9e73d8da9048a3a42952c0df07e64a92972ce7b1d0a141c69f52e3885e10a4510c6191fe50cf672e8ec9067a3bba446c4bb096e1284510440989f61664494407d911a102203dc07b000201f2970c823202245ca96fc0eb12254b761d78f50a2bf06440c9857b22bd428626990a0a5b7157426785cca5b3064c0c885350af617328ccc4eb23314b5e26b85cd0a6214d424992d58b160632619c599186545ae2cf916a94db20fc53640a38aee028a4b7c54d12dd25ee30a897a83c306d40f04ba997422ea290dc4ab24352c2e3cc8b0aa5a705640c6515b8466456a958c591256147962d391e4a44301a491051f98d0a47e28fdc09b23f543262a790c8838306ac0e0481f836e207a3bbc7770be617b4381877910754a7e2ab929e960f16a458351bf8d9e46fc41051ab892e12541fb91aaa5a31e8c3d08fa112c620da80cc4fd2031123625283eb08f5028e051848c92cf10d44b3496d886a167c4b652cf82ea17043e685af0b1d4b360ba818c98bf395c74b82351dd130c66188bf1063e317a44dc78111361432882c4a1220941861e183c720c14b2e2ab85a518c94b1e1e385f5078a17bc26b92c709254b262af85a720a13c7e78e8e950e263c7a963c0e70e021242962c70109314b0e2c6881086bb0d742c752c1896a241295fd20104dd4af673d8cf304ee38e20a8c4cb07860f1c0a852b9920e24f2891c4d9078e0f14891513b87860f1489d52b7a56e4ae42ff52bb8ab6145a95cc9a1034a269295bc9c90bfd036e06d844309254ad642890e6a5674864360867b106141161f585a10aaa0f2c09f851512de24644859044a563152c2d950918976))) (q (ReplayFast.packedGroup 6 0x185439c86c2a9f7014c202807722fe193aa7cc3470d1d53de14480571f36033443e88aaa9eb19e439f86c4a9e7119484154f1824e119405d478580921e12a77c61921ad53b6316864b12963f5414581aca9d718bc325923d1f3548fe49886da807318bc20280350c1650fc0d68695247d004e01c8012a48318bc02b924092bb025c4ae4079929a2544a0d887500f153a63178e4ca9cf010c88654e58a821ef2a6fc5f30f2d48363be91bca227184c1e79113038142c6a6f8c329487068c5214915a12e151a240c3eb0952120245ec8bd12290e6e1cd8b60891b483436b8937121623f4858848ca9c716bc35f947e8a2b04fc28a54e18b5a13f428c8791242e202c026846b2219537e48c890b21d9537642990bf8f3a42faa6dc3eb124d536641e91dca9af05d42c750ad86c242b2a6ad0e30f794ec62ce93b0a9a71e7486154d1875e42aaa67c03d011a533600f80b6a99719aca5b54c98dae20929acc5a126b1531e3ce8853218553162d6858ea98715d42a34a3d947a43a2a60c78b0f262baaa5fc6190f7952f62f086370f2e1ef2a5dc7730b1d52e60589429061152de2b0842ea96b11948e954b389161c129c8c79d2722503aa0cc607283152c60ba87d307660daaa32c6310cea0a2ca3244119faa3f0c7cd85d908213e9671e8e0b051233da726cfa503ad322e7268405191552be2028dd8a95b185436054ab8abe174aa54ceff1c860a2c70954a7876a03cc41d85890b1a12642a18194a94b282c4208a10a94703a415a918aa9433eb433f8cbb0459527e04c80b6a93b18bca4dc6731f3d52660dc81b706dd525e2808314a70717849c14b11836a06dc1634b0f96222b441cd8b0ea92b1d7c17b54938ab60f927a6d4931e9a3b9c3868ee8a9273bac77987231df1524608c818ca2b752448ae915b1c4552466d28dcd046e3642a47c173031952369e4864ca91709fc36d50918d9e12bc3e0909112d2522648588fd1eae149c40e536d8b4e4db29efc5a3070a4f7aa43c03f029d2186430916aa25b0fac8965485872247621a2c7c306f60d121a1c7c306fa05b41a14f7182ea3dc2566cacd0bfd3dc61d78f7093131f0c17d83771311520e77e8dd30476390aa40d01b1f0151fe3e6838d102151f635885fea8f71c840de4f9f9f3e1042a3cc79d107151de41582c10e0948a627f85010b06161491453e3a7c62e545cc883f172d51d630c83e4a8e7112420083cca4bf08c43624ebd88f21c6c5c344c58e2211e42624dc1824e02ea10cc67304311e0e3c181c2926724cc1de4d59831a0eea690cd21034335640d089e49ab306640cd8a0a9a43298c92f89f49a27344c75e9473064a0c5c6ac4d139a2634846e883211b6d348618c83271b81344e6898d1506363482a39cebd1a9a0c7c6b44ebd86520c8c18e8ebca8e31c4c938546f8b8a282aa36c123007a3e32a35c611065200dc0e1528f806a4a3c03b546981a221f445b54678c12070a45cc8ad117251960eb8009042d518e8e9921d085151862c68194a84b13a42ae85caa37f23f448586cf284a060c8df545f80b64672444c7151111517634884350b462bdc486890308a14b5e26b92d6a8b729440d389d8a1bb514486e84f8a8b35164a2d8d230632370aa2dc323062e356aa2ccdd31ad60c7475f545799661014772545587e210b2a29c62321ad51462b0855f09f1513e38c87251e75436e25090daa51f4a3c0e04bb38b42168c5d9544d814208baa25c05f03c551260508226a88f140c27e814ea88b511475287171d39511638f87191e45510e3ba868ea883180c31784070e46192aa1fc607035a50f61e6943b91e62292a0dc613113223cca0d81c2a60708a4981822ca40b05d43e98cc918060daa8e1d1c3240a056c0ca54398d0e08b2a12c90b11fa5092a1bc6ed0f8e4ad2a1ad2bb0f2d50ce02b827d03ad442e061910aa8631f1c2d4884f101d50be3cc8334a85b1a1c11442e785ce50ae956876294b716b43e3880a94b3296452d54298262051aa13c4fd0a021e5aa12c48108fe149c85852d781ca4b5c2bb857b0926508e2a1818ca843208c8088482a83f1f4c418541d950a2cec0cd8ad2a83705041e75419880a0f32a0bc3590e0d5056186868f004217b40f1541382024f645b784c1172950462768b00a81f157c4299050a81b1a24115540b9726210c5c75409963e211458e539592fe4e52a03cb9110822e4a994cb7310822dd24c0c7930ab62602952c08b25494bc625092f08147162c051497b8ac225ea8a7c54b229d116e22d932898671534619532d82e24b4a57ac68926591776157835915ea1774117491b894e246a4b2c85712c9427624e909ca35b05648d648a3893a228a464d397119141162509044a80b19643de54038f2232faa00c7750f2d4ffe508884314194ff632c93fb87e2109a9fcc6fb09314e262b0866527121ef29fbc3b121f94fd637792b4a7e718943cb53f19ff629229f7c61d0f2d4fb63e087e8a0771f3481d53eb8a06140418851bf9046149c8df53e990a24f9e3ce93e58cce1ef29f1d3e3173e21145ce53e3908621045cd53e1908229529e1c3f509253dce7b982ad098d4c2e21d930aa74b4f0c9d28b70a78712f49e153df8d261fa29edc54b27b54f7611f8deaa5f3134c97c4b45808e4d821cfc39f1689449e27f9126a7b71df48a753d9a7b2280c2618b70a7b3) (q (ReplayFast.packedGroup 6 0x14ecad695af1a4200f487f818cab5f2efc5e6816128b628aaad6c5870a7656aea489280ab4b14b41ca87fb1ff9567e600959f2b4a3054ac28c112b5309044ba55a5980225d41208c112b425692ad3d58f1799569627e8ff91816563c5e6850716711dbe28085030ede0c4460255a38f6e303aad0c31f27d63012acfcc07047e25d2acec503062e0c9460289471829447628084ff0c2a4472acdc4fd00763fe46055599820601daacbc73f2b2b19e43815593811602ea9bcc3fb080a101c605937918195646029810500ed563e0229446ab0b2014ac2556b84fa55aaac6c5010a060d1c18a537d807a13fc281809726f9562e1228239182114be296852e898b041c22484c4ab1318c49289587a73a1b6a8cbc62d0066101c8cb8f40ab0b1874a1355838bc2178c3804ba5897e130c5d2502b8a9a40aa5d1cba3097612dc50b4ba39426130c5d1558196e60f2c5c8557f87f6443248bc1c1203a3b7a1afc5a70b5248621aec35f06b91316a3984011f7a245c262557d90be1ebc409557b94a2282c0d18aa0a97f0ffc52f511ba2363a843908ea6a2371c3c38a8e9ea20305d488d43df87be4404a5f5579a21e43a2abbc4d5160154fe2028cc4933b27344d782d313390f3e20283ce9373025c08d848b00ca26e2a7ec74b22f1424641f9090a78f1f4c9e3520587664812a1fc035287d506e01b941aa5e70b4c979491b87d6246a52fc03b14bd422e42b908a80fb166403e46cb873a1b2a889c03b222514562a78514a72b05449ca54738c1651ca3b7c31f0edd513e397944ea547184c9514a27846e289aa5ac79d2a7d505e33c94fca723214c9c853b1823652d299ec1172679183e2a793b08027183c009535b856e505a5d9c59717654b1696285fca58f4b1c2fe40a38b06028a053c0a726b55036053940c930316ac4c05123a24617f2830d0610bf905460a885fca71313ac9c445698b6e15a2818c5b520614bce06492f29237153448d486b819221aa555c5c3155544e62cc9138a7af16bc9eb51b7811646da42dc5a910b54cbe2d2932ea54700ec1e851a9a02212027f7c3bf03c601a47f75187807a43fa686c03d01364a8a52fc613230e0702521c0491ff211bc8d4910c85ff19d413c82ff0429289e13b809324ed27f61a881371ed5276e4ed8a2514be068c56049db93fa276c0d38a3493fb06a468649d7944e27f4abb89d6944f289c5218a86944f289cabbc1a9034a277aabac31d064237ea078c5ab01e144468888eb0aae714ec0c655718b82163c29d818ea9bf178ca6f556f893e288aab6c1b7002e00a40508f7e82e7512411381730321386630692329a1b28940d289ee99cb343470c828519c9343613f827d1a1955ae08482d711863ec44338f410baa50ca922c2b924894a069409289a50e4a22940d28114c52f8e9bb85a7200a2f8aa53c6fd294d4b6627192d8aad3152c3f34f818a663e02893c5ad224d559e664854520151136876890d1206168421a83cb089953761d894dcaacb24dc958440d80de191c20645238f3a2144a0f45218b2610d42909489103a24dc29185b2aac7158421655618d9e1e6440e522d8f3a48b2aafc79d10a2430a016c5ad0786007401681470a2d557671d8e27047e365aaadd1d721be43b2468c7c30b6a10d446855599c863a1c11b8efc938327044ce49d1a53e456496549c19342068c4d249b9857e03e22fec9b90bdd17d61be916a8bdf17d42fc85fd0bde26fe2f392b6937b163440549b9937e157c4d089a5137226f40d195589373554c4e089a1134a00b400e81491372068c4ce49b9888e04fc2fa85e728220cec36089cd13a2128434890451aee13a44dc55599f762672aabc9011232112c284c7db0a114ee61e5854f216243b40b093b8a277139c89d53738abe4dcaaaac79d10a22f02aa9c3c3003a00b40a3929ea24f1f342e08175224d5546420917caa9f16142bf85469f6719bc306869b1f6648caaa6c67f246d4b0e2bd92c28dbf2e2c3698b208dbb1b742ec86deaa9716b47e68c65078617faaa4c5ad18c9551e2d385caa5ff1acc97f55458b52172aaa1c29f05ed55063028405002554fe2af88530f7954f61f583cb12d954ee3129400aa73119405b538d8aee12622edc54d0bb630ca99fcc93236704246314a7d812e46cc8ce4a7994ee29e41e58a7c91f7025c99f919c88fb0fac1e58435271a23ec23e508ba1160f0c90b55378cce1d8a845c55b21152c9625e84a5164954d635c8766aa6735ac0b08cb2aa6316bc819552f8d9e5222a96c2f50cce1daa98cc3a7263154ae0c6858b198d54a64c9891121d9549e3c8880eaa4b10bc21583d50505548e24d8b06aa43162c2394bf590aa2fd2a8fc2ad05ed5476480845091a323448b5551b81e641a2a8cc79910453df60228f7d0291545e3cc83a72139441e2a69106a6ab19e49aa89f6a38f471c8ab510b9fde442a03ec54d079612741f5807caa2b140c8bd5129a25252daa89c42509f11b2e3cc87c520aa1b2c4124f5f9ebe0dbaa88c6d709053f863e48fe122c93cfe04b8f3eaa1f3ecc0e05419806a506244ac7811129447e3ce9479223e20d2a86c579281d542e3a194aaaa13380467682891c45228e1e588a2aa0f01341f0508ba42e1e442d691f3211554160d18a088bb7176c0b155038dae42c244ac141112a4322a80c78b12c553fe2bc9050a9fb) (ReplayFast.packedGroup 6 0x15e40c7918b0a6a46ea535c19f14d543ae3e390eb154948be0cc8a0e981f3aec7368279050a303a8d2c6190c2e3192897c19715c928ee0cd8a3aa1d743ac3e38a54a1d706943e3950d172d0cb63be832c8187030c7f750b580ae18bc13e8e4c9fe318f41fc4e3390a6477260ac5c71c25304e144828f1c1d304631091a4981f33c4a268e32981b140ca4b4c0b899210ec85a4a718d2229c2603c4d722a530161d790ea98030ad4a244bfb856251225eec60920112f3614282da977f1ecc407495b89161d1ca3b476f84f248ba0a6c27924b1004e0098bdd03fe004c5ee8201029a303a27fc87f12b62544913864a829b13fc6008bbf00262f740a6804704ce1dbc627958f2002455c7e781e718222f343008c1518162fec39295410c5e2f169e4864a8eab1c2c9924749a8ce09fc0e6414d8b0e16142808503029a0c441b6414d8a02140c18a8c05180e004c5ee84fd008e1d2418c814d17991d263a4801317ba08045df801317ba303c3b78b3309fa14dc296842d085e11948704749802607fc5ee44ff802607e45ee401380262f3496f87488027304c6078749006e004c5e284ff18024de444b8fd507ca497227fc2050e910f96317943280270f940098c15006e304c60786090e921d540dd9379114224d410281f318022fec31784ff2b0a3fc460844ff84de11a490e43e587ca304c3a485370a5a109c01e8749022e43121f2c749006e08143a4937907ca49720e2c0432741004e8978755046200dc6098c0f0c120ca40e2889f10fe1d2497184ff1816004c1ff8125181913fe3a4875509fe140c1f28bfb036a017c97552e3a25e048c3a4512f8eaa08c401b8c13181e182419481c50e9244bc60592e317f608141f2cc13181e18bc3a48043114224d444b8fd509fa3004a198bc526fa0f941fd841d249e1cc4606537d8bd24df2971c1f30e9149760f98bfaa49f1824317864aa25f1d5411880371826303c3048329038a227c43f88971faa1d2400983fb040a07cc6008bfb0c5e50cc5e2911d807a4312609c20b0e91222e44f887f11151d2688e8c01040e2efc607876f181e2efc0199379114224d4304911d18021d549278c0d0e92304c316864b0e1a44ba927cbbf00664de44508935223a30043aa826518225104ad64749981e493c5df874902062f123a4d11d18021d2c607924f02021d24ac69178a49f2efc0199379113e21d488e8c01249e1dbc5df524f80ee0154ad6511d977e00cc9bc889711423f5449a925d181a4474609946717f607d46078609080e495a88ecbbf24ba30340199379114224d488e924f181d44765df925d181a044c0199379113e21d427e863725c644740da801b17f6015403b83fb080251d460552e3977e4974606803326f2227c43f87490eaa13f428185370a5a3044a398c0b0c3201241f292e301660524ad7525d977e00cc9bc8899118249743b78c0f2b162f1408294870eaa08c413e82d6ab172efc92e876f181e562c3a183fb0e92122c08d84f6ab172efc92e876f2b16303a92ecbbf00664de444f88752b222f143a4811b24ba303cac6959b2b3f1d0c8bc559b981e2efcac5d58b182556363aa82312b3549760199379113e21d4ac88bc5114224d444b8fd50c12495c60989b917f6015431781ad00ee0b4c3254749977e00cc0dd874918024de444f88a110ea24d492e958d181e18243b79591178a08344dc9257182556760878076ab37111c2328a5f18155636ac68055290d5636600810f00664de444f887500ea0584ad3558b80664de444b8fd528ce521e0fa8bfaa8cf09fc931525d80664de445089350aea14b460685cb2b46493e3988c17880e193a3a4cbbf00661d5410382e305de07b49bc8c0f17f6228402a862f126a1d246069441225d1d2660b803326f2228449a889f10ea18243a4875504ca30443b785870b0a160c2ba864b00ee1c340818c13178a122ca3b957101f5305e0199379114224d43048755182e1924390912f84ca30423a4c0330e1644bc608860d28ce303c9bc88a1126a493c3a4875f18263034316925ca49f519c607912f1822183438585750a5a172c3a5924f1825519e2ba852d0eb61d742e553798eaa08c47a086110c1230543d98c0e9faf18dc88e4755ab3e1d54019959a8eab5674ac5959f0f6e303c7eb875505ee08140f68271177e2fec0d688a511325684a3347558eaa5674acf85750a5a1d7c2e64fd78eaa567c2ba852d024e17323b7c4fd26f11d56a438bbf2b16184401987552b42070c3ec889d1fae1dbaa43c2052b3d4b7e27e8503290d1d56ace959f0f6e303c3aa92df181a304439195b12b161844ac652dfab4a5674acf85370ebe217c024812708ca0bdc05c92df09e956963aa8c112b3e56743db8c0f2b62562c3088c0b12ea56cc34a958da54256923aad59f2b3a1edc607875510be1b1c223958d181656ceacf95b12b161844ad9887f12a21934202959aab675064acdc205177d5636ace959f0eaa1b1cacd95b12b1618442c285390c3e118c3618c0d0cf2304c41d87170c92253444c81c3064a0c7c603958d180956c631795ad83da2feaad2d46b2b4d5676ac585392b3e1df429682070f7950fe202943ea25f15d42968755225d562eacf958b182a1ecc27e95851ff208146058c0f0a6e14b45df842d080a2cccace8c06ab1730544ba958b180e567cad2958f0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9a292c98f132624a44888524ac071e74959d20f25654c663cc9318a5ef4bdc27a56018b12162c1b455ff8aee162440751a98dae03248d452d18f32159a726c7171cfd261672692d08fcb4f7c4c287e4868b05b42d18344abfb50b48734db78b2a1f0c1bb8db6abf7215c87955f9a0be232a471c1a5149d226e01e808c868b226c4718344abef20a495a55f581964232af9c843161551f6352947cab8308ec75555a3871a568aa6bd1491b3550d624c85fca8471e7441d50538156414a8c4c5432155029e053835ca1a71f043cc8157075222d44c78991114e235c3f191890fd1159e869856712554d3e36787c10b3e1a4421a9489120225f49a754078bb2085a9f0c5c106220c349f5877929ad4de61888d12a5ab06e40d98d12a4bb4ebc5205093a6f249745154bb3965a2cfc1be8a848817039426c840b003626ea4abc3571019102e26c80e50816145c2a195c10b124d2c96a858b2552255c37886ed0772064228bc0e512ae1bc437690928817039426c8517081626ee9a582f5233e04a24dbca5727c229424d9d4071719149e070843b2bc9145e37689568817006c07284d90b82102c09482610a2e14ec2a195c10aee162421d93aa8a2f4b341c7440b92ae1bc407292d7284614d42a185452b8215dc2c5843b03220ee4af989c523321b344e985e921ae0e5c03785fb0416268c5d993ad286a145c3de89bb107a26dc2a884b123b2108c49d85270f3223fc20583cb136557ce1c6929ca847255c37880e52125255e07284d9092a255c2c59422a5ab039401791ad25aa0382af8c4b1120955762bd836ca90334441938db2a7774eeca40515b89fa469c9d55147aaba456c11c9146a2b7456c6e44bf397962f941908bf2abdf1abc35a92171f4e013483a910cabdb4c448ab880cabd709f47ff83e4abd3290c21555e78066460aaf2c015003e02f28c1c0550c5e460aaf1cc930472320aaf0c6052169577e66d8da504ee3642aeece41050a33a2ae6c7cd06d953ee01a94faa6970f1cae6530dab960b128aec5d50bae1b6a8add55d046a36aa8a3ce3b046639f26cdd30d1b364d2c7434d9ba28e08d46da4491878a0f1c24885fc99d7456c675915d046a090c6cd515d9b5e08f46c64ceba2b645741228ceaabb71ecc40655d981363e5ca1c88108cab1bac32a8768ab8f026cae355d7813608b2a72c53129c95756a5b81c5084d40ae2cc902aaba706dcae58706aba31d9c31b876aab9f16b43e4878d101d57361e295c10bf9572e37885fd25594a76013929c881316d420455c9804a006405e55b5ab6a3442ae3c03d0179571613e8dfca98b13f4a6255c39b4256e46da55c189b2124aadfc0e91efd113e25983cb089d56f642191d6ab7702940c6451d8b5a14728e3d1c718c956e611982371bed205633c8739102956de35a80ba8f0f006409b8786ab6b569c11b8d1eab67009400c80b4807f00fc0a355b18ca60d5aa15c7890f1e199ca1555af8c4a3f72ad6c23b1a8d569e69c8d330482343a9fbc43522711e8e37c87a327ed3e067c08ffcab4b1c14ac1935290c320fc43051f1804a47c2586c5ed1619220e1b2888306d5568e3e693cf8b5e4f3aad0c79d1069566e3ce8829106956362d5855b18c9562e2af85cc90c323741be8860a05b40b41a1505d887641724bfc97f20e52c3e3e3884b102108a63e9836e82f308aca06822902f2163a1cfcb0f073e0e641d28ad6873f0e7c56a55559e92002a839c5610f3a214483955418eea53e2a4bd2cb1e9e0e2a880c3b32201521e15c805b0916047c07c52718e1a49c207cc0a101f1076603a81d924c552160729280a8ef058403a528d8bc24a329c2d38515b12eee5d583cb1775516e3c4877aa81304648ce53cda8122c6a9adc7b729554a9e0db935b254d4e862d590329fcb156c2a3406380c63f9292cc8110b5e02da8cdc5fd0e06466c37f5211846e041413b8a271fa33f4416d51a5a43a32ca8d0c4d7260d26664228998a2d709bc8ad8974a2c746ec0a550eb8b1215e490847cf8f9e1f4457591a0a183390c1438e129d6b155c8dd4e4d8f9e1f444b191a0985743fc00a919c978300548604999896e52148b5492f8c5e1824726482990522914a868829133206945a748298af2503c4144847873228fa414d25927421f4c3e7868f0f8e0e4c4cc90eb0b1a1efc2bc88471052458c5e08a5115c222540c7892f17192f068b1883d034a55a451c8a4f031e24be2ad81590f6246ea423c7d30f9e1a3c4cc90eb24b20df43e3839327420bec6138c2b0f3a05b42d187d10f7e15e440b8ebf2502211c0d288450b8a516c5298eb71782139426c8a3f149629341cc8435125e4032423c2fb06fa3afc4e489c514a204f444a8d4d171a156c8d290e30f7a17fc75c85130c56211c75a9455194210145b753a193322904a8681a516754df68ee814aa6f3050c09e8a4ea14f005c8535247a48e068c0cc8a38a5c70bec5a752df8ab6469292cc7d30af24964a078b5ea34b46943c987bca4b326640d287d3148d36de9e685b2981f401454c4999981e28aa423c1ff040a36dc73686090e5e26644234c0f8af2503c5508a8521d61f4c5488377134a268c3e383930f3a1f3c3e8928103522794545868f05f622548718a9f0ab6496475f87bd108a1e4c551955512c60bd46078a74a4b320a43d89258a4bb050454f52598b1a) (q (ReplayFast.packedGroup 6 0x16940d18f91061225b46138f9513fe28143cc869125a21fa4503897d099e23f440e8b0b0d9a3dbc4fc4c27984e280c5b492d716d64b46250934e984f1f042d18c2725ae27fc502917d0d2228043f4897d11fa4394585839713f203cc8c84c278f82168c187849b09e62d245a58b770d221fa4453917d131e2d6c5859071162d2d262aa87c10d9e51741f592d1169125b6b1d8b51141a2df496b936b20e22e1c5b8951716390c262d28f910f82157c2dd937713fe28343cc917d140205d41848a030aaa0c3c9b6849b140e159e36783eb0acd15962af8b9f12da2e4c8648781110a068c4c18a110aca3eeca088b810d222e724b6c5a5173e168c2af8b552cce2e740d191dd061e284426b84e317162e044b6839316ca05b417d88d1184e510c8de496d973e2e745c085a51f2a2dd45c583eb20e22c84369896d07921ec496552e1834627ea75aceb5067629428aacb3b171a050c1c687cd0d6e215c81d8efd101a35ac5bd878f1c42455477283cb08922dbc77784eb2c45425636b84a301924b823f3c7c30fcd3ad684a8eb514a159e687a8a4c9d6b3ad4b3a567796c62cfc8be8b529d6b291452a8a4114ae28e42d187c1075e41a48c580c101e6293475a8a4f0f0244cc19c854d12fa292447e891d2ac2294a75ac5a30b4a0c3c75a8f9109361df4529833914da25f284aca51212a59d2b1dcb3d2c762d82b3aca47148229148be8a56a12b28e40ba8a55148228fc5228a570b46157c3cc83a7212a263c45383390efa1e0452785a5061e46ec965815927620632594cf7b1651305677f8c1519fd59ce21d84cd01c2414a9a5c5fd01ca4d2c96251e3804e478ab38c7c127bd59be2ce85a116f159b61e48514acd74bfc359930d83be4c32b34c4e9084d595e490836aac5b132421d91888a43127c2905539809254e2a45c631291546ae24891aaabdf14d4b2b54fd85ea4d8a938c60324e1131601a84c4879f181c1e74121824253f2937c71724dd15b61e2856caab71f4cb164f81909e3e02a79c0332025516e3cd945aa30f045c8c345158b3a1452a39c03528e515f602494f2814715f40515437a1d21b8437394370bfa0d5a5f1c4e317c501e601b8078889b127422654f78aa2556aa51c09329ed490630492409fc33f84406526f851e49ba9b8c1b72945166e2a7859aa55b16942ab826f01364dc289acf4926e11a2e7c192ad0d1543e623c82952b1143ae3928ef693a33f3c4e8509b876a1f3a602d0971809120636b8480a09310d484d45e78b5a139435a904921d657443e490f88adb179c2fc9134890715b42415435876a1bbc0718838a04b0f141e394348f9f1f3c8124fcd8f2214642d688571f9a1f34af7880a92c721443ce865d0f16258cafb566790ba4772b32c82927e9598e0d88accacc3022c579435f90a61e742af920f06bd597e90b83c30a321e442d6855b0f3a40fc87487c71096296c96f87bd101e19e41f3965f28b64eb42ff565f868e2f0aa80c79d10a257dc9f4865d2a0159662fe84d9092119762ad87930cba1ef284dc49d15f50d961b2909b06d5554e1598708a7f7146442c95532cb10c26aa98308a3130ebc079918909250c2618493ad0abe3da426d83d3197e1e2c3d793fb159930160ba83af29323012b2ed217078614643c885ad1f9a57bca9b4aeb9eee2baab00c6ed25692b3627e89810b563e0c566536f89ba4dba007c55b09fa1f342d687910b1e46f4b00836f1ebe0e34007440b81b6102aa94c6d72a52488a9c5c4fd27163fa2b2dc5192cb34eb4a70c5190f2216b427e85c102ea1f34a70880f10160e347f395ef07ad595e2a281f50f795956900916aaca7124c2fe56518f6e08324bbcfcf12ed1cde3488736ac9f194c3b454e18b8205d43e694e0a6df19949b7564d81c60ebc176934b21563d640ad90532c9706d40db82c2a7fb137c9fe56499fce1b0ab23c53503195916b0f85cc88fb153424e847cac871b3c85840d98bfa036287ac5b521e959063cf879b25fd44d6ae583c7226a17f2b1fc5350a8a1ef2b1ec4590175007e00f81e2ac7745f45a85375a0e24a02605c5a718154d769ba935ca28b05d41d79144ac73488c204898eac6f21f406656358f6e10aa616cc2d0a194d8e3349362a06f1bb481b496f87d612744b755f5894e57d285cc2f1217158ce044820cac633d6418855bf876a51848c585fd2b7d51861da94a701e615140c947d1906e1f44a264f4599da3d147114839907220dc2a29460ac5f0ed41644d25a1860ecc2a290aa99a7334c69982891a4958b61d9817506dd56ee38392452b7558ae22c84670b1d58a642896278f3a430c940561b8bda586a575c6fd0bfa2baab12cfa121cd588e0229258ac43382c3908e0cac3f15ec0c64e779a962f0c73b561d8ac21ef2b0dc5f30e05586635f9042a7a703949e9561781ca4e1aaa3c4e32a8d585619d92808e6f12dc39b561392fa1fa2b08c8530dfa46842c490e6a1731acc32f876a8a4b10d425085a10da216dc0b690b90f8a1492240c0c90901583e06e806ca0630ecc8c845f5894217d43699030ac1b16a4b05c84f0ba158267ea81aca06340c44be560789d22db2a82d505149d53368e7826ea05b025c0944bb5a05a263a594d5d10e112c9e00a94cc96472ca45938bb50da22c8ab02c4cf0ba52ef626b94aa96532ca45de545d89425172593c6d70d9e) (ReplayFast.packedGroup 6 0x3c41a0885916750d0607880a7001e08c424188590682052c85384fd0b5a16e490b879110ae156c7e7804d237a50a45f3846b04623d9c409943919d527460a39429265516e60a585ad242e1e442ad804d237650a409795aa88d71fb430f846a8683003c2b480a701e204f41188bd517ae274469f885706821ff43f687f7189e3d2468a8d130f0e08cc1868d3506220d841c49164868335942dc8241046e16bc1a08d1493a315a405380f1027a120c42c885717322e544e887f71ad207e468a831f05d22c6c5a781550f322c2c1d38fae93a304f46b281271ac21c8c3db8d628b7308c46b28241046e345469a80472b5e026c7b392ec890703c442c957a88d711ac8694165807a428c05a40f182ca03c4184c0a70ad22cec8ee814b16f22ce20b2c00f0ad2029c078813d1ad64df40a58c5318ae08c45cb8b990b461f041848b950d264f7c77e89870d8e223c2d589812c9205940bf4309827a35acabd90a704620bd43338e87169e3bdc46a819716be2b841848dd31b3609047cc8efd2c9a2522184cfcf03fe4634a2b8b6e81e3003c2b480a701e20c2459d4341a3f634d2184c569027a003c05380f104622e5c5cc885f0b461f042cd8b8d06124a047cc90a72af627244e280452852419c84b8397031a030407180e5022e2c6c5c2936f24461b5c5b7898f13262c8c1a08911090605fa2b2c0e312910c26abd82310612345494082f51a7e08cc1208d351aca3e5c04d907112910c262ad82311f9e56bc28d40f181e21594184814b167204fc2af885d1f7616e2184c5650462155c42e83091f763e642dc430982760c222b2c0f125c10c263d8838a81e303c40a5813d0abe21742dc85651f760c24508819915cd15962b2907b061116e6118961327f50c260d18a0f2cb62822078c5a50b722744078885d2cee58ec0d183092cae3e5461349d18b721694b339199032e562c7ca937715ca2b8c24d84d715b22d2456e40f18b7204f4118885d01e24ddc96b90712c261b1c9a787051df103c642e8175046227442ab85a509fa16ecb2b89812c9203c485390b281e334546b280f1048208ec69f8f8d1a6916e62b28886814f16e4053800f2ceb08c41ca565b8f82166a443c19715cd16e60078231071e0e542b4813d271e2e644e48b4f0f32065c570957b110e596c5c6814b20e22c6c1d38d6d06920d1c69d8d5b0b72361c18f8d2303f2079c6a5942184e634c22dcc59d0efa16e43074887801e15a49c78b99169e065c570957b02aa1e642db8231072a0e3c3fd880110ae2e543dc87b70f5650845c684fb0a9e41c458d8b0b131e264432888870a5614544af83e9079201bc1fe842d16dd50860cb8ae102ea17043cc87cd09fa1464a6291bb086604bc96e854716360fa41d386d1031a0304072942117094e3e118833b072946660cb9198a2ab02d404d809906d543961d390e48ad315a452847e5899a10ec9c790328b73246449188fd112215bc2dc456994ae003c3f2833b22aa595ca08855f0ad22902b2bc231017545562af8fbb22a9588e09991e08fcb295c3f2800eac27584c349869516fd584e5cd869716f944ce118937301751f961188a3914821f94527814b21260cec52a8395226635ac2a6885d1492294c802869327f71b1c6b247e58b4a4fec52a830f1f22126c52987e513b241ec26b8a4b25a229323f2c7c10fca1b443678a3f149a03cc8349674a7f74fecb3a560796e20f2c5be50d39fce1b12007c00f032e434aa88c2871c45434e528833b21a544d627e9134a2ab06644ec50d3801e290452b95110abe15a40cc91552822283c8b490d2aac350444ec55118abe21742b45305a822283a8aad41113fd434e9b99029131e4774a0886511412280c502878120553ad60a18c328ad329545228a530b46434c0cc869113b23eec525400f8ad2003c053c33b1675003e4ba85691d6a04f419d8ae12a222e644e48b4f22fa2d7c1c68f711636003c0a58b8d22aa35ac5ca87b10da22c2cad18d67131e2dec382865115fe30cc5b7400f9ee20e340ba87cd0b8213f42d6855b0a32485c3c8800f2cb646ec8de804d2b463d9c3d5815906da443498280a6aa2315a419d957aa69f4d3c36886cf162d4d3e5c386d716394d363c8814aa333068c4fa4f6f9f06595a5bcc13f1ad5207647e95608ad33ad44ba8569172e2cec5708b99103a2dec5bc957b169e1f042cd8b8d0ab6168c8be8b5f20e22c6c1d390e5131e264c45389110fd21a445ca91b715fe46641f48b85018210d4a884b79903a2dec59d8b9717322dbc0d18a0b169e1f044e489c522fa2d7c8388b1b2a2e2e1407292cd02b605649754b4d894e159a591c3e907d6585c5c2481d834602cc50545698ad22b4c5728ae70f82166c56f81a313ea207456d966715c64b449a68adc92db04bc8dd481d95a6068c4fa87c10b364ddc56f45698abe15a459f8b410b461f040d189fb25ae3eeca088b37166a2cf425086cf0d225224b0945678aaa1e642b345698abe04f42b28569029620745c881a3141e4b5c7dd941117122dfc5cd84a10d9e41145b984e91ac235e41c990710e0920762b287c10b36052c09e855f169a45f45ae81a314124b5c7dd941120e22e0c5bc8b8f0e0a2c8c250945d2c0e35e22b4c565103a157c5a981550f32068c50792d71f7650449b58b8916fe2e6c5b985550ad120762b287c10b46))) (q (ReplayFast.packedGroup 6 0x3ec41898efd04d606bc6e943138432031c19b83128feb031c10e8a7904fa0a14709841f1dfd172e4bc8eef21e23b942008aad0e621c7c3958ef71dfe3bf430a8679160e1b0210cc0f704322b1c2d481270ba1086617780f7954202ec07b82191d0e031c19b823113aa27a42e5870b0fea139c777921d14b233fc721821304ee3f423fad4cf01ed172e4ea89e9046203dc10c8e87018e0cdc4f789f10fea20bc721921d04d633fc6e9821304ee22cc4ee8fb10b9610740e08ee4905f275406389ef04323a1c10e882e8feb08c410c8e87018e0cdc543821d1c86487401e826b19fe44346e982131dca1fd40e049d584323a1c07b921d145903de05d8cb301ee45a44ea4a598442096c05b8efd009229624eaccb301ee0fec11882191d0e031c19b8a8f13d227bc4ea8271043a390c4f8826b1ba600cc5468cff23a63b940e0928f112e00247e19020951b5644949821293e33bf434889f10b5251fa2e5c55d1dde172c2508577237227ac1f7914c93ab32cc54789ef043220bc74340f793aa2a4c10c8e87151a13542fe80c7012e02dc00a801b008e467407b821d228a0ebc13787d52cd52a4e10c8e870462031c19b8d6908ea2a3c4f489e7150e09c410e8e43152633fc04b91d3016e3b9402283cb265e2822549c0530426024ca344a8f8432043c7434a8d92f23bbc8788a711dca27a44f383cb14112a1e4f7882f905e2772541c2771c85086605d82f12af6086405d4a7b83f2374a10cc265018e0cdc53d824d03f229fc6598e431dfa0b8c1188dd31c32225c7e18219011e024c05b8cff002a01248b8940894f709746b480c7066e093453f8cb314f629fc6598e431dfa08c46e98e19174e225c44f8eff1f8621fc10c808f012602dc67f804909163b94a398eee94ff3bf47218673046208240f78ef71c2648743178f9f19fd29ee4f78aad00e628d252cc4491dc928c65188ef68c6b218c32743139c8608c4346831304de22cc0f3820103fe219c7098ef7035a32ca02cc63500b2075a518c3e51c2528be328902a906f122c87b45cf96f62e341e58b6e818f173c0639411106d28a654d8a99153a4ee454f4837a2d247744ea883714623a1c17880ba93ab477467f8a83106f27a44ea89e714120f2c7728af9184d031e2e780c7145228bc0718a7f01ba0bd47438c151c8651349228836945f33fc5148a950b9e031c17a8e87145e50d45628a87151d28be6298a7f050209dc142827d1db2390c77f8e132b7618fc29a85451fdd28a64f68a291d0e28bc518c10f234928be5148e8713da28b60848cfe945302ec17885ce93c73f547ef49e180b600f48ce84d1218920de2f58eff03c609fc70945cf818e2a842e7916f23ba278496b883714f6038c4f989e322a228b45148ab5152628bc5468aaf15521f145a64a2da5ae17f429a815b02b23ff49758ac6945317f44b0818d02e2467c65990f123c23b946b58161145228b452c92031461278e172833b158d27865588aad157e0f2c7728af92a0e54cc51a494181c60ed48af48378b9e45bc8ee90d317cd207e9da8aa68b9f20dc74385cf156627ba2e7c8371d0e207c4f080f31ad2173c4a089e31db227ce5488aa7073a2a2a4f1c0f31ad20b0477f87190cd63bda4a0c57b0af20ed44a049e19d0e33fc8af8109076a27cc4f189d513c2450c4ef483795460b3440f8faf1ad215742e78ffd0af220dc54d89e5154e2a748488aa4906f0ed48af82ad106d3ebe0798faea1832a4453a83991515428ea2b8ef6903f2a8c40f8e8720cb29d4417c2d313c9207e8328d6914f615742e785790af6207c53a882f1283433c41a482f94f625044178efe92831b4c54e482f98a620bc4a09408903f33fc8af818d14ea48847098289103e390a832cfaf20ca0ee476c8a7521463bfc92285c72181428e53a86d1154d41967d7906523ba428c2e885a917cd428e83291dd09163e045f350658aba58127d7d1dd19fe4d7454189e913aa28244f383cb1dca0814613d5072a652a0e08194cf196529ee3828eff15061b3c3688a7a950f28cc8a18a86974f08c412e82651ba63bf470c870d112e3bdc7ea8fc303e23eba55dd21b174e12cc5d64a67896628721cfd45120c90676103820503f207b477b8cb31ba6384c3049233232a493a063cc27018e0e7ca08819c873f309c1cf966524fd031e6138a67073e2aec2af94ff27e9031685180c7018a032c50350a393ea2b740648ad09577428c55d527fa1462b82930d2e316bd29c6086811314e1309eb0a8c26a1a750c43c88a850296424c6b550a38776498476c4abb95ce0eec56a92651db12a0e5648a830da62aea60ac27304ee09e460a43a194ea2a441d08aa6873f0e7c1db8ed89f5f51947094f998f3a51449594d69942a13cc7774c27a5022de48b791dd17cf2a6c5528aa3153e2a6434883cb1dfa4d7c7724bd78b3e4fb25dacadb0d222b925bcca63033b06744f24ac78d8e1a5c77e4ab38212043c538d1a519fd1a5e5388a7315621a5c5634a7194e225d434a8ab294e31a4c5384b2384de4afc4e4caf5200d16e630194e88ad316842d18b7e8a1756d4ad382332b59120e3e0850a88d749fc56d434189425222184c8dd073a2ed2007c3410612003c05383410ad204f46b5814b01e211ac8ee93ad178208c44e48f99008a414caf681330f223ee2235c13d1ad6052c8ee957a8683) (q (ReplayFast.packedGroup 6 0x19fc01786c500924632308c3fb1ba600cc4ea92330c221ecc78049d58202227c43a807700aa277221bc3fb011e3a1c6e98033023633fcac8886f10e221dc7ea8899126a10dc77b860929e60f9492b8231151e366a21bcdd30afa2a347728231038103de21b8eef19663a1c04780c704322aa425b8aab155a27543b486f1229203dc53b49d5886e3bbc6598219018e2aa425b8aad15563a1c6e983130202023c39c8eff13aa366c8a9914893ab023c2e58ee514de0704543928e886f0c4c04780c70b8604046598dd30b96046c7728cff00a610dc77b9457152608c4947443780a6172c7728e871ba61d3c54684ef0462096c23a81c11c86225c049827725150c4e7438cb3011e031c05d8231086e0fec1898eef14e227a424f84b713d627bc1f786692bd10c4e6e98e870b860c4c77b8a1329e510de7438cb3011e031c21b8eef14e208644f344379966170c18984371ded22c60fd8dd2884b08c480042dda3063052047cefd018e023c16e81270232048c7778cff196610948fd81fd1c863bdc3018723080e53ac0f28e12884b32cc6e988b1046208ec721809b23f202f477f8049098a3b9216ec08f1dfa031c05d824d14fe02ec12e8dd3049a390c11885c3196622c40198eef1c32225c44f8fc310ea0b7467f805311ee3bfc3a584f907f6566216ec0bb046209746e98e19114224d444b8fc31faa18341268e4323a604847728eff13aa519427c8e1307f607c45598ef6811f023c16e81251dfa3a1c777872b018e082c3b58ab1011612c455642dd811e00f406380bb016e026c212826e811f3a1c77e8cb313e247ec0238e432ab219cc04782dd1dde1cac55a8ef70c06101c5e68c1583ce384a55acefd1d0e32cc4f891fb1c865564023808f05ba3bbc395810103d6384c02a8273182a0b6c1fd88c3117e21cc7e18077000649da16ec1010ce6046c91c8cfe811f031c2e180b7011e025c67f810500a6289c13b89e9116e3f0c43e88bf01a211d424f8eef09ea1c2c16e49f199663a1c77e8dd30482386444c88c11e82040455a89f11dee1c9417049f18202046c67f89f105ad3d066598efd1d0e374c1208e19114224d444f887510fe00cc06385c3017609bc04d80b700923b94a398eef1e823bfc7ad8ef70e4a515c92795911c2626e467f4f5b8e86567c27c8cff07f656427a0ccb3048238644508935112e3f5430694671c2607d477b9457156519de39895ea842f1824317924f129625347ea889903ae00047a041af829a000c7a040b99ba63a1c01e868d0b86126c0928217261e02e47218d9b011e025c7ad8cff1dfe09dc39e89f709f21b1c8f983fb035d085e2e1812509361a34118825b1c863d6c77f873d22f213e467f83fb083a09dc04981af9dca06bc8898a5f112e16449588fc31272085c481867708a13d6e7e88ef70c123d6c1fd841d24ae3b944a68899035d3d6e13c8fd11dee1c6427894e708ea3b947ad9367035d3f463a795129f5f11e4ac44d69a3ee475a613ccb31dca515c5f3c0350c0e56448bf92569527374c3048cb300a63a1c0198ee528ae5644947886f10ee366c7ea893507ca495c547ce13060a3bfa546cdd31d0e18543a7857d0d8a27dc772867f1dfe184c7218d9b24f248d2543c8970012096c7e1814d1c85284e3048033113e228443a89352b22495c67f8a871dfd10de6e9860919663a1c01984f90e7a3bfc2e58ee528ae495c4a5894d12a23f5444c8875038256441188d9b19fe5534a338e128627374c74386150e9e10dc1188312886f15f477286130b861d3c27c83fb093600cc34692332226297c44b889f0b224ac47ea8fc310ea24e4ac8890319fe114454384371dfe0534a338e431c260ac48a444259dfa3a1c2e184251dde1cac01e93611c8655643398a1307f6080c77b8603179a2a32509c5c3084a3bbc3fa82030ed51096743803d1dfa04949b08e432ab2284c1fd842517ce3bdc67f8725012604245494a13807a04949b08e431d0e3bf427c84f1142633fc1018a271dee2a3c45947f58fea2e9625c8ba4982b3f2c10c8ee5006a4894a394a1faade287a5f3cefd1dee180c7438725008e025c08d80b904a6390c3398bcd1c2626e477f876324ae18b413c84f5129611d491f4bcd84e618bc325893511712e9e08d91cd09f12be6a33939d29152b1e0828bcc956b3a1c77e8eef0e56044c1704ab38e1a49524eac70b0eba1d2c77b8eff080a4952458cdd315663b94024849b0c1a32cc0198e19113e228443a886913aa22c430c8ef7080e1c8c0ce48b1809232cc86b8ff307f6156403b805100a6015467f8e1303e20a94458940893ab040425c84c32646275434e4ab39ba632cc2008a958892297a549ca9305b6230c45f88631f86085c2eb85d90c952a4e1398a8c951f219c1f28a8d83d2384a543c73d22f12966a3281ef1c2528b62088897038128661ff83cc9427080c8e549f184fa27760fa8e1293ab19cc72147f58fea12dc50c482f846253ca3faca1f097a284a2e5c61f21ad086620384011dee53bc77240c7818e2a8207bcc151c85031e07b80c709da52aa063c0c701ee0494a5540c781ee45bc063421388f22ae2063ccb30432031c6298c5704262b1c2d487cd101e25d49d588110c3a011c189c6c50cfe366a109c0f704323a1c2e591dd21e23b9408d8cff09ae031c19b82310fea390c13b82131166) (ReplayFast.packedGroup 6 0xb820f2ccfb1f6633e204ac105211102460879088811f02440fc80950122023c10c8cb303ca390c0f78e131ba623e467f82091dee18bc22b943b1f3523e61329186849319e439f824f05424c540bc87cd0fa6560c36142199ba6025404782491c26086477780550066111c2378ee50c2610041e6887791f221dc088807683cb02540f280910542452210cc219012b023c04881e51dfa025477b89e794f60b747218673047623d41028cb291eb180c22394f3113e228443f886928321a74772872308ca3bba16ec2a10d0a10da0f2c091011e3bfc0f282dd03f623d477b862d1966111c234846f1dde3b94a2b87170c0e277e5e2941891eb02440fe82dc88af1824223846908de3bbc772803b14310b7677f82dd1dee18b46e9860903ca023c223846908de3bbc772871700760ffc9e542dd9ba6079477f8091011e111c0f88e1308ae52a4234846f1dde3b9416e88b18c2600ec02a8401287a492a22bc09103ca115c3a8867f1902023c2d7809103ca0d6c67f8eff18a6315c234845f1f2e3bbc9e892cf06ba11e476c818314c91a7e029810701a113fe2378ee488af0794132809083cb024477e81e508ae51b4721823b1161115e27f84568c23101ca7644ff83f2024222bc1e504623bfc77e866f0122023c2238dd30c1a092470980951dee1c3407bc0f708ca115c77790f919fd115e024895c849307b404840f7996603dc77241e59dfa024404a8ef709fe07940fd8cb283cb13fc77f808f088e49c44ac8fbd10c625547ea809118a6315ca0c8ee503ca384ca2081ad24a23bbc13894a9052633fc22b846104923b641ae944883cb079404844ff9dfe023c223927112b23ec44aa8fc31faa02446e994f3196613fc52c8e4289ff023c223927112b23ec46e994f3196625547ea809109fe384c9288cff049a461a27fcdd329e632cc0f78090886f093489542dd841232ca04ac2070123184404884ff1dde0254743808f1ba60b7477b87310d3e08c46cd8305180611bc8a48e1319fe3b9413883ff2481024627f8eef012a0244047843703fe08c477f8e87088e314c62b8dd31b3611bc772803b0c2623d477b83ff079a4f2492b48f588e2117c7cb835d229207dc8c382ca886f13fc7778e871dfe1c7c04a8091011e1a7c21b8ef711ea390c33a846f1dca07a41ff8607179a384a47ac4ff1dfe1a7c21b8769012a3bbc743871f04aa29ca34fc4ff1dde025404784471ba60b7477b846f297e3b92308c1ff012113fe10c8095812207fc04a44378406024204acdd31d0e0b7404a876b1dfa3bbc39582410122023c22384ff1c2610dc67f81170c2119c63398273227a22e2308c11513dd164631f82b303c513fe0f98090886f1cac086827d192a0b6c7ce922685bb082c0484213a7a2084a04acefd1d0e374c120860d0122023c22384651dca00ec1058ef70e4a40744508869126a489c32440919d0e023c6598091012a0864777827b822611bc77280350802080477b87310c0e0b72131c2bd23350866234808e812b3bf40488cb3012a08c4aac82631dde08648f6830504e2384c1008ef7035a48f4a2042199dfe3f3c10c42639966023c22384651dca086477f91ed060a09c4709943f04023bda10ccee50c1632cc047844704023bdc07bd457019f50649e48ab2812b3bf474380cf1dde1cac07b809514e503de7438cb3019e3bbc0898efd0e56023c05989ef012b02543b540cf9dfa02446598e87011e111c2328ee50c16080477b872528ae13fca0c40b991ea506204ac201012332cc04780911d0e374c019844708d211bc7778ee50226184c2008a5f079a08c46cd88f910ee564403b8cff00aa55347094091811e111c7438efd1ba618341208cb300664074450886928e23bfc44c88c1113e21fc6298c5701223bbc395811328e61a7416d8ee50cda19cc138846d08ba390c90091ed06ba02cc76c89ef04f627743b540919dfa32cc0488dd32b523a1a048c08f088e3a1c77e8dd30c1a0904019901d114221a4a388eff113e21fc2328ee528323bdc31b80b9079a0fec9518899118221d413780b30d0a20dc67f810500a601d404889ed0992098c3814091811e111c45088690172126c6288c550b86164495884f7126e24e423a8651019e0254048892d0ce21a7c86489de819f225c43c819f019d02e638587430d3a19bc77f408f8172023c07b80c784ca048c05d40b981ee07fc74380b91dde29c46e980f7011e487467f82191dee182439880c707f6564c118825b1c8609dc04982db118622fc4318fc3280e192a063ce871dde3bdc39880f7243a33fc04780c729ce3b941ff8aa9155a2aac3b486f122922a0c53b4219841603da05cc0f7011e02e406340f7811e03dc10c825f8c42097ca7a8eff23f6011c0fe83131c8625740f28ef71dde19d467f8e1318261c5c7d74219886e3bbc6598dd3006603dc04782650176040408c8cff00a608641fd86111dee10ac03b80490c3e21bc05e94f51262026c77f926f1c85184667f8eef011e031c3a881db1dfe3e3c23c8aaf096e2ae210cc08f01ee099405d84371dde32cc0638219155212dc17a8aac886f03dc0478313824e099405d40f781ee313c04740f799660c4c07b84371dde374c74386111dee10ac398804913ce08c47e98d9a93cf182408089d580664222308c08f0c2a18441188d9b253a5724af291e70136)))) (q (q (ReplayFast.packedGroup 6 0x131c73d840115590f06740866f22d60ac43ee8e0083df3a047418e7d0e2233b408381ee8357033c3b3807b011e29640d58eeb1556044c4ba80b313dd06ae0478a59019e1d9c03d916b035625d436d83c11b9a372433781f51b1209fc87c8a810fba336a1e0c08f22d601ec067876714b206ac4ba86db088e00cc1208ee902260f0405881f51c1a0154a33827f116222ac5408edf10ea4f5403b8ab907f61294a3a897915810f06067808f00f61d9c52c81ab12ea0904774811313dd07be50993d115d106ae2238231016627bc0898dc91dd219bc1d540cf80f6111c23281ef1b4a3a047418e7b0c1a06ac73f8405019d06ae0f7808f00f611642338e83088e3694740866f0e1e0eac21c8ced08ca39ec1e0860d006606ac0fa8e010c6249443c188a5128a23cc2ef869907a21db43bf87d90a0a2b2c742443984623a04387866f1832306c8b5809b023603d470087dd19464a5c2c7835d22aa05d497743ab8c1a48c470c41ef80f6023c233845908ca111c0f7843912ea0eac55584571b96371c1678cda88af09045098ef1059e3b7a21cc46708b2119422382310166115c7798dcf1dc2101452f41ef811e296403d846708b2119422381ef12ea2aac1d5843919b6041414281f507fa362221cc9750482284c082828503ea38341fecfff28cd0eae4ba8aab1842296424d916b0136046c1d58be91b9a03d43378d890fba1b7423a8c2a875725d45558c2114b245ac04d8033048231146238c431dbe184c07a8e0d28ce1b74452847511e60f341fe84031856519c45488eb04fe03044ba809b056a1f746d3866d08721b541168afb066e243c1d683ab02ae0cc429540f597f648dc07a8175200d07be047807b088e119422c84670166115c1188a5903dd115e1188a5922d6026c22b8beb17d237346e3866f0c161a744aa88691faa231ca338ac711ca362466d88f91b89115e1188a5922d6026c0198917112e228444c8fd510d22304a338ac711ca115c0f28c451892383476a88f981ea0ac41ae821983122c8a0f2c60d28e101ee047916b043207944ba807b1e9a1b6c73e8da51d023a0c73f840700661834559894d12a223cc43a94731cf601249878101230601dc47c805311de33b236dcf4d155628646e68dcb1b9219bc301862d080e495c4a58fd51262519c47c88ef19b60a1423c86da943300cc1208ee91de2044c203860924ae460c4a888f910ea56444778a1280f745ac04d807b1b4a3a047418e7f0066183405d811b19da014c50c8a8f12a128663168ab328f60fec2028a191d0901ee4ba876322d6026c52c8aab00f6372c4f88cdb059e2c146e34a6587f60f8a03dc97522d6090477886090c5a01ec67c8105050a0b3c76f82df1186218c92b81bd07f6514c77d42cf880a2f9a03dc6090482046c98780450092359476f840524ae25344a88079283621d402a807b11f20b3c1588b1c83cb0864047823114ca29640f28a6f1df23bac7798dcf0c1a386408984070066227c4508899230621d449a88c11c1e01dc32582db00a218ac13881e294df023c52c823114de37346e58dc90c06044c2039257126a231c1704a6f811e29641188a6f1dd23bc4539c4070c1253cc8ca925681eb0ac407a41e5811e086411881e514cb36947408e831cfe446c3068fb31c321f6c4508e85126a2acc1fd84051433514c73d41e5846208640478a591432079477c8ef31b9e180c04841e594b207946e68cf91de22b1c7a394f283cb29640f28dcb19b6180c3168fd9158d079652c860d1c32228444c893511822b1c67b81e515660fec202945319e507be77c81ef1b9d024601980909433023c08d8a5904321d8c08789ee8433023c8b5809b14321d9c5328219150639f47408e830e2229ca541c08f1432299410c897500aa1d9c52c8aab28ce22ac43a8aa9048219bc6e490f91506336a554cee91b9a044c019807715270fec20094ef1dbd2a0e13f808f12ea45ac33787dd150108661188a831cfa36947408e830e220862541c05514b22a0c77c8eeb1b9e044c0198e19113e21fc43a947300ee3b841fd94ee9507519c13f88a51faa226445f82db0226372470c8ee894cb29940fa8e0094e702f45588049089239ea532ca7314c929ee089810519e929ce118808f14b228640fa8d891c1a3824019860d0226422250cc08f22d6026c50c805514e63694741803314f62a4a539ca190afa023c5398a5915522a0a555cef90482373a554c57d14e627c2549c9f119da49444558a8f90ea02ec005810128ee34fa3eec63104e20ad493187dd1b4d2a36318958724c52a1e0db8f8328712a0e0e78a8319f2339477c81051ffe4942541c9750482373c66d946704fe04147ff46dd92ea45ac5418ef928ce09fc57c88ad0cda23b411586dd056a206c6d34a838482373c3378af894f715f41188a731b4a3a047418033122e183438788a110d21ecc1044a73846229ec394823114e629ee77c8dcd28ce00cc404891694e708c45378dcf14e3519c13f8fe294df08c40f74a19943229964ba81f511f323e46c44a19943208c401981f51c02383470787130c1a024252cc7290e3a3be250cc1f51b11284e676824119f127c608d80ba91f338041208e0c88af33cc6768cfb19f2184ca3842199f661f6c3d98e8484133a047418e850cde1f6c34d41e599f207943ed8cfc83df386444c88c1021e) (q (ReplayFast.packedGroup 6 0x1f643858603129e3f7471182311eba2564431864f0c920fec31790ef1c0239ec0f4840519251a6e40687910fb245ac57d8a7920761ba434d4c55a9f6324a623cb7f108a2dea621cced1c025424434c05729d11a863908e7e8d371c2c740916b1b4a47b4990860d046239ec0e088a110d224d4350869b0892176473e87431cfe192c1fd840509e2302e0928c92956b253c08d95088427041c676401f84260cec00f47dda2d6220404d91770419007e00f808f1886302a00fc08f182a084c406878f00f61e24ae594370f22310c3b589a514ea007ca7e90f309b24ce43ee8881129e2866092820c8fbb29bc092811b019e23ac56092bc803f3054406878f0f12572c3b5801f0c7e18ec31e87dd22d623e40238ab5012e40bc46590970f6a553a3eec6e90c7e3054406878f0f12572c3c8876b0fba470462390e11431311eb1991ce8fbb13c42d788cd0fba2bea00fcc15101a1e3c3c495cb14f257e48b58047003d310eaed8212982b06cc0db916a97f72a8c5e2caa110862a9a53cc1b70d0a255a109c213011e29e46054ae9856e4e4253dc6f50dfa48b48b58be70136198411680b309dd29e65e28a7917f601ea53cc07b0c6e2ba4109808f0cd630543948a7b1886157caa384d71f1645ac0f58fcb02363b7c8ee88f914f1310e5528845154130561098aa295d3084c0478ae9181729bc5514ae995d201ec5e28bfb8cc62f9c100916a97cf1bf42fe81b7056e447a5e2c213011e2c8e5528b05954e20fc5514afba2d61a14b2a4ae984262b2e8328aa28427084c03d808f2a5a13b456586ef0d392b2e109952d09da01ec047869d14ea1b8455581e7129e046c47c4ac1880a2a62555d65502361b766929280803f02dc00f8ab4842701ec0478aab0dba1bbc34e937303fe011c05b809704251b76555807b0dba4dcc0f38a75156b011c4a780b7012e23e2557d1dd0f2d2aae333876b00f6023c8b58aab0dde0acc34e820d26e6139ca674aaba2d6026c03d86850cce1dacb2a91ed15564dcc2af84d5255a02dc5548709002a00f485f921f04192aae047869d29a63482554c5ed0c7652f254acf690e0a560c264897918152a3e71d82731c112a0e508883f141d2a0630394e894f71ca43998ee894df1ca43978ef0943315840ff945494271dfc1e589b292ab3b74679922b1c0d25467d385ff0f7a1404a5d49158b8224524a7c25323d9065684b8194922f529450748f991f233a41398ce291f309dcae248eb98c609dc64248e599b633c418e8cd4915329ec654810d18c522766c48cdb1b9657846e848818d0a18fcaa9481b880a206a03dd53700f63a040478e830e1e2a8a40dc1ff19251f7612995d880f701ec3b1808f14b22a8a3bfd32916dd1db65bf8b8110822dea03eca9b15322a7403e8a9e8a0f384470385071a4d1b7651589e503522a8236dc82921cd1b566428237195901ee100807a8d3b2a845528841154d1a6629887bc8bbf3f0ca32421383ca2792104d26b163d079608791b2837b32146568a2718c50516aee827904ee33ea067ce3d19563bc49088cf6813f0904778407b811e01ec0678e811d06324c387809f046205140de87671cfa129410941bd846234348b54145807a3f4c8b5409f819e3a040478e830e1e3694306866f00f6324c4ba85df09221d9c73e8145088e02cc34e89591f62070480e8e7b006e11742368d3f042600f4740870f1832306c8b5809b036e016c0f2809f1cf2163c40d8829159105167408e830e1e19bc6d2921d19da43e4700814503ee39fa0a2ce811d061c3c306862d028a39ec104894d037a2acc74283fb28a508267408e830e1e183444c8945203a082401b8fdb1a7d177e047807b019e324c01e8e811d061c3c3378da522d6026c09280b70c1a111c232869d2a1e39ea252c231230d10e608a8ee883cb0d740f2421980060342067c08f14b2033c3b38aa2828b0ffc54a40cf811e296403d80cf088e11940a28ef91b9e2aac6578ee10382297c44b88a107f63f544349227043233eca1981f31c1d0866092911c828b01ec8b58145046208646868c74843308c48b582411a1a32b20f7c61300760f349e4924e828b023c067846708b211942238a5900f645ac04d8975016605145f58be91b9a31d46e3866f0c161a744aa88691faa231c4728dc506ba079466d92511b1207dc3b18aa283cb0ad410c933a828b033c0478465088e296403d916b028a10e425281f303ca33e40f78e0c894b07cc0f28e0d1dbe09fc0e08a8111320ad446088e51da907960f2895512b23f547d881c1203a381c000845784fe492a21cc44708ca05141058762828b32b4653950f03c9033e03d916b0136033c657803d024a02da096c8991182042416d40cf811e296403d80cf0202046c0928c6318ea32b414282410cde18347d490890fb600ec01b8cb1194e3f6c63540cf811e296403d916b013610e411880b70062011401e804918ea32b46358ca7122e183444e88a1113222044348935118207944728ca5019e31fc2ee8ca1063a04b40a283cb156607d4655443992ea4c3c01e8c75048232b21e8c62d0c62382a1e0c94f05b107be76f81aba4a220240e040cf84fe0b6203dc08f00f6033c3b381ab1cfa3a047418711078207ba109c21319d90f060478d4f0b8a2b020f7c4471b4a3a047418e7d0e2219bc1d5823103de0f0487f8c2b0092) (ReplayFast.packedGroup 6 0x6864ba82e31c7a19cc58e828b1de6081465583ab19ca111c0908ee681ab07bc103829119f238fc778862f1f36229447980d503f6097465680bb088e506476f94f117ce3ba40838a0c81ab38fc778862f1f3622b449a88ab10fa0a2402b8aad09c22f9c1c38e3f012613dc23a81a101a9138634d8b1c852307e40f782070522015427087210c5e180c34d82f7163a08c440d8a7a90d30fec27c469b84e253a2270c94f1c7a33dc70c8dca85230a443178205152a3214a4d8c628523081465541ef85e225d4175870b040e02ec22384e1252e503416e809b1f1a23343b08fb5009200f423384cb185626940f78869195907be55f869b15d20a440f78cf685230a4414a8ed7189a0d72434cfd11956318c14a886889c30bc44ba870b040e13844d3804712b9138617882eb040e138471f8cf900ae0a244fc889f0e963ba40838a81840a32b244fcef10e161d84a788a811dbd13861038fef0e9607e4178897505d61c2c43f84e1040a2a2444f810713f13fbe175862b19e333c453a48698c0621a241cc83917393e2e31b848b1f152196432957a9fcb111c27b8fe387f6297a70cc411112e38627efcce51fb333d41448e3a9fa32a5416e8cae9f7b049c156848b185529c63898a709f6709f47f183e49f5f50fc77248f991f25422537d16b15f600f404d87cd24b11a8653786a11d013ea67408e01192639fc2dcc0550b713e767408c931cfe39ec3018405006a460a7b4cfe303593d1e00081d694b329647a38e809ebb08c405a4f5b901a4f8a7a3c70f1d053d060d289b69df715eca904e418b8a04545054e118f3a439c15588349b4f06349404cfda1262902590cb2110862c6a67dc11128dd33c658d81a713f133962e28b949817302c4e54cd5876a3482658d0e9055640fa465c8cb119a50e24efc9b70346245a4d3c0bb088e461c87f8a950092277a3e8c79d134d0a5e70787d11c0a0a5c6714c7998f23bc43878ef299030154a744c798e2a1c8477c4c35ac0e3b6a609ce091c760a2c7754c0b938a21144e74ba389822e8a5f3cbe71dd21c847734be78e4e1cb477840f980ca03e24d2c9a504112ba65fe8be9186a30f40f7c40503dd0a4e6428293195d2ad62e08d2093bf253c4ac8ab5155a18bc20289de9593373c11d8e40957f3b84703829519e52ae647b8cda95132a2463a4ab589e63b7a558cab11dba101c6534ab187fe10046554aad8c0618246e6494f929e3bc254bc5c51635227e4ac889f1f4a29ec1448609190a041c20395e6952b31d46568a898476321253dcd911b120a2466d4a7989c23ba2534ce371b8a08ec76a49ef8c5a206a3e8cc790fa1269e418941f2859269629195fc92b301ec706494f9b9608ec71e489f99f221fe66d823b19d1206e30492a129e50a4e1458c7e851b13f47f2428785260a3470782871c810a4e71b8ed705163812146c293051a37f23f5c4992ac613c237dc3f509e11a6e6e7829519b519867048c7f020e338a315c62b1c1e37f41478ce28c5718ac609828b19f518ae720829519d113ce6e3823b1c71138671d823b1b910e8e775829519e901ee6c4823b1bf9007e34d862b1a9e023c00f8e8100f63054279869b0b5220443159061113e39fc39084e10f8e2a549618c191836162440683a30c4a42f437d8ab91ed22ab44f784a91cfa119440d8e7a874713cc34d85a910221f34270808f00f6007c7408c150c56418444f8e7f0e422a5c3e38ac9152a4b0c8b5809b05720adc33083a31cf118ae047807b003e1a6c27984e10b5220443e487c7101a3a0460a894f0c4a1fac73f8721156218aca128aad1f9639ec2248405181639f2315c01f00f613cc34d85a9102220344a78625011e30542708e810f8e1f243f58e7f0e42269c82f863f1c0218ac34b47eb8fd600a443f494f811e01ec00f869b09e613842d488110f8e1f349618e81182a45ac57d809b05720adc73c887f113e39fc3908ac9152e19841d1c3a3032a29a244fc7c9226e1faa43fc01d258e02da34bc04723f602ec05b8e230462025c3398f9f19d913ce270801f1d02023c2798e7f0e422a8a279c2010d364b24047916b013601ec270869b003e3a042798e7f0e42198405b8697083e2864a55469789ae25e44a74661802a00f42c8820c89e7256403d916b0d0a138434d863709e62ba438144f389e62ef434d44f380f618dc4ac84e1003e3a0434b82311b4a18348b5809b0d0a02dc00a8019007a01246498e7b2466227c43f94731cfa269427987030cc22f9a4d2c01f0f3a1a6c2af8c19183601ec37e848715f6151ca63815c92b3023c2708b228fbb294c41f8a5489c31a6c00f807b12b239fc3b584ed09c21f744d286e70dde45ac04d80b7002a00f451ac1e304191f7600f869b12b21dac270807b09da13543ee8e7f134b011c8fd80b7012e3a04301870b03ce310a4acc69b2a1601ea4a7c94f157d1a6e047801f1d02256473f87210d362a8a4acc07b134a1a6c00f8e81011e256455187271cfa1bf433584f7040229ea4acc20100f625644d2c69b17f6023a4a7ca89146a052c0a08d3e8d37023c60a807b0d361bac37886ef0dca17f44ab869c8d37269400f869b00f629d4333876b250220a4acd81e71832306c023894f2a122ad404b81892c5602da4d2c69b00f62566b138afa8d37023c03d801f134a1a7434d8e810cce39fc40687910f1e))) (q (ReplayFast.packedGroup 6 0x18ac14984e1041223e4333876913c20832315c293058e025c00f86670ed20834234917685270a4c17a82e9012a046431542938db60a4a465c89f0ec10a4e14988a8907350fc77346998d32191205fd2f7107215dc2c480be915355ec4ed93ff1086069c553489f8f123f8241cc6c50cfa4bda3b0d1e31eaa02ea149d5f7003e1d5c17582f10ec2304c1028cfb052520de32283568ec356dc104474388d23e621cfcc1309ea0e7c27c46e197fa09fc62546dd97d230641198012862711a418946d591f20b1c04a46a19c02388c1458e8289c3007c35a86b701750e8e35c921c82430d5c57e4095963a4f348748b2081232114507407b80ae24ba00fc07b03ce007c6e981210daa01ec04d80910c7e0acc3838095037e171c36e40959dfa3a1c120860d0e16171c67f8095056618fca2540918242007c0478dd31dfa3a1c12089750c1a1b5403d8eff0e2602445ca839b163a0a1467f81a721122834019811719650e6e15882af043a2d4476c8b6107360e7441c8ae28123007c77e81211d0e3bfc3898dd30482183403d876303ee02446594095996600cc04a41af84f20b6446188bf1f623f0c0d7421391863ec491a401f80f6048400f81f50d41007e00f81210745067631f82b3037d05160a28f44803f0484270876b003e139436a91fb033a084c377812109c21dac00f86e115551a6e6d28c931cf61a5c9474213824213843b5807b033a007c26c88810d35007e090819d003e01ec2e381f304251b5603d81210d37079c8b546979cf6101473f464b91d6324a270c1f500f5068645481a11925067603d812103ea1d8a090c1ed00f503de3da880c8173005494d407b81ee07fc07b807b09c23bdc77e80b91d0e1c947098dd3048225d41378fb319fe045c4ed876b290e1d8a07bc07b09c23bdc77e80b91d0e1c943018e131966083402a80f704a60eac08095eb19fe300c77f827f29d103de77e8e870e4a390caac82731ed102e603d84e11dee3bf405c812303f600f47c68dd31c8608ec4ba82f105c629fc4f38eff29521c3458e40b99dee180c70980b904ba011c4ae8cff01ee048438687231dfe3bbc4f38dc0824318bca75864b1c86252c16e8fd524a23bfa07bccb328ae101ca788eee817332cc77b8e131ba603dc38687231dfe3bbc16e89e70242390c05c8cfe81ef03dc0ce8e4305ba093477f866f0d2e33fc08c95428d2f0a5487c958924822c74777847507f60ba427b419d996608ec33980b912ea067447a8cff05de474ca2b40f78c060bd417880bb088e279c77f866f01ed138603d82071d0e3bf4270870b0e261cac77f8eef040201ec2be8ee50c6e3a1c7098efd1ba6090401d897504de20dcab58cfe89c3080477e8e131d0e138467f8dd3048225d41378697041632ca34bc60d048200cc53890891dfe044c15c8eef0e863e2a270c4e10402374a270c27d0482183416c88c311823ec4433894524660704a198cb31dca489c22391fe83cb12f450540b98476386203dc0b91c1a01ec7008729003e0e1c270869700f60792270c0b91c1a01ec7008729003e0e1c34b807b041a02e463f8e0d1c021ca400f876b09c2046c08781ac89c3084c27084e523f51a5e05c807b003e199c7068e010e520e1a270ce011bfa08dc67188f92282289a0f2c76b024a07fc0f244cb84fe0ff2208c603288219cc85743ab8136094c7da42918b1e0d740528706817302e403d83ab0d42080403d86a10522198c52c8637182a45ac04d86850f664adc40685f927c620a49538834875702e403d83a3803e0e1e5ca8297834a294a148c7a50f3a3d6a109c1ad01ab035499f41bd91f22c720d6ca0b019f06944ec40b98e1601ec05c810129fa084c11880b3035a094c7e581bd0ed62e9c09288f91f3a033c1c3922b18c5084e05c807b035a011c0de876b024a139408d91fb042506f610081ad817201ec3338a190ed502e603d866703ca0a44118825303fe011c3b5870b037a0a5c04b93b1016e111c26e80b9035a09cc71e8e39021e0bf62028a02835b015416c88c31182219c4a281ad03ae489c77840b99d02388c73f8e7b0c0619cc05c4297808e06f447c83871d0233b47118e7f052e180c208867305f90e1e7b480ce852f3a0434b862f1cfd0a4633381e5008e02d487f809b03fe084e03d88f912ea1c2c10980551f524004067860129d1084e36a8c9283cb01ec3b1876b003e45ac106809b007a45dca4384cb0bfa07944ef86ef15f6349469041e5a2d630549618a6f056e065469041bd992632b4642827305b2230c45f88c110ce3f0c4a281bd24ee025c00480b703ae111c91341a1842639f206ac1e5020633b203dc20701aa588403d8b950342049c2e28e088343035403d82072c42276a03dc2f105d60bd410380d51c162ffc5fe80bb00f6503416e809b1f1a4a5c3b088cb009200f426e8467134a381c63f835d080a0a5c3bf407b85e225d406a8e0d03f201ea06ac20701aa0a440d080d505ea0ba458e8b950232049c16e85c50745068606a820703420a460938be68343035417a82e9163a04640938fde81ab035410381a105ba31e20f7c7c7230906860f789da81ab035404b8fb703de081c0d08dcd13b62f9c63c93b109160484a8f8edf09ee111c1188fe28343081c0f780d503421c844ed41a1812e3edc778894f1b9606845f38c79276204842458fe51db9) (q (ReplayFast.packedGroup 6 0x46c092820d03b6096c47c86fb24da2c6a37dc01f08d200a46278125041a01ec37e866b09dd1b765d48bab176212745dc46b1951e39f2350c193250119867ec8e0889c347a4243c5310a82483a1d1c79d2c3901ee03d83a3090e13842b2862a89c31384092801f090e0e8c2fccc4f041904d609a830c890f01ec9f1801f0052138433c86370dfe18541d187bb0f661eb433084690afa121c4fb9217015e02a40a592810bf24b544d845f98c6e185433c8fd7256e17e448a46618416007c40a86790c6e454c37f462b972a0a5c5fd4601841a44c40d043a387460464270c07b11510f1e44d8864874700a403d801f0cf20e8c380863d0e0a09941e382f6874701ec9f182e305d210dc0148271003e180410284e10c5611bc1d18af3282518ae33c94f5251a187437f95ff29ca124a300c89f003e18dc0ed8469023e1d822d8cee71952101476d45658aca1ccc3968e7e8adb417c3bd8f528acb39f43978ee68a0f2e8455d44e188d2437430f89f6878f4e1c94643a3888e11bc2348edb195220e433042938c122752127c01f0113313c044407b80f60a4c00f83a3049d0a4e00f824f00521ce439f826b0419093e03d9187003e313c00f802901131cfc39c820c80f701ec627801e80f7007c014873d023e1cfc044807b041203b68a488f880f7007c127825b00f502d67ac928080f700a412781b70e16007c39f87390e7a047c138807b0dd6083433c82930d6251f428081b71f2e026c01e845f08e23e0c076807f01690a4e00f80290e721cfcae3820c849f00a400f873d023e022412789d3138a21044e7424f803e00a439e811f0112093c35c876d0d6608c439f870b0e7209c403d86eb041a590497f839f038a0a4c080808b1426255473d42938b620a4a1cfc55b0f161ef2149c231007a527c05b809d052501ee5ff8beb188201ec5e342938a02163c3b6801f005219e42c687790ee625442b0855b29ce42a44d98a131a26141c71c8dc711ce33ca127c01f00521cfc39e8975228e138400f80290e7e19e439e811f011225d412786c90dba2f7c8a3873923de1bac10695cb052601fc82982a9a65a4a02149c01f005219e439e811f01121b24238845f08de1ce439f820d007a0aa400f80290e7e1ce439e811f0112083438586790b1a1dcc4a8958d0ac226cc3bf90a907fe141c9728cf32bc23b8a127c01f00521cf439f91470e7247bc08f80890e16180430f861d12f6310c3bf889d07fe06ae1198e38823f0f141e396528113007c014873f0e7a02248a486b712ea451c47c8a9681db06dca5081b11fe90226014801f0d6e1ad439c873f041a4a74375801f0d6e1ad435786791f4e572c1ab905f28b641d485295c926ea0c32014c6db0526093c1438029003e03b433f81b727c62734044811f0c42095480080170ad9047e1cf8029003e0a4c127828727c6083404580850aca1af435f83e3242e06ac08f8b950b8a30d4a0541aba7c6485c1438b7d046204040d589551776581ca05456581da007c1cf8565005203b4149824f050e27341cf820d010a01fc9f181b7003e3e5c8a4809b024a1f340d8919f0a06571c9ea899d07110e7e0148293049e0a1c4ed424f80524f8c1cf80ed003e0d6c812824f00520a4c33f81b7113e0ba44a49315004a02943e6831106d224cc044c545011110de9ff8a0a873f00a400f80ed049e0a4c9f182f7053a0d6c812867f036e3e5c05d86bb1f4e02248558d2080530a4c00f80ed0cfe06dc014862104aa0e7c3b484372cb2139436486a11f4e005c044856d9292115496e9280886f0a4c1cf876901da007c01482550c4219fc21b84690d9110de076801f0052095431082930cfe06dc3508017003a252422a8fa701124b74690439f83f200a6149801f005210dc2348768805303b400f825b005106ae7008da51d0633b40d58e7a805310dc014801f01da19fc364862b01da10dc1498945041900a6149801f01da19fc0db86af0d6e10dc3b4820d0052596408f8fa701120e7c9669280873f4c0c11689610775022629a8543106e1ef2014c01f0d6e08343b486af0cfe06dc01487cd073e02844a482b51a4215b48c580e901e60224278439fa04a3e9c1cf83570f7a41d44078531271a13c21cfc645082e1bea014c1b7260608b47d68c01002e00a41cf8fa7082e20dc83a4437803e03b433f82eb086d0b2e1ae82ca933b313461c8ebd178d159694080a10ac9257635a86b71fa5251604d9026925f16bc5df48f58bf24ada149c0ed003e1854333865b04b64f8c33f81b7113e4ada143c2870525226e0d4957a8e2b09ac04b90ba8dc31b6c9f146d593be1a72350c6b72bd903b600f8c4f01d90a4e74187151cfd0a1e38e872f1de503b614980ed11361b5408b820d0f7619ac32d87ad25021b542e080e301ca037404a83f9050e1a840c586e10a8d226e3338a190ed118ae6088615024a1da2270c5c513891246071928081db1b6c076439f811a13c4030849881db1384149801f0daa4f8c04b8491017603b435586bd012a0a1c35080630dc226741de83b903121f349548fa71c820e7a248c4e127c60a4c36a801f0d7e11a435486bb12ea227c24891470c56272c7d385ff21c6191410683f100ce226a315c71b0e663a0a076c293058a138436a809722ee08343dd866b0cb61eb427c8d210b8203cc076818b142a0fe461b854689c3) (ReplayFast.packedGroup 6 0x2fe333870b09c2051405f8523035606bc5b98b4716da2d5c5998895149106be0878696835732ac63a8c93190a32bc30381ae828b280c50483cb140902fe509876c817700a400a80630cce171c08d876881231ad435b89f081132ac42d8407b84aa5532031c029002a171c3708029002a171c8748088803b01ec01481df002a0aec15f82b1036a007c04b8091003a51e436a401da2961abc3518019003a018c2ff4091802a00a415f81f5050e0aeca3c862a80f700a400a82bb057e51e40fa828702361da43154015805207cc00a40238bc201ea00ac02903da02fc00f91490046051400a80d513f1008e014863f003e02fc8a480bb002a024439c873d034227e4011864b03c601aca658a4305fa4af2011c0231cfd02ee00f81ab0d6e1ad400a80ba835702fc00a801f0356099417b41ab857a06ac00a81a105850af60d58015005206d400f846921ba13d41e1861f1ff2573c0f69579079d02fe05f82eb003e02fc1328029054e4094151801528f24f8c0ef88ca817f00a40f980be82433d4c3b040bf8052077c0d58015036a007c05f82bd0ed211a42b280d5003e00a40da8015024210da2b2d02527ea58942c4861f090e1faa21bc015122d04863b490250d5e1ad4351965d02424164298856126be1faa15ec0bf0052077c00a81b5003e1cf437782b3057a047c0d089170cf21abc35b90572b66018a05fc02903be00540da801f012215948748437017e0682048c015003e4f8c04887430341159601482bd002a40fc1e7c0d5086d098e50f8a24817f409423480bf25ee1aac09041ab83ea00a2090c3572bfd01ee2f586c8802b00a40f6801f002a45249ba8f96802b007c014801500f607d43b484eb09ca172c090897503e6079c3858101028a47bc0d583cf126a231c16f8c5519d9048600a807b005207d43b484eb09ca07cc0f3870b0202007c118825b0b960514131812089c33b846e38edd13de329a0d5cdc7035639ea1e7c6070c9e1924202862d195d098e46188bf1f623f0c13181c11dc233cc47b8e3884c7373c55c8d9080f70054014801f0e7a01ea127cc7518d60c74650412185b633b464980530d35025601a83ce80c7417c090945b23720c32011ccf704ee38f200ac0630db6018c014801f049e4524014801f00c602540f381f5020218fc12781e3002a19e43818aff004607cc0da80212ce6443402886c704621a6c360861d26360c4403485bf0f3a01ac14690771a264f34aef92bd11d606f49478c4707962ce2127c2bd2b3502d631f81b50dfa098a04ac02900c61f1c910863f003e19e40da903f243e008c1ab84e1101d018e00f802900c64b1405a9149028a025205ac1b50cf218fcac18b0d0bfd018e0148063011307d4143862a80f707cc094406380c600a40ef81b5003e19e49f1889f137e00a40ef801f0cf206d415e93e306ae57bc35040638052077c0ee81b5003e096c031902505924bac9f186ab0d7a417c7a983570242516caf7857b06163562031c02903be06d400f8679057a4f8c35e88f5005207740da80b525d500a603d802900c61bb4377808901da093a044c029003e018c39f807b0dde452447c8cf100f600a403186ef003e1cf439c873f2292022408b808b11f218042b28975152e451a2b2d14911f2040438582310d7217e42b24601803e00a403181ff011117e658a93a31635159673e8cf51dce48ac70444e18af6369a161c5651419018e03d801f0052018c3ce85f904ca0b0c27082f710523842270c11909c117e600f807b00c617e43a18661003e01ec03185f90e86024460580290cf2185431b94170cd6096c30086fb279a504c35846fb8dfa0b048cd4601803e1854605807b023e23e488f8cd5279917e6031801f005219e42fc86010cc315940de46018cf252b405994168bf311a409294ad264a0832270c67905d20bbc36386c30bc2483cacb8531166102465068091141506f65ca82971545018e014801f00c609940de81192a3d06f600f802900f6018c16182650f8e047c0de812309c106f600f802900f6018c161811f04ca1f1c0de84e185ee1be415588350f421d820dec01f005201ec03182c305ba0ba4270844708de06f42fc8e091dce1984654943f1db517e62e28b950e5a3e9458d44e1803e00a413294f526aa1874aff84e085870994093846909ea1bf417b41bd840e018e03d801f00521bec03186370dee1be42b29149163a23e42fc80ed822e517a031c6fb003e313c03186bf0ef245240768565041a461c0de40ed80c601ec3e3892e80c7007c62786fb058645240318565041a48740de4063803e00a433c82c30e0603b4300848f012e01ec3e385bf0f3a40fc03187b30f76530c4074601803e0b0c0768c4f0416007c8a488f90c0227e2161c0ed003e313c3bd820d243a007c106881500f63354161481584b625123bdc02900f61bf4076801f189e1bec0ed823104b61dec160903e8ef719aca778a151c123b6c6e48cf5145a38ea076c01f189e1bec3bc877b0aca083408b80ed16391dee00f80290cf21de438191490df6076c057877b290a23e23bdcb1d15fe431c90b8b1b162a2c4c58c93a722411de603d906b25011bee03d801f005211a462786fb0c6e1bdc92d820c8df7007c234807b005219e437d84f522f213e437e914911f226bc3ce94510cd6483c4d690588df7007c0148469189e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30b21adca0903322b7a15fcb91107e2e3a0c5c33b154e0afc13d837115362a94a088aa3160a062c066897d11fa40a45454341886a0fac24e89251202112a15fc33b057d02ee2a680ba85fb04ec28c9092857f0afc51542c39506283215fc2c313ca2c8c05f82bf150a2a9405f90c9124621b48b48a8b153201cc4af42c3954e02fc1b88aa5150a596c15fd1dd153d09660ba855f04f602fc89d901509ce19942bc85a505e242e43b5876926a609643538aa90e120ebca4c836f2c8204ac3de42bd8a0a04fc67e4295a1ea281a149c3eb12cd086610c8b9a851347745c9428796ea20fc5b9416f82de2a4213dc5a7017e4202132c7dd14ad023641f8aa680c3207c551405d8aae2634046805d00c23e4a0c5d07b0315097e0cc8ada84af167c6199139110a15ac4c187e884332e7c5c88b731712590c5bf421382ce2b5a0edcb3f173e076c52a4209828236020f5d34f0dbd079609382f683b72d8c8a18b52835706ac93e8b54835749ec0d540bf90a6076c5538a2b150a2174551883d06e221642af8aa50f82166c54f830f017e3eec26b8a9b25a22a7205fc83d14562a1442c8aa50f82166c54f85a50abe2a8c4f28a8b02aa079454e936d25b62a6c54c80cd0aaa01cc4c387b104ae02fa0f2c30f09361f049688567181e2a6a0edc83d0b860dc442980a6839b44bc52a41af910e295a05ac0b5142106b660191908357499456a418b94c62a6c55392d70d222f5c3e08a9d103e0d044be40d1876a038cb2580af1efd00460068c6d063a0042066c69117ad02fe9cf838a81771664451408f811e283a05ac1a314ad023e52a81a3154901ee24b84950a6215dc2e6406395ba2b9c36b8ad0805300cc203929129e5007e25b8a048013002400a8cb3003e01ec080808f19fe00a40318eef282610ac23791d2811f005415f801e80f700240f6807b001200540318eef011e3bfc05a8dd303fa3bdc38b8119141902d600a8cb30012007c03d835b1c26023ca548eff24c622ac43a80631dde0154019811900ee0794506408f80f6002400f811904ca547a03dc015001201ec0f68e1280f700546598cff00a600240148ef700f63bfc92881cd052a22ac777887510fa101c23c821900ed01ee00a8cff001232cc0318eef00f60b74721407b880e18bc0298015003e0a247cd81ab1156097c43a8dd3006601da031c1cd001100a61038009802a3a1c659810f005200547438cb3003e0024777808f1dee1cc4031807b00c600540048eef1d0e023c77b87311966079c6e98d9b0525018e00f808f001200547778e871dee1cc4659840716e210ac30f80291c2608340c58eff017e25d403182551c85023e0fa801f0c2a00540048eef00523a1c6598e1303163bfc05f897500c6096c721406380aa005400f827305ae06bc46185d51f6248d41358dd2801300a400a8e87011e007c03191191dfe002477b8719070d002601480630012024615889708013018c0f580150052007c88c8eff1d0e32cc7218d9b04f21dbc16b811b08d2002446188730175018e01480151d0e32cc00f8e1300aa018c77b820d0c5e024405091fd04aa2524223846304e23eba048ce4304e606bc118809702363ed2031c0151966384c02a801f182200a474380631dfe18c413f81af0462084c1008d9a80c719e431b848b0e061bfc37d811b133500a600a8e871966007c0148ef700c63bbc3988407172a2dc4215846f14862df41f792fa80c700540148ef71d0e32cc67f810500a6023c00f80631dfe1c641428c27172a0b7c30f8463118622fc7d88879057a390c049819b0199018e0318015196633fc00f809105664522048c63f003e19e400a8e87020a014c72181db04ee188406884750dfe02d43814063802a00a477b8e87196633fc0828053003e384c608827d2bd619dc31787191dde06bc77f8231012227da014c01519fe3a1c659801f0c2a06b477f8285005207ac0ed867f00c63bbc38f8479163a2e1c1cd93d10d89018e00f801503b619fc30a846904b61b12014c0151d0e33fc77f8285003e1854659810500a6384c92880630c6222ac77781af10ea21f411880290412084e33f84690d89082600a801f1c86024c234827a835b00540d689dc83b7374c74381051c86366c13b923905ae175c10941ad8c6e007c33c8615002a3a1c6598cff020a014c0d6811f03b606dc16185ff113e505a0edc01f002a3a1c721828704fa06bc2ec9238835b0054743801f1966041402981ad04120b0c23481da8587096c00f4209802a3a1c13e801f01a211a410442bf820e0c4c77742bd803e19fc00a82bc80f7553403d82310526374a15ed1fd0d8a20bc6e940d1802a3a1c00f8e430126034443c88bf05ae0a1e6278d9a84f70344104c47509dd0736189801e835f07340eb41ad87f609f40828015003e106c0148ee510de21c443a80351faa23cc462943305ae175411883cd088e076a0d5c447002a007ca1f84fe8317044c13f8062817f0054743801f0462300c4fb827b1b3502ee00a84f907f6106c77280352b39024622384631f5d018e38f83fc80530fec20d9591006a3b9200ac01503da00a200ec019008a4de200ac02903e6018c333801d00520054032801f03ce171c0f187690bc217ac3218641012202ec8a4933708d246742e086c909a208c42e580bf051a062ca3c82090efe1a7464881af0359) (ReplayFast.packedGroup 6 0x292448589371ff508962ad950083b705440d3965f14aa291c34d8a4505f605b41c983830ab629343ce859703b6292c2d5822504b20bec1cb882b1312483475f4259acbe0e4c523855b148a26844cf918b061a46ec75994c1108d089617d816d070620a441d8397076a262451f877d0da646f475d41a78d3605442cb9093149e152c11290412abe29545298781206a069a112c14b149e424c5228829148e0dd417d87e714aa212c83590e91ad6356c51f838f0d1e0c34a0a94430bca17b42f98025003234c4b0c822f0e063fcc69d82f304e644420edc2590a3e26620a8c1a5084626844cf81db044a05447e68a4f0a96290417e8a57107a165c2e28643081628fc52686d7091a292c21a90b1149213ac33293890ac21df43c7850d1232242c23d83e92251123627286b52a5905460ed8a41044a0bf45228a57133e20f421185c3148e19840a890550d960bcc35b80b30a661e7c3cd88df0d9a4d8c3b18a4b110a254c52487a52a9630cc5274225834a108c20581db14ae2904522917d148e108c52686c522fa291c3cc86d7074e4c644118a4b131e194435a87cd1342267c42b8fcd05fa410c9ed8a4e83b7170c7a081a50846076c2058a4c83b71a6c52a8a570f8255a45278a451342267c0ed8337084617042ad848d149213ac33286d514964c642908a3f1ec61b3407182ed25ba0b243b28543043a08949a886c88dab4dbc65f83d30102021c3c585cb2cc5123652b8a450f32165c24686c58c8628fa0edc1db0d36069452b8a452aa2291a34dc1a5148119864ba838f0cbb0dfc2684549872613445d983830a2f0dd45b141518b8626dc52082fd14ae267c41e84230b2e291c0b687c506ea13441c782f30d6e4d8c5248151149e13ec0598a4b18662464205967882a30bcc35b93630f22146490b81510cba3d3a205c4d90a2e150c0ac840a884706945208a570cc2108c522917d0c86291a211ca530cc2295c5208597147e1b442118a4522fa2c2c523898f132626540ba88a7122224fc0d38ffb0a9229243628a550b5a500c3c88a4b23761a6c96946c587060ce4066877d240d1ac63cc83a729911a864218b808d37030407291751499069e7fd81a68d2f15ec7df41ad876606b2330ca531086295a211c59714a628fc5228a57149e57cc3cc86d1074e152c211464b90862d92320c3850c81190e2e19071019d108e4ca8423127e12f40d3464186f22d8a0d6d567035a52c2064c2d3019108662d182188c571284a9741eb8e1607aa308c7170c2118062a6904e823f047c8d645f9823e46ba14ac2f30529095e24e82568a0f141c36e45f582022e8a1e3c101078d179e08d87148baf180c55945d5907e59c22e5c56127f9149e29380b881f30ac407c439f8f360e7a2d8c02710b5166e23785ca8b331f24a2d456b804e50c22b4c8572855159e34292a682a305442f343bf804a1e1a061c3bf018515963eb8f5e8a47449ca7040f3907e4b42074c0f30bfa03a227fc7d7222913864228736802b005474344d1907a005214cc84d100a1abc35193ba8193032414c444b90862b9a21bc2e92345069e8eb81a687fb18fc3b443cf89ca1d9c3b4865328f9069e52581a714910f369e089a88787066c56b439b908a4ac48fb8c08872b039454e41a7834e16cc4ec84ab1fee29321c5c38b147628da1c5c1a514d50dbe0b687c30b4617d20b1c1631f5616ca067c3c7019e279214ac4e52a6909ee0cd8ae484bf009c94042598b3e23420d7ca3915c62b7c56e904515b1009e19d8026831727ec05fc1a31481009e12f818b004e09ec05f8393052a534c916959b072e157cb0191dd04b206bc0b3819714a6291451f8157112652ac1adc4d7149906be0a58a3915c62b4c56f813d176a360c8b794ab09ae06ba14ac18b04be0e4ca639246804f097c013829514720664ab04295a8224662013d38f12ea062c414827b017e531ca08802707250a4e65882f684bf0cec12f827b017e50445528a8515462a6c3488a2b23ba2a7c864891f22de241c2278a9885130fa48db425f8676097a013c5a90d6e202ca1b8027003602da12fc0bf03160e4ca698b7884af0f2c2cc829284331f0c0b6892c83170cec0c541af95c62b7448d8ad88317062c13d80bf04322e040d7828914ae02d496b916f28222e2c5ba90451739086613d818b0ad202fc2e18371014e086412b838b0fba097c8ee82be84bf0dbc3c081cc84af08640c5941104ad096656d81971495095e13d80bf04ae09648ee835a84b324742b484fb04b21f0412f89f513f6280c0b3814318662464abb829484bf55dc282825f0f020664a558add15b211ac24d910684bf06645694259a45e2b9210cc18b06e2170c053827b017e096412f92d722de52ac8ee849b04321f7212fc18b06e2170c053825904be0b0a1c5cb3f107e2cf212fc1a30fb90966a08818b072a0e4c13d80bf04b2097c1c591dd2a090e2e2db84fb057a55dc1c5854d079630cc48f8651120e0e6c4ec89ff140e1e640aa94da8737068c9ac8a4c8717280c0d18a4884bf28140d18a4a84af097c5024219871608645c18b6d172251745c74219871604fc10c87c1073620fc34880cd04ae25f45a3881d16d50e6e2a784fb0b6e2d44b038b71170e1e640aa91670a290e2e5be8b6916fe2ddc41f8b48819b20fc0664387a0de11421b7c54f032e04fc5728ae3107e)) (q (ReplayFast.packedGroup 6 0x32b40b08d6493d7586c44d49e789a2390a4f0c6bd0d35277ea47802e93bb004c4ee823504662fa24eecc1904722f824edce05194a3b4476980391da9275618c8da293a708f471249cf93a6273c74f49d3846a090c72f49cf847a38a24e6c0b112a9177e7ea85de9397134477e49c99dd237241208e7c8e2b4a440e143c5878a1c524e0c3c518091f5e1e287d68d370f1434d430b878a0c2a075c3c501d50fde1e283f68d8b0f14362447f878a11fa0bfc3c502fd0a661e28298879f0f141e740d1878a03422b6c3c50ad904861e28120937f0f1482c49b7878a476a4d9c3c5150d1f961e287e4922b0f1448a4195878a06524d8c3c52c4926be1e2909a93570f147e64963878a258a345c3c50d15269e1e29640934b0f145664957878a255a4d1c3c52b6126861e2947c8ad30f142b4499f878a3e9a4bfc3c512fd159e1e28566930b0f144c247cf878a1f3a4cec3c52af126361e292fe93170f1482b4989878a467a4c3c3c5223d260e1e2909692fb0f149b84977878a4f1a173c3c505cd25c61e28ff492cb0f14975495f878a438a0d8c3c5036125561e2906692a30f147bf492f878a28f2496c3c5221d24861e2905e92370f144b24357878a0d5a1b3c3c506cd245e1e2901a92270f147d04901878a3e0a419c3c5106523d61e28f8491d70f147aa48e7878a3d4a2ffc3c50bfd00be1e2802e91c317a49bf48df91be37b411c8e5e91bf091411e8d98813f237c6e5809f1cfd237e46f823f048a3a7a46fcded048636b2468c23518e1232e1e29052918f37446fa82431b652316a408da49157051c0a5804d2a910e061c08aa491534e945b78b85094e2e52067c0cf2af5228e30e9400913b4f64a098a0a9137462c188955a912b308c1198bf6830f4644ab881871ea1224e8c58347027122361e293830d8617dc33c9624895b156c4bb4263911a224c13184a3095a2ec2131c263111b223444a84ab095e287244ac88d1436130c5d648939772287c25c8bae8d6f009c57640e9827203a22fdc3c5003653521e6c79d077100ae35b89748037006c01581b982a2268a015c3cd003727140158853003500ae4d889c5004e06dc0dc89a3005626a400d883d0ec20e0c1ba89cf136a05d4ae6401b9362477400d402b9346065c4cf401b804e06cc015801b0372053c2fd8d12910f55d473a8d22910b51643d88d1284df09bc67589748bf717ec2f4833b0f2d1dc6ad189748c770f1433c863b20be17fc3b8880e8dbb1e6436e48758bc24712438c5792325216e42d8b3a90cb170ca0e485b82a25072423c7cd28591bf61bf800e89c335a427045fd8dfa3e022f7c50b1b1e0c846cf42ef85de25d21e2c5ef078a27042fe84d7258e20e642994aa878b17f4abb83c50bfa27049c99123269626aa41bc55123a920d61ff8cb8905f09146da481f905258023f4c7e92ab238c411e8eaa903b096c7e9481596ba2d5c1e58b58887b10f47f384728feb1f1c42595268fd716544c5477b859a1dec3bf47e9aab208d41218e648fcf520c3f38df7047a36823f3c239048a39923eec5ad26891f5e0db89208f4b2cec1ba8b5e86e70dfc1b98a908f4351147578f370e623cb23c3c2591d2a3a7c3888ea084b3096439187171d4d096612c8e968eff3c7c38f872b1e611dee38c87311e491de638e87291e611d860a8800e8e8708f466c473f81b20b22290c7c10a411cde272876b0cbe3f7238ac4fd0b5602c49b441d583aa33aa37dc7e11e391bbe7e791c68ddb29845614529893a427436b852922591ba62a992088dc70f4c26f96608b970f4c2e540d981ce03620c2c16703091b860658d068beb17d43fa8a1714ce289236fd4431fda1a3a0aecb2723e205722facba50bea2eac25a8bb08dbb0e9c84a46db939208ba36ac7231cfd020e041931686173e0c0d8802f06d20c2c7b743f78daa150c1fb88328dab244c24c858b032908962b08224814f0dc405346c58b0a417c31e89148d371aac7a98fa72809058e2ca855302c5190e2688ef6805b13f42ad85ad0f22485c28c95cf005a203c40691bb275a01347a9857f0d7e443409782248b2f15242a5c54b16ce0dd45a1454b87060df459741bf892612541fa81be8a93134400740f1870603c2299cb2514ed147e25584c313d514366e2831d1d6512368a4847288ff16bc9cd447ba1624abc4b74423866e0e3c9db84d0803f130c00f43dd895a2e1a1ecc0e52a550cb69588f79229d09663868e98844b1e7c83f41518b86054406741db85a24ba20d3c4fd274105fe37486e312ad05460d28151034e20f4a698151034e20f4522869b0b2e170c3308a4702da0dd417d82252126293c2a580b303b6292c5248c33124622440bf422582a2069c2e1965f0a91076e19685610f3a074633587bc834f06940a8879d0d36267c4d08a45034e0394a538a3f03a2597c1128a5514a6076c8188a4683b7165c3e18399201a238457f893f27e107460a8879d034e529c072869b020206048498a4f0296152c8188a3f148a26843ce8829148e0bec3f38a55109640fc8748cd71ab61bdc347830d282a510c2f280251a62159c0e894a31a75069e0a8879d133e26840d3822514a6076c66486cd076605d452688290b82165c321900b2322419c0608259149653dc524808707b219ac8c742598d9a293452984ab09fa16ac1ee8f7b0b1e1c0c21985cb08fe) (q (ReplayFast.packedGroup 6 0x10ecb0b80e10a860fd402087010d02587c5d54041836646245af837d00123bbc02082030bf23bdc155873100290c2649f80610efe353c341815117322efc9f180a717d60a5c0d98b850e0a038c27f8b5f06fa0024020895114a2038c1be8cff18a205b46a783a10f8216dc2d18397056e20845a7898f169a0c244948b6f05f211dc26f833c89ff1a0c49f870501c601840a8877f1a9e2e145f58b990f822efc9f180a7052e06cc0ba83af015642ac27f819514a22d3c29a86ff009e01045a6863728aa2dba49fc77f1a9e1a0c14b806102a22e641d08bbf27c6029c5f58eff070a02ca1d0c6cd0d9e4f4c5c240618d060e8436693d300c10e8634182970efe353c1d08aa1127e12f42558a991f8a2a7249fcbeb0efe353c5508aa70d062efc9f18a8b0f3242dc4ca893f0dd228aa2d9c62103950e865538beb0d060a5c3bf8d4f177e4f8c5508a7517fa16cc3828a9d09560e84796855109be2a622d9cd4f15420a5c9f184cd01ca4f4421d81bf198e560c54c80b3097a59d40e592fc874316543e084ab0b6624dc47e8a6d104203041cb90ab07412ff62a1961714562a2c54e8553074e1e6425587ea97f743945454beb8efe353c5df8be797622a925ebc9472b992efe2d7877f0d0606cc0598aad015602c48018c4f13062cbc2f085e30c36417437f8bbe978f0e3c059477f808e1a0c3bf907b10bd1dfe3bf80b297771ec4409477f8d061dfc2d781b314d641742128a710bc2178c30d86ff01562eec4c18bbf852e0e3c0ba94910ef6046c0c64bbb8b5e204c82d8871023602ac5dcc98303191e1e54f815117191dfe55680b28ef71e1c3bd87250efd1e960a887a50a912ed64cf828c93772a2c5538a2b150a450c548468383661a0c27280ab13752ebe333876493774cb44dd4683975e11c434146458c8a17fa5d8c151172d2ebe05986830af6139480181190bc6186c3b282f501ca038c06e81b30e6e232c80181590bc2063c41587088d07313c17a80e501c61394333952d0eca214434187090bc2400c0594bad955a11ca341c0dd0d061a045d5437b95220dec5524bab8b8254540d988ca975313446294ba78c0e10148c1497583362a6a13dcb9702a209ea1e2d21309b210ec07092150b7a24041e2444d8f361e7c49088e710250a5e551829708990f5e42c83d68d371a6c4ba42318462575a423c231108d079611881e4835b08c40d641cb8462072a446c2311119238611888e0895b08c425647dd8fba25d23ebc7d712e91cde11887368ddf08c437741d584620752185c30b12e92e968b68974884708c42114ba3a99a25d2011c23100452e8611890d08cc308c4330416584620592149c23105250a5614a8974973b08c482640d181a225d22b6c56d12e92e0e11895c6817308c405c47d184621f4244fc231113d2516118894496db08c47de41ef83de25d207ac23101e92d9e118963c96af08c485949b3846226ca5aac23122b52d269cc8974934f269c4ba4b47846259225a1d14512e925261188948966742e44ba4b3184624eaa581c23116052cbe11895ec964b08c47be4b2384625722590c2312539149e1188526963308c4af24b058462576257ec23125192bee1189554860308c41804af1846256ba0bcc23102f12bb611895b2877f08c41df4173846205ca574c23129412b36118929688ab08c422a4abf846234324c6c98d12e923ee11888fa957708c4aa64ab984624d524fbc23113ed2ace118941692e708c44b94ab1846253c23c2c2310f092ab61188fce955708c4a8f4a97a9c625d2547c23129292a267b88974950f08c49024a83846250e253fc23128590b9e173897494f708c4a244a7784625032538c23122ad29be1188af08b6316c44ba4a6b84624c42533c23122c92986118933494b308c49874a3d84624c724b2c96512e928ee11892ec946f499c4ba4a25846247b250fc2311c6928761189236943708c48fc4a198462300a50bc23121fd28561189158942708c484f48ef846223ba005c23100150c16118830484d308c413449e18462328a473c8e712e91ab635689748d571aac4ba426b84d625d20e3c1c712e909b6136897484cf099c4ba438d871a25d2129c25312e9097612e897484c309844ba425b84b625d212ac25512e909461288974849b09344ba421f843e25d2111c22312e9092e1258974815b02b44ba42278462089a17bc23105ed1a9e353897485e70bcc4ba42f185e225d235cc6b912e90b9617289748d8f08c436346c984621b2205ec231017908b6118822c845708c411546bd8d7a25d20e4c1c912e91ace35989748d8708c4361438f84620e3a171c2e312e9087610e8974815302a44ba40af815e25d2110c22112e91f2e9e789748d7f1afc4ba444d8ae2113234dc7c90fe227822b8caa30346294a1ebc9790b4a155c01385190f22485cae785710d6e203402687cb08c6443434d83d68ae3009c8f98795259511365ca802d107a1bf45068b9d089a47745c7444d95c620f48b78b710a9a4b5c5c383eb1a9e2df421a8aa30b3a16dc27d833b17361f042268819269e41c45b08b5114a605b40aa85708dfb2a8c09ec19714a500b65068a53172a157c0138aa3167a003c09e86fd06ea0e0c4ba8b61173616a442c8b07284a551c016947f0936135c5b88b7d171e1a349fb8b8693e359b457940b3816625d24f7c03d008a) (ReplayFast.packedGroup 6 0x337c43f82450e8529e653c8cd999b208f41228d9699b3395c11c8de498e331c411e8c7c8e871d0c66f4cbf8fda2d1a65dc61d13ed253e7308ef9047237ca46fc8df129d32e633f86210d9129fe2d4852f2a89089e53b8a7f1976089a658d5111cf1310e6218d9a994f329c11e82391ba9329e6c982451c91314604d8b9c931711a4b2b40bf817e2a1234cca851766003a329ca85017e329a1fecc511316194c37583fd0d3131463c4878f18a2572cb274ca7855650444fd4ca3893e41e2621cc4f0fd1262e407898b101924066218900994330cc84c844e99230404b2b41ef909607ba63cc85321cd226e4b0932d131101762d2805c8d331e7c34c42ed90ae0bb2270c84509c121061d9889a8fd721043f5401d808e0072636d20104dd310e2f88c42974f00d45d34c6b893a4fda1c0c37f0701056e0ad960e98c3129c846497392e609b2607c1b5181d1fd62d687f48bcf011c2f34c5b808e09ac23780bc98ab2134a1b93e6868316d41a040f5814203d2338c2370ce115b635e856c85230adc148456985d615a21dfc503077d30161e58c0498a7157c01386b7101a411c4c5c7c9131531464c58921102131362bc955c98970ef486a4b13962601cc51f4639973e18e45534c47abc631ca621c5ed0bc20bac9864c37870a0dfc59f4c139826325a31cc0f1168101b6036802e87fb18e41fe4c1f87fe101c644823918ed2f8660f8be117de090c5f44c1f986e08fc1228c1e986f31141208c18986b189c9654c2d81e22b4a615cc2b1d2d309e6168c35184e31ca61ac241048631d2616cc9d18fa08fc6564c2b848a36aa613c2451925305611f8dda982708fc63b4c11847e37623b3c85d160e4dcc3b387690cfe18543644b79a48e2de210dc6750126086a607c09700ca00ba50fc0550606519a4d2c1b106d91c060ba838e8b97172c38094b913491f4650f87d09817258c8394c05893a3c52601c373165a0de45424bff97fe2bea600cb4f02a22a2a505ca0b02a227925ffc5ad16492ff61db892f07752fae7568e2f0516380a5e3cdff04fe399a5dfcfeb12292ec6428825f29a60e4a529d319153914865538aa515362a842908a9c945f2b94570884115cd201619e88050ffe20824fecdf11afe0ca479c49eb9b4234ec1948e6a831f403c3ba89fd29f2063a4e9cdb51a960ca475849c18a5a56143de49af94a64d5c4ec493f98c21c6462d49298b7a4d92443cdab1ce20c746a14821910e370c4108ece91ab3c3c6eb83291ad9219683880ce898f131c6f48dbb0642346a263c4c71d8e0c746bd48339bd635f418e8ec8905b37ac79783291af920861948d5a8fb70e343e7c027169e2d7c19e87cf14a223545cc47cf804e2a82263c31f0652354a25cc0e3019d007e1ee801f11390f761ee8a0b09762e521eec4b9096e283200fc7cf07ba131c00f8b7c87bb1dfc1ee8a0c8f9f2e545bd84c70efd1be638586f88eff1dfc5c284af14151dfe26184ab140d1c063c58cbe8df34ef42558b768cab097c32a86f5804e033a32ac01b04c2009c08c82f5265a0e3c8c892cd0766056c14b88cb0d2a18ee5bd8151153516ce5ca819f14a515963ce90fc85db0bb42b0866509d64d8c32a86af0d4626fa19ec02705570aac59d4257a1da095c48687db145d0aae1558ad302a22a12184c843095646fcab242ab83022192134c43522721a3423d40d18d0a08b2030c0410d0601840a880d1016609a4415833d055652c42b285b303f2430418445658082212c13442ab84d202cc06882ab2ce90cf650c8a1f14ee42ac31d853b22024b3cb3a430986120cf474482351c910cf612189d286133b5471b82371cf109a6059806102a2170c020868303660c2431086790b66245c2d787c721860e3c40780ab142a09a409c833c886f260cb07802e867b0e3c19e800906e62a12184c0412b3602cc068806102a2170c0208683105a0ecc1c78a1f20720dec11483092ab108a6552884515450346020822905ca0342114c1b301c601041da86f51eb210dc05580b1046205d40ca406180821a0c0d9806101c60ed437a92d91eb22e5411485650efe1be42d98701104e10dc05580b1138208c221bc43711951be602083b501c63d6437c81b3039226bc4898b43061a1ec4575477f816601043e385af0efe2bc4409477f808e29aa380c3b503661f3c692861b068a134400a90eb13951596174806084530104030822920d659d2114c041076a038c0d982510156011c4c1843710650186020868300c21594b3a839304a205d41d982290c7603944f546419d523a6c3918ea28c7742ac7ac85430622585cb0d4565808201848208bc6867b06cc4c442ab808220ac34182ab2c3616bc41485c1071e05d419e8f5921560c4429d955b0a9715940bc433d9432226a030c04100c2212c02080610f8e16bc34181b31a9e07bc40891eb172a2c6c168863b21860cf427fd3c5154101862a58d4f00821a0c03084ff07660d1408b800880c31a0c020854b1a9e2e54692806103d200241bd80b28a97010441584ff836627321bdc64106f511de342822a80c301841d0c4d1068b152c5504061969e2c6c0308aa0867b0054184c1fb001101865d88b5f07320182155c43b099a038402085af0f8e2eaa030c37d068a33fc709827d05de0052020c6830efe353c5df93e3052e2fac0308151014e24fc18484cd01ca)))) (q (q (ReplayFast.packedGroup 6 0xcf422088a9113a10ecb0b80b30a6e4b3c3304441867a1c6c4e2883d08822a5c5af86cb1801110641e8561067a16bc33087cd10161aec35481d1933e07421eec49b06f209942258ae10e164f8c41e828709660f742508b6f170a331c2bb85892bfe1104405826d12f6497a225c37902a2112a07ed2170ab647cc07e87cd0f9d0fae0cb8a5086f3099494342bf8e1609949f185af107a1344406880f0d7e1f341bc864b09fd0a1e13286a116f5099641e826510a645bc19d855f107a09944298287057e135c2e942bf8e16536419d82bf0abe20f413288532a8e266c1e584b30a9a16743008b9f17161a44a9e843507d62222300c3cb096620fc5c48af707d61b3c487896711fe1c8430042658e160cec0d18264857f0afc5c9499b970220fc5bf444f8796113c84c8514930f0c4c2e8495f88d217424a7ce45190e1014723494185aa214a48ec1b3036e09ba489c4690d8d222e5518a9b09422a7243ac9c91856090c11f8de490a72de40a9ca0b0676214c0a989e502a2283c07889fa90a704f45054839909e4c2240dd373019d03ae07591aa9033011c5d048158f9a2a0a3cbca9518e2091411c8c8e82a7054c508477589a23bf43218ee51c2600e4659462989a237243af8dd28af32b244a7456b803659d44d5838e8a130d1c1c743df83f2081c314435f9de250fc76f43079b963b7477a8d63111651aa10cc4ed0ed5057604d80bc828b049cb2b413d827a0d7c183882918f205740a2818a82bb086400d88530f3a169496f878b125905161af83070abe20a463c82190f3a20e40a293eb0eea3f044944145827a2de41af830710a604f40ae8145004e07e410c814b28b207b43d983df0a12081417b94c7212615ac1a0808e8ad7358c1278d151aca349c317872110350d7e0ae88532a1a3842183c33b060d055e0ab835f17a60c8c5f2435f86320c5c5e54307828a214c4148c792c3621d4557821882bb503c2d2835f0a1208642b593f30be654ec2bc8c790abe214c55495a10b4e15ec09e877d028a009c02383ab016e0db404b8e2103fe079c40a87030f2e0c1c40c8a9915462a9454f815d15361a44960481982ba2064849925c903331a46698b12902b0ed45bc418b83162a123cbcacb135e068c0aec15d140115ae1af8509281e15e463c85a50abe214c55495a10b4e04f410c802704de026c8bb8b27056e078c3d9820c8acf16fc41491348a13009c284435f86be503a1efc8530abe1e749078219003605148f296030f1226721afc1450af20d7c63c42c39cf6324c73f943f1c0104f6719814510a60cec10c813d12824b5ca07857907bd06be3738c6c827b20e42748853105231e4366856b0abe551cb08833b028a0b0c0d7813d032e159c525456b8ad6214c5de456baa1a15aa0d7c1af15b515ae0a2833b04320f7e63c961b07bd159e0cb916f149e2954524953d149914262d48b0e87bf21d43cb42c395322a6c5528aa3153e54f454e413d827a2b8a10cd4b50ad6006c0a288530f3a157c01385bf04320b0c100865b0cc6261c48989b10dce257c28485011eee0c3409a8021004a0fe42b391e507bd1b9e342867904dd1426a6e8853003652d432d86631362261c10082c30ad605142af802712be1c0c7bb91e506b20f7eb01826e8587081ca5a42198cd652d20aeca0f13f227941be88f882af30a45f4831d17a905160ab8653043205749b988530f3a157c013891d07be504450489d9029605040a28d5e82af006c6058156843308640ae855f0036194c62a8383260908660ae941113c905763ce891d10a6157c9b9815707be2fd4013821902ba557c32995f70296424c36693e928860d046af8d6b1a9a205416182fb034629121a0c37707062a42161ca9d15362a7c12b8a9882bb57dc373891d02024dcc5fa879d0abe16fc7c88575164e0fe40ae8546843324740ab937317ea157c00d86532bee315484986cd17222e245b990b116fd055e9b988530f3a169496f94970036258a02dc05b005d054e5d6881702a60cec1614153907a477441e94ab141213ec4cd8a0f26e628142db849b09aa139c5038a03028a10d412b854d10321b5c4fc834102a6055c4fa89e50a12242c10c904914020304a6845098b3e555a1a0c54d09f6167c80f8341123214220abc15713fd266e9b98a051336009c41e8b072096314c845849b09aa280c3be8a09028a441c5034c2f95e209725fbc5850aea1894a1387b1102127a6301862f0ce114ee4f484fd0a764382296c5370a5a137c9a1427784ee289c08280532c6e22da5eccbd918ba0c846174bab96f213a494049e98a6e14b40ff82010859160e0a88b971676440c5c6453b8b0e16142c1853b0aea40140679281031a03745d544c3896e130c4f446ed97ee2fe42c7438b87161bb2672c4d11e011cb66cd91470e5a47ba671cc7b04723232468cc47047e2342611cbf7047e308a639cd130ca523464688c7299bf34540b08c748f77344411a8d0e826b1eec09a8546975b282c690416594d62eb206dc49b02ca262406d80ab0a0d2d1e4f68fe7168e497c3f68388994f1fb459849ed8ffa11c43634187ab0627da0b9ca7702e655b44f081868a3f27b428f84af156d111607285f3088917d67a8956d1305098e24d82631f1e17d20fdc1fb085527b628f89ec94d3378c1228f1c80db14ec29b850300d921fe6538a688e87) (q (ReplayFast.packedGroup 6 0x2d7a36ac57b137903f607e8bc48d9720f4acd43a1827a033a1bec3a1107a04f481f8b9b217e2d845ca839309a20df411443a1a07e0e8442286cb15ca054455246cb908a49ca1d0c83d217e40fc1c9813d207e20f485f83a0890f124c243892c8d431a8465b8f03080a3c1a350c6a1196a101c78246a1880220d234dc18315c5198651284948cab1e343ca85fe82e705cc094464b9c4e08f473e4645848608f4699461b846a323a300cd39046a351a2f7c5ef0e561b522f7cee70e4a39f22b7ce811de21c6477c406580ca4cda2a6d0e1200a3f222a2c7230e623a0228fcf9706c60e221b0c58d0b02161c2bd836115d1130e26193308a3b1f4c54144c3918e09141208e848083010412f44b99bca0ca47934335807a08320e7c6731799029e29b85010c8901060208027072621940209675014e1edc0138371107a033c20588510f561ee43b081cf04a202cc54d41cf8036009c067967508160dc43b084b912aa0e5c179826d067a2b0c5198b1b158a2adc5a7965b0f82488c0aa8799157a264427e88d7066a073c261807f011604943b280a91fe22452261c027019e0bcc133820c897302bc0674251980229d45298aa681af4d243e28b62814f0104013885f014e035a125c33d004e498206bd0310725029e013804110be1e743db851d02b20e4cb3a8cc9019e171c00d80e301ae0394b0d88410496094405341a7804e069c07284b8834f147c0d384c28a3b009c020885f20160e4a25cc0b30df1110e221802e888b215c14b40a793120832020c0a71096010441e838d1375029e41e8445034a212c0534445804e0d3e1099285147107460a88a9e82e728643b24041897205cc32a804082e705cc023838f0dea006c01383490a89010625c804109fa563c00982370b662f3a020c17320061794023838f0dea1fbc400825f0b8221040208b3082e7097c3fd88010fde1ffc0b986f5071e0d3c0e8958f0b821c043c2856e83a30cf412f85c120e2224c22285ef17e60742222c01b068e4f841889191139a0274222434f8caa12e20b9c6f50972090411d833d03761ffc3fd838f02e60d3c28e838f068e009c08c9191250105ce25c833d0ffe1fec0b98655037615320b9c173071e41c412f454d9b1e0c7c6cf451d9b3e0ca45678d3282e70e3c4008027069205cc940450ba6ea033a25cc4b90ffe1fbc40087fb0a9a142c19e8d1f17de2fc419083510f0a14742d9d0930679142e3fd87ff09720cf42a6832106a2009c2d98329071e0d3c1a3850b0dea04640c892808b670cf43fd87ff0972153419085b30036009c1c780cf25020d1c4e645b3867a0c84013838f2cae4a041a7834723220464731435186a20e3a190c3210b663b2c18e8d808b670ca418f8d56864337d468f83211b7d15362a6856fa42e052a2a6c8012b1e1fbc19e87ff09721fec5678c31008a50a43c2454b80aa101401a8ba700ee0b44b04886e8a8b255494044b9804e033c3fd87ff0a8a400c2f280470fde200419e8027097202f45919281062217045ec8f488973011c00d8027015612e41c74545808e006c013838f214e002c5ab84b9a502260c8058040889f0ecc22782668913508469d444f871e20ac0ff813d089e0bd46018008889f4914621844b98061342220c13d16bd084e515815114a105be0b7816d042505be0b78a62882b238c54f43f9808e186c2124279978e09e41398e1c80cf019c20a848907f1108e0ac916287c7462c94043dd85de033a1ecc65316790a460db8807125e40fc3f9838d15ea0a421bcc143001d0d5661b838115090cce0a5809b001616ac0229429288e20a451e858f13a20ec453b42bf8b662b8a143c5bb156902562028607291a0252123c97d2659056e0ad884302862a9a0e8c349069e0d542a5415b9542050e385826527c603f42258b3b02b61e445c6877d17322d3c0e88b1b0da229441d3879906fe050c2ce860f1232248c47e88910ade20920e8c37904ca112c570815b167619743808661075e0644132844b06f212e4570415b8896099438593e301fa2cec3c88b8d028613ec3be8b990b6e27141bc8ae114a2052c2a7860f1232248c469886d03a21e943e68b4316362d3c3cc815521b20e9c4928333285e033c03783e905f2073c0ad813912c90746132844b0e161f6c9f140fd848e0afc132844b138a0de4570870b27c620f407e81d1171903f62ad92170b5a146429180fd009a0f8c3e7880d0d36203a0e8c44b04ca091c4e2870b27c620f4143856107b21aac35e81d087b31f6c406428788960994528813f0a0a091c15f828706f22b845b785cf1942068c394872114160bbc0a58d4515de3502123c2bf050e099422589c506f22b8438593e3107a1a542118b5f0a462e34123856114a2113c5b7424784ca112c123865d1675091e132844b107a1c2c9f189c506f22b842118b5f0a462e3415f82870d2a0f745cc8371067a050c6508b6f088222ec46c866b169e1ef43cc854514a2052c96e81551636033c16886d1074e3d441ec824706663e2418f8d84888316844478909222e477a15fc2bf0e1609949f1844b107a110454b87ce89ff068c5284441857e0cf4132883d0e164f8c33085af0f9a202c22f837904ca112c570870b27c61aa44e286bb133e1c0419e86610b5e170441e92cf12e2196c4e043dd84ca112c5cc837915c21c2c9f183dd057e) (ReplayFast.packedGroup 6 0x30c71e40db8022313c08080db04be069c133c1ff1959069e0088aad034e152c130c1e71c19097e0088c4f155a069c080823703fe32142a581e71bf9069e0088edf046e38e206dcaad07f2313c061c1ff002204a40b9842b011228643bd8b7080e30ea41be801b17fa004426883a90fea300c0388a8515462a4460082fb2886052c17e80cf0f663554177872f1a7901c60a8819b15ae0dd45694067802213441a2822903360106114815115c6211457240278022185c4d9812b06d1004e39480ce8023009c06d80130752004414a82668027004400d8041018609b4310807100ce004c4c2407197620044061826d14d62bc425680708187019c41492b50d9a207c0d3801b067a009c12f83b304260e4c4bf93952cbe0bf406181511451030e0618041004e2e145b78b7b08f62e3209acb230621030e0fc80118022019a052c27917d5004e00d85090531004614a826101b61b2c3ce80a500360cf4013826d0dea02a405980af06a60e4c1a88519026a1ed43d994372a821e243c7892f2642097c09c899d0302260c4b280dd00fe297410684ef0a0e030c44380110026316413b8bc8826b0d4c1c9826d06a2098437a80af0152010441490e70f3a16fc00d880b0daa15d412f89830082063408d811701ca03742e3952d041a0c843358ff102690d461c9804106a10d4e02080272c4d098613082958082009cb13838e84970fec84740db81b6097c020833d00ce534c17e839281b7097c0c0829504da1bd406d80a50082009c12581a700ce1e74a6983b5105220c41c9965f0296360c69d8c6f05de352c13b8cd701ca113c2e3820d0912046c333866b163614cc6be4277812609da125c295004e097c02083710ec2054437a80a5034e534c1da839304962c6cb2f814b1ab6505417784891ced0d462638a5b02950d368768339a1be20da14ac02725020e3c02094d300cd063e4c192cc81b70cf437a8125067201040ff818f1066045c14a801b004e097c09c807f0116226c4b2854300ce59d4a1b80da831f0a540c7825e80b700f404b805a852b0a5437a4349a31648ea14ac295022e02a400d80270552262214ac041067a0ce40ff80a513d60a540928117024620b44e982331bf633840f9820b1b1627f4302873121690a560ff8339040a010419e882106a202944f589d3112a0a541198bf9071e0d4c1c4965686730ce4020814b00ce156c3ce820b0f790ce603381a7098e0ecc12f4295814a0104ae195b92b810a469228193056e56ea0b5cb9502a22a8a052c339052a0e341a4825f00ce17040b590e9248a1c1c14880a52ae50d2614a825f20d6019a14ac29507250d1e88d872f0ef103360668f371e6a1c4c75242818502060c5684339871e0a561a481a684af572c4cf91b50bfd069e020959b00cd05ae136804100ce566c414879d0692439c1c98685248a0adc36a822f076e00941868f772c8e17ea0b4c53d0c7a0d9a066d44f1d561c343928eae80cf009c067807104be006c020802706e205a40a88aa700ce148cb3a869d154a09b42ca80cd05e64d8c54c816b153620dc49b8939114e0ce43be81a714ea038c96e83af2bde2d220d3c8fd02a22fea0b5c2f304da05d427e85c100360104b2685ab09ca0f145948294819b097c0b48151154e010400d807100ce148c55287c10b2a009c34e82130aa617041b88aa3019a2a6c2d585cb02d62a643be88af1ff5033606683912b7905ae12f816902a22a8c020801b00e2019c2918aa52cea05d455380270426154c2ad8cc32376108c96e8a7515161e641d383e30fd64cb41a681a680cf097c0b4815100e2009c03383a91375019e1c98041071e09b43c885ad10161f2400d891b00cd05a6038802706e22a841e6800e80e3009c067825f0b66054401383470752010417a80710ad62dba038c027068e0ea417a866704be16cc0a88b8d008201c4b3a8b9704da54b43b184e509b21b343b68257170901c6013834707520bd4333825f042616cc0a88b8d0a9e13ec5cc85b7067a271c4e190930e161f64afd884916f6265c6198c01124619440aa87991122249c2ed93bf07da01c40b581688b670cf48498027068e0ea412f80410d3a2a7c55086670dea0bd4afd8a9b0b662a64258826908162a722d9c2f5008215ae9b1897327110d1e2d9837104be1d840a58041067a009c0678213153e2a9cb2d8aa513762a2c1c6907114ea0e9c6b68347069234ec2b58d4b03f2348c402823b1b0515ae69d82330912079c691425184a22a6a1e6c02700820ea412f8c010ad609b433382f10ed6019c1c9869d02a221940678b99172e2c6c272840b29fa1e643e083a716f62e1484e8b6e80cf17042b5826d0ab6006c02085230a321e442d688ab0f7a411c211918b265a019c1e645178b8604f4007408d828602340a18aa486830d0428b8aa48f5b17b42f289210f951e5673e8e4d1d0517a62f485f70d8224723c6ceeb048a379a3c2c46500922962394c85d0abe174c27691328e4f026c9b980bc8e3730dc1bc47018c3a1b0a113c02514ee089c4f081770b1d1b0e33f86c28b8b213440644c7a69a0e4a006d4af00190c86020833d004e131c41085c5172a0c8439384c68753056c14b42c18e0206aa15acaa715160ea453140fd81fa0a5a033c2eb0036010415a82c10ec6254c81e87ad2452019c2a3470193e605446008b99073a))) (q (ReplayFast.packedGroup 6 0xc840f68a251de2383471f862f080e0c0c7cd407580223a0403a8ef902e6034c0c1820d033a0a620c1c01101a601d477c8e8104ce049438f8ee882e700441548183005a33e474080751df20a140b98b1c8553004403a828183ea15ba0c1c01100ea0a042b78ef903063a02140c0d305020a660088267195a3a0403a8ef9020207d42658e0c850300440698267195a09bc04d80751df23a0448e802d19f205cc778820d268e0b3c1578edf1daa0124017932d0d35099e008826f013601d477c891d005a33e40b9812513123ba49968479057e01ec5c34261827a056a069c01103ce034c706419d8022060e38e87b71df901d6008818300ea09820c1c01100ea383431f826f0566512c00880751c1a09bc182809b0dce0acc11780af02e6107c0ce8e81123a00b467c818f02520a0426b8ed51056272a03ac0111d0200b467c826700ea034c6e680b32ad600cc01d8cad23fe3b7a069c20104cd01d6008826700ea082c65640758022099c31b802d19f2015c0b98101189201bc094857d1dbe00d4069807502c23594100826f0dce08c4512907103061bfc60392808307004419940d38022099c016863719f23a0413e805702e60404437887911d2080413786e70462289419b82b71daa060c1d680d3102e11d437f427980222a4a133c011005a33e4740827d1de20f94080826704de3f5445f827905ae00440928cad1d023bc4080854b053109e60088e81005a33e4080827884cf0044740802d19f23bc40808267195a049413cc6771dd1099e008806f1d0200b40948011013600b467c83e51faa22fc13e810105ae152c76f8465055100b608d802c83b3015413f81d8805b004408c82671dd200b42a287b71de100b608c8267107a05cc08081bd0b8604f4016426780223ba4740817313963bf41338d4f22de1ccc8788279171d0c860088ee91de23d34203860923060c060f68e0c84cf00444bc89ca82e7099c0b942e183e63832154c0490179099e00882f51d021c2c080826704a638fc0ff8cad002208040f38ef11c1a18bc02a82731f8d099e008826700220804385810104c200447788ba705332ab476f417380220bd4740891d02e61c2c0808dcd04de026c1548ef10c120a64844803b006600dc76f8cad1aca04940458989022e541c16fd32d061e4a0214cc01105523bc417a826f01363a040b98b83017a0a64656820d009233e41828edf059e3be2154c01105ea09bc04d8dcd1d0205cc38581010cbe19a486b8edf0c2600ec8448b83001632b414c8cf900a60aa43a087591df23ba4142840105be490cac842a98022359401d861302e604044e584ed265e3ba484984010e290a6600882f51d0205cc385810105320b844618fb1055237340e0921d1dbe32b4a798ef10cd253ba154c01105320bd4740870b02020b844618863055205cc8fd42a980220bd40b9870b04de487408d8cad1dd2080460b8ef08533004417a8173053209bc0238b028533004417a8e8102e61c2c0808a191df223bc70684cb170632b20b9c29905520bd400880b309ca09bc333817285530044059937305ea01fc48e88cb094a0aa214cc68326e64a0214ace0d04fe278ca334279ac0e3b7a13bc0111a9e16a435b8f87197620e20d6c011035909b600883b1272e25da0ebc0110a7a16f461c94cb0a0d056e0468296829f0a5c19d815a8047004450a861d008a008c0a787f11006075c57e925f014e19fc5ef8b3084bf00445ef89dd06010786008809b01322f7c4ee838883af053c35487f10fee008c50a861d03ae06dc118914912ee004414b845f08d2250c2818131071229fc0ad8c1c83af00445ef89dd071204c44a1414f80222854011814f0c3a244c5378bdf13ba1b1c238846f087a075c3d8888d01ed075e098830f23c1008e00d80110c3a285401180a7008a075c5ef81e10cf61a9459880bd0a2238820f0c0110c3a008c2ff8773142a2f7c053804503c21b24a14838883c3004430e80230bfe1dcc50a8bdf014e1ad45ff41d7808a25740a740a7802214044ee81b70cfe17fa011c0110f6228542f880231006029c0eb89dd07fa45220ebc0a700461fc43d88a152c9e004435a86eb22922f7c5ff40a780461ad440187f1008a285430e873d0e9e029c008800b01364cca053c0110be217ac29c850313ba029c04d81e12291008e00887b1029e28546cd801100464dcc26883810ca5053e30e867f0e024524364845f08e21ec400881b704624dcc04d804516ae075c345878b0ca6053c0bb838112e2134462b41d7836e17b437583ce83a700442d694c50a5e1bbc5ef41bb802213443a9873d0e9e04947728e8719fe190c77f82cf1965069e0088deb1dde08e472e415f943204a207bc01110be4f8c6cd40db80221ee407b40c386822eca02cc1f900220fe473f80590186004462783f91de239fc11b83ab1c79016600883f9189e3bc473f82371c7a0eac0088047084a178c1fc8c4f1de208dc71e809b045609c451d85e50bc22bc455681b30202046c092907119ee016434986950e263bcc15b830513b6060c5728adb102a11fa02cc011155a32ac02982711de208dc71e81bb07b2079c02c88c305bd01660088e0b1dba32ac01a8271187e30ec433887324c6074c0eb805900ee01d477986330806057c0b082b7124a276c467832f0655030e0088aad07f2313c06d8ef1046e) (q (ReplayFast.packedGroup 6 0x13444258d9a83db0cec067833b2502004419d93b3037652c4601884b03d30044091800883b31f1c42782771f01075600881d50a1a35720eac1d51a2e0c646dc41d586462eda0ddc33b033b02cc067419595ae0dd45314183802205d45eb417382a20cb454f4135950a054459d412d80221ecc3db880c817318bc7d888671e8e404a050c01101723bba005c0111b3603e4096874f0016083409289448017004409680f91b36026c33f86530142002c7cb836306b206dca6b8abb03be04d4095817311a904d62f2813482e7004432991250d9217fc35b95cf2cae3fe40dd907106fe0ad2096c0111b3605cc182812c82e700446cd80f91706199c10640a18022028207cc0110d724dcc6cd8c1d01da03e40508652825b07d43b440f986c2147a076c01118462ea205cd3dd1d3902867dc802328b1024674982351ca5019674e82351cb9017e860815118022c6c1cc8b5e80b700445139211116632cc43381e9040628c202bc0111962380201dc3b3032900ce00885c4805b00444ac4001800200b44294001802200cc74080570022000477c805f0122272c3a38033005a122c8bc84f7088e0fec02d8dcd04de2864232803a80b700440008ef91f46004402f802d00023be404889cb0e8e45e401984651372383404b8e8112b63b5471f82750916111c48e806506be32b41a4805a80cb00440198e8104060192048c01100663a040328011007a017c016809119f2487426d90c48123004401981091d0101960878cac80bf004401984391d01015e0848cf88077297c76f4033802200cc67c8103150100ce008803300023be45b68ee902221294656403380222a04008825d1b9a000477c802d0222040c7748cf90e960ab424594b3276229f476f844714be0fec09e84f68003004401d8cad00663a0408780010d9a08040f38ef10ade383413f9467174e3f5476f88bf009e189c21282da807707fc000403383f20006008809104de3a0448e803300ae00b46228c49000200ec706805f00b6303c65689ef021e276202fc0f9090a01948c585dd014204e42338f3e80770044000803b00ae017c65680b92679017e00880911d0200cc6e694671012017a05cc011012200ec0008057123a3a0405c8ed5012e09bc019802d188a312407684850142119c8bb40b980220e5c05c8cad00b6462c99e4001802200ec048826f1d0200cc02b8dcd0d9a09c41588e0d000222947ea8899117e070416c8edf0afa15ba000c0111d0202e465686cd08ae00041058ef10ade405c80940b9821e1d2201dc01100ae02441378e81005a00ec1588e0d094a32b40878941099500ee0088dcd005a015c01980751dbe00ec04b826f1d0231146248a7b13c202e499b81752c5623bc5d089451c1a27bc656810f03b10286050818906ba1b6a048c01101220814656803300ae3734096805f049a225c71f85df060104b6008802d05ee2a3c4e5937309aa23ea048c0111b9a09c41028cad00ae0a947069263114a2264016803300be01d445689350c62004476f82071de21824202864c80eb11940248ba0806700440198cad040a00440198cad05c2004402b8ee9006632b4740871f04163734778803d005a09fc86283fb03aa085a019c0111b9a01d401980111dd21b347788f4d0c12465a019c0110066081c7404075802200cc7408207002200cc7408dcd1dd2015c778860900ea38fc308830080eb00b414f801305ed00ce008807500ae0b34137803311de3832019c01100ea015c6e68ee9022600cc0168a1f08023b7c0248a1680eb0044166826f1b9a3ba438f811300ae29cc77880910529015e0088dcd19f201d4740826f050a015c6568033025a3ba423c871f02e62b1c46188bf1f6224c48ae923282e700447408ee90e3e33e4082809b0d9a311462481731c1a287c87c8407080219b47788edf045a08ac13c846d08ba0b2a0b9c0111d023ba438f8cf908f20414366802d02e64f44b2b4173a532288a096c01119f201d47408057195a04146e6803300a609bc04d802d13b204b43c28edf0c260b3c77881731c1a115c50f8783114a0fec4798b5700223b7c0168d6502822824951929f088e272c3ac84f882e7004403a8e8119f2015c656802d04de1e1476f82cf03ea3bc2096c0111d02014c366805f112e22647ea88c108ae2b1c1408e0c80bf0044a7981c11de215f476f40578022373403a8e8100ae017c706805108ae229444c8183007a09bc04d802d02e5015e008818300ae1c2c01e807504de026c67c8e81050a24746e6802d005e54e476f8aed0259060e008807504de3a0467c86cd005a3ba4086847903064f445034183813600b48bb4057802201d4137809b1d0233e4366802d00ae3ba408684790e3e288c9e8917680af004403a8e810d9a015c0fb856f030504b609681c08307004467c802d0212283202bc011007a01d4137809b1d0233e46e6802d1c1a015c22b88a5113205ce0ea8011005a0704a9c8ede80eb0044540801119f2373401681732cae111c0c1820715623bc476f941900ea23c20c1c01119f21b340168ee927a2041c23c8a0682e700441268e3f01260a3c47b88b3116e3ec443e94f31de2070476f857d1dd2034e23c869e80eb3f549288300805b01d4016825d185e2ab41ef9002805b00446e6801100ea048c6568033005a33e402981271dd2040417482ef040e) (ReplayFast.packedGroup 6 0x52c849837300e10606329813d10a2156c0a580c3212601c6268838e806700aca1b803280cf0cf4080836900021d9422584eb02363f2c16784c700a600d420291810bad01060208067075213445508b3b06ea2d7c82083eb15c101061d480410555019e03393e28083134403892810d9606041d9804106e607ba038d281107a08a40de84150f5a2a6c87486cd0d960ecc03884850d2e1a3417e8a2b019e1fbc1d1963f153206349dc83948fdf2a6c3358ca115311eb60a89280882b597c20a422989a21eb441e87ef29a62b940cd82288fdf030c26847ad870608a2033c067107a589a3c1c78304e9158e0058274852b211c8a487412cad09d63d68275052a0fe213ac2750ac51eb600a82751d5509b613682ce8c83190479087251e4d004600887ac8f2b00443ca4089802202222f7c0110bdd1e36008878c8c97004432545e9802217a23f5c01117ed15e600885788fd30044672477580221dd2261c01109851f9e008891c82af00440ab41af802206ba3f2c011188d1f7600888d08fb700445f042c380220b0a183c011060d1f3e0088cde8c53004431447cb802231ca373c0110dcd160e008858283df00440f7479780221e5a0d0c01103411f260088c268f4b004446f478b802229e23c1c01129ad1de60088c4a8ee70044626476d802226923a4c01110fd1d0e0088c428e83004481c473380222cba397c01113b91cb60088b048e3b00444f347158022428a383c01110e91c0e0088b428e0300443d2444d8022113204fc011013d1bfe00888c48deb004444246ef80221fa236fc0110fcd1b6e00887dc8dab004436f4015802200522cbc0110b2d0c2e008830a8d9300445d246b980222e8a2a4c0110a911a5e008869682ff00440bf44d18022134200ec0110039002600880088d6f0044aff469f8022227a127c011049d035600880d48d370044972468b802223921e8c01107a11a1600889d086cb00441b246838022573233bc01112ad197e0088d9a8cbb0044441465980224402326c0112af9191600891468c870044961463d8022422a319c01111f118c600894b08c370044689461780223d32308c01128b118160088a868c0300447b345ff802223322fdc011272d17c600892a88bdb004499c45df80224bf22edc0110e85172e00892e68b8f00445f645c580222f7a2d9c01118bd16ae00892aa8aeb004451b456f802230822b5c01123dd152e00891b88a8b004446445398022327a299c01111e914be0088d888a4f00446204523802230f228fc0111c1514360088dca8a130044407450780223b4a280c0111c0913ce0088ed089ab004477244cb802238e2263c0111cf512b60088edc8917004470344898022204a242c011101911fe008881088f7004467a447980223b82227c0111dd5112e0088e82888b0044657443980223bca212c0111dfd108e0088d668807004470743fd802234521fcc0111ba50fb60088dce87cf00446c843e58022371a1efc01118e909be008826e879f004469a43cd80223ae21e2c0111a7d0eb60088eb68733004460c43978022306a1c9c0111cf10e460088c56871f00446b5438d802235821b5c01106d50e060088e6c86fb0044652437180223b9a1b6c01119550da60088e7e86cf00447004361802236921afc0111cf90d760088e0886a700446e44351802232a21a4c0111ac50d1e0088c7e868b0044693433d8022324a199c01119ed0cbe0088cda865b00441b6432b802238ea190c01119d10c660088e3c8613004472143038022388a180c01119090b860088c62859f004467642cb80223bba15fc0111ded0ad60088e128563004465942ad80223c02154c01119fd0a660088e86852b09040004279802209e40008d35046e34fa140c2810c363272140c23d0486320a13cc6450c0109de3498000819b0d1c0664275848620ba136ccef047a339a12fc011124223ac81c41f780223b9c72a82391bc506ee5b78151153105c60a88b84829f00440ba83af06d5038600881bb02e2038441e814f26e6233422541e98ac219643ef41d988764f0a070c1e902e2111419d81e9002208ac0dd80e104de049c53c81d90f9a300c00087b70e46237a0ecc01101c216bc5dd40e1802208ac38581d9003606ec35d87f70fda11a423780e117be27748a38b4703ee232c29388a90f6e4bd2070c1710e1611bc3fb921708be11a43f686bb0456076400d81bb0b5e048c08c825f04da16f407091e9119614dc0fb8b4684db004423487f70e16006c1368275115237247769281063e4cb41868eb684eb11bc234963484db02ac0588267831e4a0212fc119015602c41bf837315422a9c54f818f14c6097c1848a9c84bf02c48f485370fc907a6008822b03b205c40dd87e71b361ad4093811908be069c14b8d4f03d20dfc55084bd09562a648508a9c845b00440a78d9a84570cec067421780220004016943f09e507b6008846904dd076619d82aa82e300443e393b3037616bc0f6826f0d521aec0b8833b109607620fbc011077e04c468941d9802202c400d891704de11a44ee8d9b1062134460187e504da1c0c1f3872d07b219745514171802205c40f6826f08d258346904171802206ec0f689dd04de16fc3e383892962300c0b8845f08d207849d985af27c2076412f8b9d2c16004409a80090fee344a0ecc1bb03da0044a588c0303b2))))) (q (q (q (ReplayFast.packedGroup 6 0x20aca0a8e168573054c01d8221866e030a108c21101ca033a108c0c10076054c0208be70f8605ac0dd88a904423184486890b114e24dc9058aa106de4f7c0ce863a82a7212cb2f8033027a010401d8337042205ac835815303820b4c15c863b03de2b3417b93008573227402081bb088e17b427c8f1503a3173c1e581d084231f1c09e90e700661b3416682b90de6006c37b803b02d641ac0e080e504220d5c34b80e5015202bc5dc42118f8e439c37986f706ae1adc33b8041066e1f4434f82d10422121c0a28e30859b41ac01d833703de018456680e0857308840b58041037617b431d84ef29ee30145c6403b80760ae4548815108810ae609e904117cd08860b88a9c80770e8401d865907661f4caaf9071206203943bb8544807711040a882e705e62a440dd85c300820ecc2b2816b05fa0b342ca8ffb127219440a8879d14562a148648a9f0ab600ec3029030807719649f594d30f3a18c41d981750fa6087411091c305720ecc2fd8175177e00ea17ec5951ff624f44b584bd0d9a15442e184e1181202cc31d42f38b86054c0d4821285cf557c0a88a9085b7188436042d9872620ac14c42b9810a071cb2842b58cb21ddc3e98544837729241738b6903760ae450182b515b24b5c5b5843515320b645b985a305b62dd43e0941116e2056c34884a105db18aca8e42e78572280c83d81ba85b704f40dd42d9867606ea15cca4903462a6215ac197153106ee5b781bb270905fe26c885705e600ac0bf903c8307060c7b542ad803618f212bc5a72b15093e8348f9684631d343a7841484331edc00441c986be0cf420084c683832c6c0a88a74825715ec0ba8ae8821b1ec43e540e98ea6244a05cc6450ad6101c3ee808880bb08c4137405b825614ca01bd21d03e60b1a003c38f06521fa2001c05b05d6199c07481c109a24dcc394800304320432001c05b05d60704001836101d21344394855f0cce194c00d802b134e1ef40038979073e139c4c681df041a13b402e40078296228c1e2831d0701000e07481c109a21ca42af93730cce016c329801b0392000c18e80372822043401589a70f7a001c8ee88a2800f09c41e690131132230400340038392199c07481c109a21ca42af937300b6006c05c885316f204344d387bd26fa000c1a4410d85d609bc3b186b905660cd2001c65300361acc11494430006108c39e838d02260434127921d0d15000e001825b079d02e60e480e903821344394855f0cce016c17582710ca6006c385810109da086416d865716664df44d386a711860d243de8fb1017204aca79834503e6093a0e4c0e90382016c26893730ca64df41fe909312f2139c99741c18cce016c1758653003607240e0837306aa0dfc4d586b505fa052c12b823f0f763474b2b8b831ff20bb46338ac11a31095e1aa83730f9a34445e88317064a34f46a483bf128d070633381c900b60bac138865300361c2c01586a70d66030c19b821d055a1da412b82b911663f0c7d888bf05b20ad418b832303820df215cc2b9062e0c8c173837d05b2230c431838b159e35cc6b880031a6d0e2e7608bdd1d850df66a08acf1cdd0b9e30981c11142226449a88c105b20b9c32485d90c5a085471642e79a8a2b3c73942b9856a0ae41e082e684af199c2cd8ff9081e0e7c12b42e785ce37bc6ce8607042a176432442e7a52a366430390088573365494a8dde856b36b46c68db10cea18b410a88b310c6193c32483fb0c0e166c6d442ad80b60bac33381c90056006c35982710ca61c2c39e95cb073e052c7fc82ad056a1bfc68888a313a90ad684982d91a32347468d88c307fe18d2156c31706460c9415682d911863ec40e08d51280235d2156cd49114634f20e4c05b05d6006c15640e98cce016c175801b01d20724156c26f0ec61bac372867706aa087406141c981d2199c02d82eb04e2006c385800b00561a9c35980c3066e087411481c9055a37c46d08df90cea18b410a88b310c6193c32483fb0c0e166c6f042ad8ca60c8c19282ad23ba4a02156c14b0c2250046c341c980b6194c00d86eb2b960e7c0a58611025605361d4839481d3199c02d82eb0ca6006c1fc8299057e03a400586a70d66096c1848003084a1bacae5839f029618441c7812b06520ab2001c6092012252c4a68fc311320534001901281d30afc1fc860905d60a64385826f0ec60acc15c82b5216a0aa202dc2eb0066006c38585690e6e03a433387630ed61bac372867704a60724173837d002a000438e80cf00b6046c154437d83921b2a173c6530036134434e80c3070608a41c540e98e6e15a400d80e90cce07241cf82e681d307fc0a5937321c2157c39b856905d600cc00d8667038e07243b1821905ce1bac37288530f3626fc3de81e702560df411480e9018603521bec2710e1641441f580c303560eec283850109e60df43038c808e87504442947378ad209aa365c01b018608a49404569989e1ca4175856906aa13443a191fb0e6e0eaa2b4c01b0ad2121226acd110486347a20ac4d50562100416543eb843a1dca1d4c3250646361a1cacdfb07f20c9c6914229875e0874480870280672144019879d27ca214400d813d0ca6258c11484d10296424c1c74229803600cc62a813d2c52030a0c0c3592a76228c13740338066557c038c13d250100ce2ad8851027a194c00d81810066) (q (ReplayFast.packedGroup 6 0x28c3908725060a016414c42a98f92000427c81c884ff019c0dd8001039209fc1a8872b071d09fe00081bb0392090413f428b8a3a205442f421789961004195406780ce1394333808880cf06ec00080670eb20724120823706fa085c13fc27f04020f9213fc40104021c1a10bc24123f60f7a033c1bb000202240e787470482019c28041138676584a082c5a90ffa002207fc5af102a122205bc4dd0375005642984d1002a0ac42b1810510320aa2018c20d028a2ac4093803104e22a3c0f2806189ba4dcc18681ba806308340938aed028a116423384470626000455880b705ba3e34018804501fe0184089877503874dcc0c4c13d052d044e42980830ae103fe293836d0a46147c21c850d06920c1c931860d114a22640e1831d079a42b47b540b78f4a085c3cb405783f2015a03ac82710bd01863868445080600e423c405780b20184106804704a609ac00080a300ea0da41b383030c5e19cc7cf82cf12b6015c04b93b1016e111c161407580b20184106826b0002214c392810f06d90186106885301aa011c42982d50bce2e8403a8001088e028c161895b1432015a02cc083024e046c10680ff00c201641c740e9846e1c9418c4059808e29ac02c872500010186041838f024e0e641cb80830236083407f804700c20004074846913da329a030c1270106046c10680ff0d2a028c08984e300c24a02089c127041a046c8fd8633155a0b0a07fc10104a609ac000838f01fe0da41b38303293a0b3a07fc72506320ccc33992388147108c22587250871020e38580830ebe1d1c07f81010236139427581bb041a3f2c1fc83fd07a2044c051833d192a0b82089c75f0e8e13ac272820d1f9606ec3a98067a3f60004033823703420c0207fc0830ebe083442980830ebe011c07f937323a2035207fc85304fe03fc0c4810f07560c0207fc27f01061d7c429875300021d1c3858b4501fe0fec087811284ff020c3af88530ea600043a3870b067a0da41b3844b04fe2d14181828b0b7109fe3af8465094d073e19e848b06d1068618c840509950626041846509ba06ec1fc874707fa09fc1e884470ea600043af870b041e19c42ae85b90c1612b2089c33d068e0db41808603046e073a07fc1bb1f9613c41fc83fd08ea19bc1e880ff067a0c0413f948b11da08dc45c40ff951a2be41458302814701540518369174e131a051c27f13c6115a041c0130aa2044c044808300ba02ca041c20d0112020c8168c5a810704a43b286cd041a02247e590e10ab210bc29e80830fbe44fc8e48049107a025c051849101fe25540c4882b0e121d8434094c50a41044e009808910a606842aa91d30112068404b8c5b00021c2c223805d04a61574089836906ce0d7c20883028227044c1ae837113d20caa2aec33d068e0db44f483008aab004c1064551802602241e7820c80270bd400982f08a9b0444429415783f230340ab45458f561ee448a453b8a761cac388844a8a7714ec1af432189961314190453b8e26113a283d27514e914063e4809f080a0f92220c35102160b8208ac115088113e6383824108020f92279c98307b513860ae826e894f0cf4263811106be13743ac81bb080a0da201dc03b0c99122e20284c6890f207405e89ed0d8e171439787ed1e9111061af81110679045608a810f06a108c61af836907fe131a0a9c23102a51096af881ba88471c4c386836887fb111423c840508710fe61a3848b080a147a044c42b011206ea1f5c4eb03750f762ae85d287b74cb44ef43d9953a129c44584ab0376401455043cf861e15321e1c0cb1a090f0671581ba87530fbc0dd43a18aba06ea1cfc49b096607021bec4cb065610041ff83010632080c3a6837c872700cc1c7c297027a06f213ec297037a169c13e86fd15c50e2e50684b516f90df6091826e81a31f943ee83df04660c0202ec46f06c601749b98465155a2ebc1378099144a142c06843638092017417a80991eb90d162b09492866b1e5c3c584070f49017640d833508de0bd41a285e30c4e188c1ed805d04de0d8c0a587ca868b206c17a846f01560cd42328aad04de26cc4f086eb175d0cd60098335068a0dce27e853b1f910d1623782f50fb50cd6237845d08da4dcc2c78aad0ade0bd455a430d89a21c5217ec4eb0cca158400d863d29fa1ad435186af137e0fc4aea41d18c7607440dd41b98372271217dc3c316bd0bce553815117310b9e2d687910a11062e1ec8a8510b6477459c818b166a02fc4fd916f037629040cb904515a64b5c59b418b950a216c6a7818a85b331ac858870d12dd02e605c82d3885606ea166c3570a110ae681b81ae850b40140dd427d9f2a06ba108c43b038343ec0dd41af827a00ea0b5c4fb02aa421c28a403b806600ea0a9c7150ea6022202fc9a12cad00ee600805f0382518445483b502a600ec19b918b02d604d4061830d05f60eb20b5c05f0382518401d833709de13dc1da918b0f3a006c09a88292b360c3441d87b115d601844c0814b0c35017e02f815317ce05ac142869307b9017e142868d105204d415c821104e205ac020803b066e300402f82fb035e1edc13e870d0e4a0b6422541af8012439c0ff81ae850b04d415c827102a601045f3816b007606ec19b82131802017c2aa82fb050a2a8425e8db6850b1f0c2d193811ec109f613883690666141c1e6827d050a) (ReplayFast.packedGroup 6 0x344022826f016611bc090802325960522068c6e7008a17dc02f80d9058e09bc068810f0d8e0422087c26f0cf601142fb85f30d4e2c64188876c81a3017c37380450bee1cfc1dd80d1021e048613780b30d4a03da087c6e704de043c353837b006e0052087c04500be1b9c2fb873f0776034406c82c701ee04260ee896481a31b9c2fb805f01b20b1c137941120f6157c3638965015201ac5dc857b0b0e1514828405f84de19ec2f985f70bd6048402f810901a247c45bc814f062a04f40ad810f23c2170c13793ef0c361a62087c5570b76169489a40d184de214c33d86ad03da07843228b9d02220342084c26f00be17dc2f985eb024219ec37381090d5a348407b83b528450426137805f0bee17cc2f581210cf61b9c084885f19aa508a084c26f00be0104429867d0dce043c97b82630211043e11e826f00be17dc020867b0dce178c10d82bb136e043c0a78d20821f214c1608cbd021e3a2a120c67b0be60d9410c423da3e209bc02f80410dce17cc1638f3f062218444eb405f8be617dc2f5805f0d4d042668581091d3908ee137867b0cfa17ac2f180a70b8a163a10dd21d094a1ab210cc5f30bee17ac60188e70185085e5dc9280840f05d4690409f83961014096809e83cb4b3c69041cb8b96090c2e5823f1bb9068656d897516f5062621581bb14d20624122800c831354fc7884107820e101c1ff8c77048a3302083c077048a376c6f78c7b098a337203bcccd08023c5a030c40707fe330411e8c8880ab1e3479240538d420b4a01dcae5070a298a01ace590472379a018d563037500b674684051d29005600a81f900760054029802d054e07c4044874b03c900b600a805305ba00c43a28077005a1e2c0938106805b005402982dd00621d1403b8797007600040308035005a0154200887728e5041e00a805305ba1d1403b879710a62aac10c40778c2a072a018c03b00620222030c3e50476132a029c03b04820224018801500760904044812700720a6c17b8a8f00c2595a01cc039002a00ec13f403980720c4c00a403980a600ec00a80010f2e15e411d84cb00ee0c24083812710a62a3c10c827100020a940168039040e1e92083c0010476005401d879700ee0c24265808906561d6c2248321023207c417b802d04e222c203bc83d09a201dc10b80d387ba06ea03bc0010e1e1344093885300ee06ec26d8c9080ef06843ae818880a70fb4120803b07ca014c000860b07ce0f7c00a80890f4a126c202862d0e1a06eca76852f0bae252c7e1893100ee139c31440778cea079413882a505462d4436c85db0e920e7410d405380760f941ef801500a60c4c1a94053806a0f9c2008053065e04642a6405380a60a3c049810701a621ec439807684ff081c0444241840e00520e5c9f701c2072a0ebc66b037504168b481ba807700540eb824106c60bdc232885300760a7c2208111020611ea01dc105048211940eb885300761e5c088878a8483075cb2b42198206176a0ebc01505ea00ec00a838f0092049c10c830f079e075c30c8a21046711745f14219802a07e400a8009024e00ec1c787b703af000430b82dd0f161c8c3d241d390b212120e7c283086d07260fc80e082bf217c004411585d2214a082c1f9002903d62c2857f0b1a32fa02cc2f510a500ee30f801508de166c7fc803b00b21d5c3a88a4280b3156400a86c715fa2984082892106262d542dd81d680773fe427e859b08de012430f80150a7a0fc400986c714c204144908b30802b00ec02c804908de187c7fc9657164202f440e8099013a028c00a902c81471b1c57e892103a5005601d80590b3611bc275801480f310b40dd40598076313c01d807900b2002405187f701ea02242348a67090e007600e82aa81eb01e402c821881ab1be45bd84a11709028e03c803b12260224579866303761b0c06a405980f2016401d80a301ea022430a81150d8e1b0c23880d51f2a06ea0a9c19715a5045658380f580f203d401d40a380f200ec05180f58676244a051c201011101e602c807926e613b405180e9808e40b405e40a380f20164276803b01121ce405181bb0ece03560e480d10c8a085c200823307c9028e03c805909da00ec044874d22d101e602c803b09a2054c8b081ba80b3214c08a898b007500563a984e7002900ee01d885301aa0164023803b142d016601d88530f92043c13780a3060a112c02c803b0f0a131c1b0809b0f9215bc3ed80012cae2d9c5ab846701ea0f14167805301d2073c04f80790bad03a60fa80a380b200ec137878501361f2442980a3037601cc0e7965716ae119c95d87b30d36293a051c0590cd600c202cc03b022a214a01dc001007601641c785ef0a76057c158406780020d7c383823723f60caa02cc03b00b201749b984d100ce10548c681ba80cf00ec02c805d0112463413f4059942600ec00081bb00b2011c7e580670392105411b84d10e4e085c180405983761f2438382a9080e53bc04f403b807613b426884e509d60164033856323f61bba02cc0491f96138201dc03b00b213a427180e880b300ec1c780a30012079c02c403b80020e3c34a8241058602ac26f84e308ce0024100826f25020a2c01d42c3817a026c158c20104dd09060008047016201143e48a4b0f9e058412083c481d306ec000838f014647ec7e580e9039d028e1378001013e))) (q (ReplayFast.packedGroup 6 0x47ec6f5406780ce1c1c8fd808f048616ca06bc0470e650346b2b8123002a049c870804902ba3362064c5a9019d023e32585b280fb16a494040718b864a22034caa504f603440388b9f00fa2e6c06b8b7f01b22e24034808f10a61b745a9408f80fa2e6c0388b9f01b22e243678aa501ae2dfc250806904e21c1404784e9089e0324068852516c605f4ac5830f1af2588c3b940c981b601f403880d917362e2403482710e0a2a945cf80d716fe03442928b6309421b3c047820f0192214c274844f1e120d6476291fb1bce0c5c59f40c9894245cc45e80c881b701c45cf807d173603645c48069074e2d4a06cc08f0abe035c26780d901be036c7b640df87de039ca3140d9811e133c06c90fb01b715dc96d40d980e201f404784cf01ae036418795a481b319ac04740d7a00a023e55280d71712023c96b81cc81af06ec03e8b9b01a201c45cf806901b2214c06b848081b301f45cd807100d22e7c068907b16fe2bdc06bc91113262c2c5a9407d80e22e7c552957710ba01f2068caa5107a00e4038815b173e55dc03ecb8900fa000c58f407da6e62dfca088853094645cc486890326b245a48ee958080e32a9409e827a80d3170c5528b1f04ca01a4429819915ca2cfc00783410b861c6c10e8175075e462c32e406996a629545cf8aa500d241c4897406984ca2d8c06b816d11ba2d344c781bb200a4dac5bf84091721017e24081ba80a704f401c4041899e06ea015c3550029008e10f8022800f00e41ca814d000d004e06780410026215c096876b0056190c00d80af0152046c10b404190ae00ac02086530f220bd4126825d01c200e48f891e10c22060c690402b8026215c0208003007200ac17a8af1052a1b7a015c03915e2158a009c02b10ae00e46278013001501060678857090a00ac01c82f5189e158a01cc83d008200e4029805f0f9a01a435186af00e21a5c82385f10cce26fa038c4d1008200e4034802b0ca60dfc3be868d107a017c3e682e70bfe033c17e8aa1153e109454d4069807220f402f87cd05ce01042ff80cf05ea134424293632642194c0dd806915e20dfc0e58a9f07962a6a034c003006612143c486430f9a01a41b586832a5a3f0408d893280d30bd43f3817f006612143c4878f0bfe088c8fd87d7134657443b181251102083202fc041019e0bd401c84d1107a01a4242864326c61f9c3be87910f1e1e24329800300e202cc0bf80af0152017cae98763207a191c08d807d17720dd417d405f807220f403480cf00820bd4242800300e202a405787e702fe02cc3c8936321de06ec01986530c861344333952d024a046c16083b91772253c0b7819500be2a6c5488a75153a2a9c19f852880e32b34578826e80d3010401c802b18061342029c041007201a435a802b0ac206ec2ad80cf09a220f4329803300060dfc8498aa714ea2a7c54d950300a62a72034c0db0071017e1ba819b16bd014e205928080730104019803909a201043298b9707061a7201cc039145e054434e403983361a7201bc5fb0615008e3738023006e09bc011867b0dce086c01c820d0576508a01cc05f01c6046c3db94ab250100deb1780708047017c137867d0dce17cc2fb85eb006e00e4011838f01be259446593070d8e2c1c13780f70c8a23ac06a4023807200dc01186e70be6199c3b48311021900e602f86e704de049402986a70d460d5401c405384de17cc2fb85eb00a6239c116801d84de239c23487f7090e0cec00e405380be1b9c08d82c704de00dc2fb8913021100de011826f0cf619f42f985f70bd6008400c850301fa043c0ad8053029e06c401b8fe70b76217c5ed86ed07220c8ca0e403784de19ec0298021003217dc0d8836b0eda053c19b85eb0be603f4087815b0046017c080867d0dce19b41388573077e00dc03480d10b4a17240c0812101b20852090c9eb031503667e188bf03160b5c4e940d184de11c45d584ee80d34684285403784de11c402f86e700d200dc09440a794824ebc542406984de19ec0298021003217dc0d8836b04360aec106935b0a15014e13785eb0bee17cc07e810f00be0e3c00c80250dce029c2bd847101b203441dd81ab0592046c07380690b4a3fe49ad805280d3056c03440d1803200840ac80d0814f140c137867b0cfa029c1dd85c122f5029e137810f0bd617dc2f980fd00be1b9c164811b01ce038c0d580a6821f17cc2fb85eb0d4e268459140fd91ce23ac59140a7871e056cac5812100d3217c06a8f0a804709bc33d86e70be617dc2f58045004600840128503026204cc3b680a701b201a411d8fe7131a239c2dd85750482057a06cc5f704360b245dc83ba80d317dc2f9826f0bd6008c2388b2311ce26340348573014e0084022867b02661db4097850300be19f437380d92342157c06883bb03560b14164811b15e6014ca5587a92215036610c815e81a3038c1ed40a784de19ec3739423076a01c2034c50f1ff1008e022805f0dce17dc2f585e304de036439f80230b7e0ec4b178069016611bc0f684710156029c0bd843c80d3178c2f585f70be61b9c137867b008a017c06c82c70046034407e896500d601a42df80450f3a0a340a440fd84de19ec9fa86c681a316fc13788e711d6029c5ff4023808a09bc33d85f30bee17ac2f180d10d46239c47580a70b8a008c57d84870b5203f432f40d180be) (q (ReplayFast.packedGroup 6 0x9e2b787db04de05e432687a30762081c01340c998060052063c0d710b2007406740a78676004a051c01d2cad027e01c8562813b322c1ff84071911019e72a8e4f08023232016c42b0376019c04e802d193102761ff8407192d019e21580670375001621581bb002a001406c809d0802326c11f8c7a813b30547474005885606ec00a8005013a101c608802c813b304c00a400587fe101400240679d2a326c2008e8e803b00d400e809f04de011c0338125002a300c01a826f001629c430040678146007401a809f04de011c04e80bd00ce028404792f901a9028e42c809f003a00d406386ee813f002c00e80a6813b02ac01a801d0fce03240518989006a007405880ab019203fc53880a30016205423f809f0252303c04e409f802a00d4058801d0156032407f8a710f92137c232809f0375032600e8035001609bc5788aad091218044388c03024a0052051c0b10016140c01a801d015603fc538856f044e091cb0a409d8f5e083200ec09d003a00f425280a30156032422a8815031e037c2818177071216ec94040df815602744c440c981be028a05cc1ff01c1028e00e8125007a02f440e81ff006a002c2e2872f1e921fb432f85d10071007604e801d013625240648454813b0344590401d813a166c01a80a3003a3e1c35a8039017a011c2b1874d0ea602e200ec01d01bf313c070401d818e0e3c051809d006a02f457e8a67008e197c19d808f0c8a00d400e40a3806a005c05580a3189e121c063865e81473e1c009409d806a037c2378ff90092187c59080bd103a027404c902d09d6028a06fc66b006a10ac23484eb16322bf406f8c4f1469037e215811b00163e5406f846909d62bf45338c4f09d600d48e4800b1f2a00e400e865e81bf093c94040d99bc608fc74a40c986762194b0a40c7867600e2030c1890029003600a81f7085606ec64582390019015679184051e2900d60fc803505ea015401a82eb14ee0bd400591491f1a0a54b2b80490ebe11ca02ac0e12cad00d601a80550392051201ac03500aa01840fc878a80cb07f43c5403580aa07240fc805500ca0184064838f0626031c00a80d9157200d40638015250207ac0d68c028193216402a80610016261c01c8313034d015602a82e90455029e04d88150191015616e806500c20bdc1c7812722922b34053805501be07ac7c081ad0a0d037e36986d121d22e2a053c00b108e4524578848880f7424c053406580ca0bdc06f807a81d329dc2de81bf09261254379853702f1037e53b8119024e198203dc06505ee002c093807b087602c40b280e080f707e403282f7024e048c00a80610016336403d89f7030e18743e3884b0a1101ee093811900f6125c24a85430b1656aa032c06501b30ba4b2b406581a210ec03284c9099a0724150829d053e126429b80d907ee348206cc4cd099216f40058017102a54c404880c988fe1ec4244409182563482032c43b01b20722030c0610376019442984c109520244064937305ee2e1c2fe829681b30a8414f84948193024403081bb00ca214c25484c1097e002c5ca86b506c63d945c2409180c206ec0328853012201840dd806510a612a425a84c1071655dc5bb406580ca0bd4030849b071e2c1c047406d802a01b406484011bb608e472740c999c60052036cc1f002901960308065015601b40e480ff1436032417a81bb0936048c08c80b1002a4f4408388a90c4608ca064c0650156072457880fe80db0194055806d03fa0382036c00b01fe20543d7847e80cb1aec06882f500c2126c005806501ea248408c85d103b222a2032c06505ea018424d9523115254c421d85370232124a032c58b0b02161c17a80610936002c03281f901c225241249307160e22a2032c5810b0e002c7a4406180c20724030806501b2022c068849b001629dc24683d5019214b408c81f1015601b2064c06101b2126c0058a77091a0f5403282f504fa022c00a80c901a2089c0558283299503262dd85bd01910366174806481a306cc0db80e0819301f41bf8b3709562cea03eca9d09562a82032c0610936019417b8f7305262c1c3bf829680cb0d8c33493d7085610fc5ce40618936002c86680cf00163e5417a838f15fe0352005c5770b5e16a4032849b0192002c17a838f01aa023c85083ef023a532a005c07d0b5e019400585ad21c2034403080c901b2036e04581ba81b316bc2d4806507f6023c05040618936005421581bb23f601844e740d1819216bc00580650406126c0744091897e12d45bd407d989e002e032849b0b5216bc2bb8091001609bcb2b8b83025201f4050c0130379002e0488065093616a401c85af0ffa002c3c1865f2cae2e0c1c7915301a9024603285a90b5e15dc06782f5071e035404781192141023e0dd93a709662dea03ec0d5143203941cf81a080cb16a42d685af0af6595c03e863b0122019403382f502465244068838f0a6a150c34a842903a23c42032c07d012216a401c85ad0b5e1ff47fc8f150596023c0e881a700ca07f40fd40918b5e595c2d485ad0af60514092811b031a2c9410980a10ffa0244127914881233fe400a80390122197c0e88201231d028600a85a90b5e02843fc80d923f60a040b0827881b300543e484c302c204d419284d4814300e437791fb04e9023e047965723f6452417480a0811f0b2c79485df048a) (ReplayFast.packedGroup 6 0x2a220a4c00b152d05160958740826b002c363413180162382096c00b156504ae00586be82430fec27b411f87f60f8208ec42f0375045e21381ba821f106c0dd410d883a06ea084c3d30375041626f81ba81ff134c0dd40fd882e06ea07dc40f037503de33281ba81eb10640dd4081810206ea076c5590375037e1f981ba81b30fc40dd40d78ac206ea065c49d04d1031e1fa93f8818b0874196405580aa332a05cc379052d02d60a8813506ea1522043c1bb09d2214a031c691094210d42d087c105d9014e02f805320221ac2013c4e70375005e36b95188027005c0098027052e018c043803880c7004c01c8017004e0a5cabb9373107a291452b8a4b149a017ca8b810480bf1efc3e08069001616c2029c4a322e5009e0298013802e017c03188530ae2009c02f801326f606ba009c05f002e004c05a8063a8220e3a02fc013004e005c1c982f28027005c40b829700be018c0098068811f17e408f893280bf017c00b8817052e55dc0438a4c80bf005c40b8297004e017c522821326e6292c36e874280bf005c40b8297004e054402f8b4f010f068c3a1405f8dae005c40b82970f320e9c41189931222018c03480131f0e412c02f885280c7009c00b8817052e1f6440b815101e2194a013c01704e24a0409e855f052e21749b9957723ba41442d48069004e065c56a8ae700c62b6c56e8adf01721e643e09529212a13ec2a7892b03760a244294027a502157c00b813d052e217482885a900d24774abb9373148a28e452b8a4b149a293c1d281670f8258e200bc017027a031c0478087004e031456f8a3915ce13ec2a781550b6e1e64585898f13221944295851507d2032c23581a301ab41ec42940cb931e194428a83c90abe068c335966910a503160138087002e04f405c8271077a023c06a81bb032e295c58589950696061406280c1019615dc7b68a4c81ab021c00b80c7011e065c2af813d149e295c5bc8fbb0676292c2418068818f023c0438017004e169406381bb027a03540cb8a571616264c4888b792b1657d41ad40d5827a170c38589a907ae30b403440cf8706145a063c0c7200a005a063c017018e155c2d28f950acd031e00b85a5010e009c13883bd0172031638592db1f2a07ac38280fb018a340205cc3a7074a2b9a047c08f002d021e00b8087011f04f40a14087802e021c045c33b00d1021e04388530346005c3ec85c3027a03c45204087802e04f400b80871f2a16a4034916f107a4dac83d92d70b86009c0788b3700d203c4b3786390f322cd43e086912209021e00b907b25ae170c01381bb035e050c19d8069010e18e41d392030f822d3452540878286005c2e1806901e22cda00bc039004e4a0400b82f31616264c4b5898f0ca20e9c3688799010e022c31d808f03b618ec0dd8151007204d4380800f070601a43e68eb5171a485c28c86db1e9d022e9408017004e0bcc01c8b0b131e229c045885302a213fa045c2f3011601a42ea80b28117002c05940878ca2240c1798151019e022c52880870c761b8c26f89f10f0d021e57f8b85011619ac01c85a10942436c1f4956307923dd200bc0cf002e597c034928102a209c405c8b85035e00e438586e30c760dbc5af83b30569005e940815114a202e45c286d3035e2e3400b849b09be18ec045866b010e558c1f48f57121a1944307877d0746052c4258582810f16741e48515123e241c7ba401784e2009c940815101722e14369801714a22e3409f854f0b6a06bc045866b29962bcc0f4854307d210c41e4851502d6246446d890b010e052c09c80c705f20cc4996900b01822d7c97883430c76028c03440c78e1634ac6978d290e4656546964087835e022c0dc8961039d005e0a88a51171a02e45c281af0ac206e400b8019010e532c1f4866b15e654941e4863b01aa14549a08f5681732bfc0d740a7870a0052051c00b03dd009e01380a306763002051c02702a23004034870b027a056c0788b2a806b136c0dd402795aa065c522401f8366013c313837321c23f2c8fa87910a32009c5e1859901461e442ac8035003e0892051c00b1242028a01ac00b0afe09ac2444027a1c2013c31391f504021e4415681b307ae1464b2f8fcb004e002c3008255006a170429f853d0b0216f43bc94b70d0613d409992a512c900d6005804f0c4e47d487087910c0208040d9844d1f9615640138035081e007c80c40a391ce1222048c5ef000100d6005855903661f7c8de856c804f010c00581ff004e00d404883e0806b009c0ff8043001600d400d800b00fe04944b2811705bd02460458035840a1ae2013d4e70826010c00586bd23ea07143c885591986006c00586bd0d56022c143896d1769007e4b693a8803b273c0008369046e0c62005c00b003a314400580b90145002e00f8859018e00d4005802708fe09bc04d8814804f007c00e800b12be595a00fc0c7003a00d40058039003e197c396827501da595c22f81e4803f031c053801d006a002c064802701ae595c06880e10d7611a4237845f2292001404880d90b8e493400f40d98cb625c2048c0c7004e0074064965701c21f342c385810121035e00e86a92cad009e06487cd018e007401a800b0fb609bc2b780270d12081c2c74027818e00d4137809b0ade1f6c064800b0c021f34053801d02f2009c1378d21041a05d41d78a1d0321)))) (q (q (ReplayFast.packedGroup 6 0x241c781ff00ad00261e380b3078e05bc00f806901a2013c31383c914ca036c095800901ee09ac3b54009807201a41c7800906ee031405c907d096e057490c8e9d1cba0bfc796412b8072126c0c280ff071e02b406280b90026154c90486912572058200fc011003d045e3b980ca8227196406540f180b20e3a073ce9f06d21f8475140e18ebe0e3a033c06705a50276013838e80cf0274033400f801e094206ac00f07b101f6007807c81a3003c54240cf801e1482063c00f218103160078aa0817f003c54540b9801e2a6a05ac00f153d02b60078a2a814f003c55340a3801e29d2042c00f14c501b63ca83710e32113a031c1cd05a50096034815104ed0046036800f00c61e3c00885990f22028c0428a85004a04ac005814901a2196c0a589f303aa0ee417182b701990216012800b04a501c6289814a80db2164005819c804b0094031c19b078e04ac0e94025804a038400885990f62002c0e386250256006c0a280d10cb61e7c0568c2f019a1b14b0a40258336157c1e34011802205242d786d480231ec40084013801e2a72008c01b0022053c347400f834a004c0658085001e4dcc2e180b901860dd400780bf0335004e042800f00da0094042800f26e601c42e180130fb207840d280f11612018c5204025810a04f4042800f26e6170c05c802503620e0c0364025810a003c012806d80d221640a44025810a170c007937301720e0c1c78143148205ac042800f26e60e3c01285c301720e0c59c8a4102861f6431c855f0a9e13ec3e0807101aa58b438183af00da072c3ea9631095e0304536891912d2183c28a87e107921cd43238b2b169a24ac01a83e9022d0096042800f26e6170c012806903c204f40788a4103460352031c1d102d50096042801b02b1003e0428063003605640318069004a029c007838f03c202142e1813d00da03c40798b40801f01a404280630b4a155c3298383001e4142053cb3500d206fc0e78084804b033c05a80852aee018c2d2855700e2006c08980c3043a054c8d38171004a05dc053817514ca4a7c0999253018a14cc0738589018d05d604287931869029e03180850aae16948d38071014e09ba0b8c08500c616942ab91bb028e092c94f4153810a55dc03181710226030c52085a50aae16ec9c5817502a505c60678085039e01a2067c0852aee078403480cf036102d6042806300820c3a031c085016a0e3c0b887d903c2079459a81a51682018c59b855f148207a402080bf010a170c0d7816b832e05aa0f4c1e5016a0e3c0b887d903c22cd40d28b391682018c59b869114820af40a58013161202140d184b3079644e40be80e71aee35bc21984950c3e4862089c1e10225079605a81710fb2078406780848227145c042400f810a170c41e8855001d02d60428743010a000c05a4071810a01c4394811280e3002c038808526e6145c0f0c26101090776065821d04dd076e057811e82e305c403441d9aaee0e3a0d7c5cd0aee039424985432c89044e0388085022606ba06ac0d501090536065814d00d107461d786c8834b04f4042417186760212071c3870fc502d600981a3147d029e9298182810b0d3c0d281a3032e2b840e280b500d2021405389c50a1602bc0b840858346065c57081c501c602140cb8ae1016a07144e2906902e356fc2cb40b5832e2b840e2814d019602d40cb8ae120d60712038c00b186d01b6526819715ba068c09e8b8b00e20e3c03680e3067641a45a58b890196218406a8b7680e307443a18b8502e201c456e41d1834629320e7c13d0b860e0c00180b880db004c58b400d801a01b416940d981b204720e6c4c100a9072e5a086cf166d025628280948393118c53240cd819a1d8c1c740eb8de203aa076c11d05a6083407690e0838b2c6c0098aa0837f2a6c0098b14837b0e1455041bb81ca04a20dcc61f022d06c654280131611027e3a69373013d06b604d9252807f04cc01f417f82fe0e3a0d5c77b034f1d941c7414181ee0e3a09fc3a1006a1732069c43b0315032e0658b5f0356291a021c043023d032e065813d16ca291c0698b5d035a2cb40a0813f160e021c0c0817d16b20b645ad413f80d20234061965a81a706b409e80cb136a056403481a716c9032e0d6838f2aee2d6c9b98b59148e01640bc8a9103622d7409f885d0196034a0d8c38f02f20c3a0d7c135000106b652381a31521005e8d480168007217400141ab834a2a420d3c30f02fa06045ad80f316b106860c282d28337002c059419981ca0f6a0cac743071d064606b83a90239062e1d48492820304044344121820204820c4c1011eb9061e08084f4825304a44294105820a214a07fc0ff10a506161f5885281b7036c42940818102214a059c0b310a5060e1728852816302c4429418189c6214a0bfc4d910a505f626b88528237046c4294127824e214a08cc11910a505e627688528247048c4294125824a214a042c08510a5039e073885281c7038c429416f85de214a03fc07f10a5037606e885281cb039442940a98152214a057c0af10a502ae055885282db167c865416b8fb230b20b3c0390de9005e1d380168077002c01d416585020052068c0d104bd05862c98ca282bf06dc2fa40f18fb203c20aeccb904a90046005801082b7006412341598c7a0f5a015c00b005505460058354829f002c3b8414d8016) (q (ReplayFast.packedGroup 6 0x3fa2032c70b29590186385932680bb1c2c22d405b8e164c6a02cc70b263d013683480ca808f1c2c8fe403b8a96032a015cb01071d0076385885e802b04f40534005800a2afc015400588d200ec00281ed008e01340c4801502ca025c00e810304d9013e01c937304c1013601d8abf03fe07b201dc20500550076232800505aa08d4121838f1ca24dcc05b8039080a1bbc3ac801c804f0f1c002c0b3000a0494015401981b60b4a006c6372b290016006801901ee006401d800d0166002c0348005071e1a4c02d80271d2e04b4108804c804f02cc00c8285071e002c0068027025a0092026c05b003e3a6200cc03b001a02cc00280190cce0e3c02d815106bd006601d800d015602cc058801926e6017402681290406027c3f38efb042d013605984a500550066059800b00d20e3c25e8019094a005412b81bc803302cc01d800d000a04a41c784bd0032071418784208077003405980ab0162001402c811902460e3c00a80c90036063c01d804d01aa034c21d8493097a14c49b681c4809b028c02693d10026007c370404d88ee04b40324019871e12f406a81c527a204b4831400d816602ac05880050032013402781190246019c0fc8015001a0b748a4810700c1019e00a800b00d2032400d818f0076028c1c7869308da11bc0fc833513c203a400980d50785013e059804d071e002c027846f0049013e00280b3009a0e3c02d8019009e08c202dc2d10145013e0a880b2809b02ac059800500b20174026804f094a02cc02c805d000a02ac026804f26e602c402d8c030036099a02dc07f25024cb401781b50c6626b2027c015005a08d4033404da29211dc3b240198166006402e80db03410066059800b00d200141c780db002a0b4c051846d02120b4405a80190232034c09f80d5003e0e6c0de4019871e002c03480a305a20b4c23786931d2e064406a4005822a02cc0269373016202ac00287e70a160062002cc4f0009006606484a500fe013a002c0ab016201349b980390166017400c80f9000a1cec2528b110a161154941804f89e64a02026c0b302a200641c78091016604c400580b108e2562c01c804d10be56fc940404d85320afc39882ca804f031425e821100f90066059820b0055005e3d08769071d001e00c804d000e005c04382e301e5006600380f5002e00d4013808700320cec00b404d800e03d400b8027071e01340438041006a0cec1c7808300d1013641e8ffd0119007e05186d3002500662dd80491ff2494c04c85a52715005e1e3800701fe0614087810d001205bc1068017003209bc20f87b10199006600b8623000e0414004810d030a05bc087820d00923fcc8e48019243219e431f8654803305bc003810d0012043c1068105002e3f6c02493b104b61ec43118ff309fa472401c80fb01ea034430889470032510c09b802303be016a00cc25b015200e400c801f0b5600868078947004246c200fc0c7076e392c7458d031e1a024c3b740198f4e245200bc007021a0024087816f041a472407a80d100924ec4054801725024cb40a340178092186c00b826f1ff2330c2bd8216802f17744a89280800f03b400480070092030c137812b024d001e026801700121194003862314ca00644a3804e800f005c00f8007009a00243e58359250201240af401f8092007a027c16701a1007e00381b701da013400b804f005e007c0c780dd01de0482027d28102be0d6409c401f802e4a02003c007003203b400b801f02b64a0200fc22f0bc6007a003c049036e03b402680170012030c017800708ca013c0ed8a6521064ec4092855b0bc61794311820d045e330c03582b30aee0c5424c87cb24d1001e0708009002e01340768007036e00bc0bd89830522047a003c75f000e034208fc16f02020484077930a81c303b40268017001203440ab800701c2005c385816f05c60404090822f08c21a1c81940078072001c7b5861081db02a400b83c6809b1194076804d002e047c08080a8823f047c05440ed809a030c00b846501da03cc178810081db01342328a650bc2420c06180ed001205bc1378125043a08345e081e281db0134076812b88ca494a08fc0c305e203ce0048465009d03b602680c3002e002423281270afa049453287e704de08342f1822f055e4d1c1f1802e8187187c0e4403781461b4405340178676005c1c782f1002e0e3c0bc93730012013c3598036809f09bc02481ac802f030c027818109920b8c09e8013011a028c0538017017d023609e808c809f0124061816f00d202e4348800914ca187c31180c3009e08140568073199e31f406cc32501a1030e034800908ca00dc30f826f0092026c08f925302fa04f402b404f80d2119405c8691009e0002036c0730159013e30f803780922992004c627009e00dc004801f88ca2992004c0370012007c01a80270082438409e806c810702e400992f3014501b61c7806900af029c05c80f3002500de1e78008806701b43ca87310e3e10e2004c0090402079c0fc804f0c4e0d1401981ff003e09ac0d586cd078e02cc0548a6501da064406c80df00ae0e3c42f8091105600dc06140578072214406740338c4e126c0ff80090072007c03481b303ce080494080570066020c0618229015a031405f80a70146154c2ca87c1074e41b202bc009003e013c42f8057018618c41d9815e80af) (ReplayFast.packedGroup 6 0x3140558021012e0044054811b1772009a019c021002a00cc0448353007e0c7c1d6403380560884192803b1bd6000c6f34031812e001c30f80c1006600b61928de6804701a400a8781012e005c09e80b500ae4b2c0248007009e00c2010c061012e00ac03286150bee19fc33c80590192008c3db89b1014600dc7578e6904e607d470f4015803a00540158021127200b424d808f007a01f406d803103ae0b4a016c02b00d2031437480ac802b007401580590d1a005c00a808f120a00b479787b7008100b6346808f120a025c003802c8083005c74d8f21017a3cac060861f005b4b2c05a4015805a075c034859f0056032404b825b00b21a3400b80230172187c028849b0082004c21a80e30f820052028c2d30186036c0f9803d1c2a37a472d8d09145a3c4a016c1d70742025c12d805900c2005c051802d013203041d48041037100b6052944b03c601ac02a80d480430164064809704b6229c481868d00d2005c010801d02da0274016849b011e0f2406d82d300ca1b9c011867d01e62c5c0fa80a4805b167c2294021803a00f405d816c802f008400b802b0f6201a40688c2f00b20144016800080ab001c08e4051803a02ec6fb83231b05008601480210f26052a014c0970049008601087b1002e01c401587b302de08141718063002204f403f8aae804301c400b802b0f661ec401080b902de08141718063002204f4034801d006e02ec79d4021a9be14443d887b5002e01c401587b302de081403190510021005e01587b30f6200a404b861d00b60304a1380b927de005c003805101a2313c01180210a22011402a40218f4e1ecc3d887b50c224a7c80785470042083409280d301f90156a14806680a303bc612402980561ec4014804380d2034401680011bee0c8c18b8d83159e3b32014c02b0f661ec40ff802900d200940688009005a3c6c6c18cd11e6a079c70d90930c5e0252016c0bb003900a63f581ff0f621ecc066801b0f4e1ed4038804b005250a40a3814b025e14440b4892900f23e4c0654029805a00a41698081014201da008c0d3002100ae046803880530154169401980ba020403980b300563274088808100e602cc0158c9d00323a4404180091b5e126c07686470052083402885908057020400c807301663a4424d809b0056010c047830f01d5026e0598081003201cc748804901b6026c07a40b3849a020e039801900be020c16e809b1e3201240594083803202040398e910092026c05940198936191c1e483ff05a6039412683ff00ba191c1e4849b05a6020403980190216030c677401987fe126c32383c90031017604b825a8063187c02e80c1038100460638007075200c2001c01100050036006800280eb01d4001400580060014041401f803e000a01bc03700050236046800280af001402b800281a7001406980028197000c00280ca806700cc00140c78006001406340f5800a494a012c0250005010e002804281230244001406380c6000a079c39f0005003e002800e80fb01f400140f18c82000a05bc003000a02da055c003000a02aa077c93f0005026604c8002812f001404b800281db096400140eb800a2dea074c62b000503960028b8281c357cc001407f80fe000a06fc9990005019e001800500cd01960028065000503768eb800280c3000c0028060819f21ac001405d80ba000a02dc00500b6000a064c003000a1d5202cc00500b2000a061c0052439030600180052491011e0018005008d02f638c800281771a4400140b9800a408c00140b3800a02f2050c72b000502762508002811f12cc00140818e62000a039c7230005017e38b8002809b12dc001403d8976000a01ac735000500ae25e8002803b001405c4003800a000c00e83930172029c015803d002602fc01a805f013a0134042910911690136002802b006a027400e80b90726029c001803d002602fc36e80a3011e02b4039804d018211f4040408f800a00ac01a809d007a004c05c8393014e02fc00188dd13262444824801d020602ec040c0c30169014e3e287c1029900f60ec80348057007401583c6806b0f1c00e4003807204f400280a7017200e40ec8013003a000c0518053017d009e2e19280803b06549408005032a03140568553007202fc05c801d093605fc08d91d9002624dc47e80270726029a013c00501724c6446e80dc803b00140ca80c5015a154c01c801b017203c400e80810026039401a8027265a00f4064808e810320dc49d88ff1272240c49b890b0962164c21a80b321da114406086cd0d1a04a420681aa803b00140ca80c5015a154c05c8593007203c40408013003a10d49898939120611443468005007202841c98141019e1b340d340818036039401a818b265a00f4040844281bb013405140b386724122027c0052afd00d6078817f03750076002801c804f0394059401d8172127c009401190560072002c0270b4e562c002813d038600d426485c3002201a402780ad002618e43e08b4d017d035606f8078800b00140ce400d8e16003203ac70b00e9017e02f838e81a71c2c08040cb8e1649a2001c003071d0326075838e818f1c2c0c3405380a60e3a061d667071d02de38582da81670ae41c740b18a16032a055c70b0bd1027e3b680ca81331c2caca40978e1604d2049d51b0195021e34280ca80ff1c2c58640678e16))) (q (ReplayFast.packedGroup 5 0x1400480a6801f000c00280a70a82003c008848f1052001405388310002001442580a68023000c0078005014e150c1fa801b032606342bd858d00121bcc41582cd0001003e00e800f07d203140268013002210d4842400f803a031401c800e8023007400983e90a8603140268039000a029c0c983b5003e3d5c007c90b126e03742a980ac801343a4000400380064a02002c0050159001e08e800700f10016000833b250200740018039018a01342a991d9126e23f400480a300a600140748012801303140708c00800b00e404988dd1801000e04587d90003034400187b7002200ac0348017003a02ec0008f3d064a08046fb400380220094001800f002201a400b8007002a00ec00b80690022000c0078007002a002404880e7014237b406c8f328007000c0078011005601a400b80290012001c002826f0122006407887e101b23792002c20502de0b8c00e8033000a02ec662806d0781000e1e38002802b0dc437d8f208007003c008802b00d2005c06880250012001c0b780910356010c11080750092000c00e80c5010e02ec02684b91aed003e00a8021016a008c00e80172596031400880690176000400d802b1e9602b45e090a70442012c017819f025e04cc04280b1022606640074023802e00840114015802201a400e80bb0002006c0158017004202d427e92cb018a01342ad8f4b015a02fc6328025044204ec5e090a702aa06a42b9819f02c605bc00a808500de08340578983236100860088069003a02ec00b8505004e14140a580ad0412034200ac18303b9004600a8069004e007400880b70cf6025c00480470366016c0348017259603147a5804b01a200845e080ad1e86027c2a980de8043025c0088009008e005402d80690f0200c2008c0110042005402d802d0a1a034429c831f1e860f32016c0150042004402d80d10a720c9418d8f431b79009e05a878101a100460688011017a005402d8069002e1e04016861f00ba009a018c017006d00b603480150f02004402f80bd00b6005c05c867f005a009e0118027006200de11080b50ab63d2c01b8c648063025c0b78360804f1e04011832506520c7c0188f43004e0f12018c09702de0e02016c01500b6025c003802d06a60c9c18d8d1b1e8636ea016c32506520c7c1c68f430759004600a8097002200c4003861f0182034401e802d089d00f604b803b82de00ce01e801c8063005c0348015006203443c0802280630044013c09702dd004604b825b0021008e05a92cb078d0046068802300d200543c08021002e007405a80c50ab60134018851b18ca15ec0198027002100de7a18116804f0f1c0924011808a) (q (ReplayFast.packedGroup 2 0xc00280a70d1a41ac87480a3003e0034067834d01ae036c0034009800a029c00480c50072004481f80008023007402680ad0aa6476449e896b000a029c3ce86f70de61b3400d882b0022035c00083570cee1ef434686470069004600e804d015a154c8ec89390ca2001405380012cbe02d403d8c328013) (ReplayFast.packedGroup 1 0x280a7027a000406280390006001c00e804d000a029c425965f090a03443be909302e5001e00e800b0012004c00780c50072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39071 : (runProg 6 (evenMask 217) (s39071,get4 s39071 0) p39071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h92 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3200,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z4849 u32 32) u96 96),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1850,Z6402,Z1850,Z1850⟩,⟨Z2522,Z7503,Z2522,Z2522⟩⟩,⟨⟨Z174,Z3417,Z174,Z174⟩,⟨Z1156,(R Z5111 u78 78),Z1156,Z1156⟩,⟨Z2021,Z6800,Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z7656,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z3671,Z353,Z353⟩,⟨Z1275,(R (R Z5468 u32 32) u96 96),Z1275,Z1275⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7149,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2835,Z7796,Z2835,Z2835⟩⟩,⟨⟨Z724,Z3875,Z724,Z724⟩,⟨Z1537,(R (R Z5767 u32 32) u96 96),Z1537,Z1537⟩,⟨(R u109 Z2321 109),Z7288,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3235,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z4884,Z1076,Z1076⟩,⟨Z1879,Z6480,Z1879,Z1879⟩,⟨(R u113 Z2555 113),Z7567,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1178,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1178,Z1178⟩,⟨Z2052,Z6830,Z2052,Z2052⟩,⟨Z2760,Z7679,Z2760,Z2760⟩⟩,⟨⟨Z389,Z3713,Z389,Z389⟩,⟨Z1317,(R (R Z5550 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u43 Z2212 43),Z7200,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2851,Z7835,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R Z4084 u32 32) u76 76) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1587,Z5789,Z1587,Z1587⟩,⟨(R u45 Z2338 45),Z7422,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3267,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R (R (R Z4981 u32 32) u76 76) u90 90) u96 96),Z1108,Z1108⟩,⟨(R u109 Z1930 109),Z6584,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z7602,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3546,Z300,Z300⟩,⟨Z1194,(R Z5183 u78 78),Z1194,Z1194⟩,⟨Z2068,Z6865,Z2068,Z2068⟩,⟨Z2781,Z7713,Z2781,Z2781⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨Z1477,(R (R (R Z5616 u32 32) u90 90) u96 96),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z7231,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2871⟩,⟨⟨(R Z906 u20 20),(R (R Z4568 u32 32) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6006,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7442,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1135 70),(R Z5049 u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1980,Z6708,Z1980,Z1980⟩,⟨(R u124 Z2668 124),Z7627,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z333,Z3595,Z333,Z333⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z5272 u32 32) u96 96),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2089,Z7081,Z2089,Z2089⟩,⟨Z2815,Z7779,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z576 16),Z3820,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,(R (R Z5713 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7259,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z2887⟩,⟨⟨Z981,(R (R Z4756 u78 78) u91 91),Z981,Z981⟩,⟨Z1779,Z6302,Z1779,Z1779⟩,⟨(R u113 Z2506 113),Z7473,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3204,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),(R (R Z4862 u32 32) u96 96),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1858,Z6416,Z1858,Z1858⟩,⟨(R u49 Z2526 49),Z7533,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3437,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1160,(R (R Z5123 u78 78) u90 90),Z1160,Z1160⟩,⟨Z2029,Z6811,Z2029,Z2029⟩,⟨(R u113 Z2726 113),Z7663,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3677,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1280,(R (R (R Z5511 u32 32) u90 90) u96 96),Z1280,Z1280⟩,⟨Z2176,Z7161,Z2176,Z2176⟩,⟨Z2839,Z7805,Z2839,Z2839⟩⟩,⟨⟨Z764,Z3879,Z764,Z764⟩,⟨(R Z1541 u32 32),(R (R Z5772 u32 32) u96 96),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u109 Z2325 109),Z7402,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z2973 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3241,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1090,Z1090⟩,⟨Z1885,Z6498,Z1885,Z1885⟩,⟨Z2574,Z7573,Z2574,Z2574⟩⟩,⟨⟨(R u70 Z276 70),Z3503,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1182,(R Z5157 u78 78),Z1182,Z1182⟩,⟨Z2056,Z6850,Z2056,Z2056⟩,⟨Z2768,Z7683,Z2768,Z2768⟩⟩,⟨⟨(R Z404 u80 80),Z3719,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,Z5576,Z1327,Z1327⟩,⟨(R u43 Z2224 43),Z7209,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2855,Z7839,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4214 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1591,Z5798,Z1591,Z1591⟩,⟨(R u109 Z2358 109),Z7427,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3290 u32 32) u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1122,(R (R (R Z5012 u32 32) u76 76) u96 96),Z1122,Z1122⟩,⟨Z1955,Z6588,Z1955,Z1955⟩,⟨(R (R Z2650 u20 20) u60 60),Z7608,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z310,Z3553,Z310,Z310⟩,⟨Z1198,(R Z5189 u78 78),Z1198,Z1198⟩,⟨Z2077,Z6872,Z2077,Z2077⟩,⟨Z2785,Z7722,Z2785,Z2785⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3774,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1494,(R (R (R Z5664 u32 32) u91 91) u96 96),Z1494,Z1494⟩,⟨Z2242,Z7236,Z2242,Z2242⟩,Z2875⟩,⟨⟨(R u84 Z922 84),(R (R Z4572 u32 32) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1731,Z6146,Z1731,Z1731⟩,⟨Z2475,Z7455,Z2475,Z2475⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R Z5069 u78 78),Z1139,Z1139⟩,⟨(R u70 Z1985 70),Z6752,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u84 Z2673 84),Z7631,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z340,Z3606,Z340,Z340⟩,⟨(R u84 Z1233 84),Z5305,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2093,Z7098,Z2093,Z2093⟩,⟨Z2819,Z7783,Z2819,Z2819⟩⟩,⟨⟨(R u45 Z625 45),Z3826,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1515,(R (R Z5753 u32 32) u96 96),Z1515,Z1515⟩,⟨(R u45 Z2307 45),Z7263,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2891⟩,⟨⟨(R u84 Z1018 84),(R Z4760 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1784,Z6314,Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z7477,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3208,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R (R Z4867 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1866,Z6434,Z1866,Z1866⟩,⟨(R u49 Z2531 49),Z7537,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3458,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1165,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1165,Z1165⟩,⟨Z2043,Z6815,Z2043,Z2043⟩,⟨Z2748,Z7669,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z371 16),Z3684,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5532 u32 32) u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2200,Z7190,Z2200,Z2200⟩,⟨Z2843,Z7819,Z2843,Z2843⟩⟩,⟨⟨(R Z774 u80 80),Z3883,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1567 u90 90) u96 96),(R (R Z5777 u32 32) u96 96),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u45 Z2330 45),Z7414,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z2984 124)⟩⟩,⟨⟨⟨Z35,Z3258,Z35,Z35⟩,⟨Z1095,(R (R Z4914 u76 76) u78 78),Z1095,Z1095⟩,⟨Z1889,Z6520,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7577,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3519,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1186,(R Z5168 u78 78),Z1186,Z1186⟩,⟨Z2060,Z6854,Z2060,Z2060⟩,⟨Z2772,Z7687,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z437 65),Z3737,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1378,(R Z5604 u90 90),Z1378,Z1378⟩,⟨(R u107 Z2228 107),Z7214,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2859,Z7843,Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4430 u32 32) u90 90) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1613,Z5828,Z1613,Z1613⟩,⟨(R Z2381 u78 78),Z7431,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨⟨Z88,(R u124 Z3295 124),Z88,Z88⟩,⟨Z1126,(R (R (R Z5016 u32 32) u76 76) u96 96),Z1126,Z1126⟩,⟨(R Z1967 u6 6),Z6597,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7614,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z323,Z3569,Z323,Z323⟩,⟨Z1205,(R (R Z5225 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2081,Z6880,Z2081,Z2081⟩,⟨Z2796,Z7769,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z3799,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1498,(R (R (R Z5668 u32 32) u91 91) u96 96),Z1498,Z1498⟩,⟨(R u43 Z2247 43),Z7241,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2879⟩,⟨⟨Z954,(R (R Z4584 u32 32) u96 96),Z954,Z954⟩,⟨Z1756,Z6188,Z1756,Z1756⟩,⟨(R Z2485 u80 80),Z7459,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z156,Z3352,Z156,Z156⟩,⟨Z1148,(R Z5094 u78 78),Z1148,Z1148⟩,⟨(R u70 Z1989 70),Z6780,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u49 Z2686 49),Z7637,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z345,Z3632,Z345,Z345⟩,⟨(R u84 Z1240 84),(R (R (R Z5433 u32 32) u90 90) u96 96),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2097,Z7119,Z2097,Z2097⟩,⟨Z2823,Z7787,Z2823,Z2823⟩⟩,⟨⟨(R u109 Z657 109),Z3845,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,(R (R Z5757 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z7273,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z1022 84),(R Z4766 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1818 107),Z6336,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z7482,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z4872,Z1067,Z1067⟩,⟨Z1874,Z6458,Z1874,Z1874⟩,⟨(R u113 Z2551 113),Z7561,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3489,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1172,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1172,Z1172⟩,⟨Z2048,Z6823,Z2048,Z2048⟩,⟨Z2755,Z7675,Z2755,Z2755⟩⟩,⟨⟨(R u70 Z382 70),Z3707,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1313,(R (R Z5545 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2204,Z7195,Z2204,Z2204⟩,⟨Z2847,Z7827,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z779 16),Z3889,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1583,(R (R Z5782 u32 32) u96 96),Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z7418,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3262,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1100,(R (R (R Z4927 u32 32) u76 76) u96 96),Z1100,Z1100⟩,⟨(R u45 Z1904 45),Z6580,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),Z7598,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3525,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1190,(R Z5174 u78 78),Z1190,Z1190⟩,⟨Z2064,Z6858,Z2064,Z2064⟩,⟨Z2776,Z7700,Z2776,Z2776⟩⟩,⟨⟨Z455,Z3759,Z455,Z455⟩,⟨Z1467,(R (R (R Z5611 u32 32) u90 90) u96 96),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z7223,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2867,Z7848,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4556 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1620 u91 91) u96 96),Z5843,(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7436,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3302 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1130,(R Z5028 u76 76),Z1130,Z1130⟩,⟨(R u70 Z1973 70),Z6658,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u124 Z2662 124),Z7620,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z329,Z3578,Z329,Z329⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R Z5268 u32 32) u96 96),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2085,Z7069,Z2085,Z2085⟩,⟨Z2809,Z7775,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z551 107),Z3813,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R (R Z5709 u32 32) u96 96),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z7246,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2883⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4741 u32 32) u76 76) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1772,Z6218,Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z7468,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3158⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3382,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1152,(R Z5107 u78 78),Z1152,Z1152⟩,⟨Z2006,Z6787,Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z7652,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z349,Z3641,Z349,Z349⟩,⟨Z1254,(R (R Z5464 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2101,Z7141,Z2101,Z2101⟩,⟨Z2831,Z7791,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z664 109),Z3866,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1527,(R (R Z5762 u32 32) u96 96),Z1527,Z1527⟩,⟨(R u109 Z2316 109),Z7280,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R Z4816 u32 32) u96 96),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1833,Z6348,Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z7487,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3201,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1031 84),(R (R Z4859 u32 32) u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1852,Z6404,Z1852,Z1852⟩,⟨(R u49 Z2523 49),Z7510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3418,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1157,(R Z5114 u78 78),Z1157,Z1157⟩,⟨Z2022,Z6806,Z2022,Z2022⟩,⟨(R u113 Z2719 113),Z7657,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3672,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1276,(R (R Z5469 u32 32) u96 96),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7151,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2836,Z7797,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z732 16),Z3876,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1538,(R (R Z5768 u32 32) u96 96),Z1538,Z1538⟩,⟨(R u109 Z2322 109),Z7289,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3236,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z4885,Z1077,Z1077⟩,⟨Z1880,Z6490,Z1880,Z1880⟩,⟨(R u113 Z2556 113),Z7569,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1179,(R (R (R Z5153 u32 32) u78 78) u96 96),Z1179,Z1179⟩,⟨Z2053,Z6833,Z2053,Z2053⟩,⟨Z2762,Z7680,Z2762,Z2762⟩⟩,⟨⟨(R u70 Z391 70),Z3715,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1324,Z5566,Z1324,Z1324⟩,⟨(R u43 Z2213 43),Z7201,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2852,Z7836,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z788 16),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1588,Z5791,Z1588,Z1588⟩,⟨(R u45 Z2339 45),Z7423,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3272,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,(R (R Z4986 u76 76) u90 90),Z1110,Z1110⟩,⟨(R u109 Z1931 109),Z6585,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z7604,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z305,Z3547,Z305,Z305⟩,⟨Z1195,(R Z5185 u78 78),Z1195,Z1195⟩,⟨Z2069,Z6869,Z2069,Z2069⟩,⟨Z2782,Z7715,Z2782,Z2782⟩⟩,⟨⟨Z478,Z3765,Z478,Z478⟩,⟨Z1489,(R Z5645 u90 90),Z1489,Z1489⟩,⟨(R u107 Z2239 107),Z7232,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2872⟩,⟨⟨(R Z907 u20 20),(R (R Z4569 u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6008,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z7443,Z2435,Z2435⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1136,Z1136⟩,⟨Z1981,Z6739,Z1981,Z1981⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7628,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨(R u84 Z1228 84),(R (R Z5273 u32 32) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2090,Z7086,Z2090,Z2090⟩,⟨Z2816,Z7780,Z2816,Z2816⟩⟩,⟨⟨(R Z589 u28 28),Z3821,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1510,(R (R Z5715 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z7260,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2888⟩,⟨⟨(R Z988 u91 91),(R Z4757 u78 78),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1780,Z6304,Z1780,Z1780⟩,⟨(R u113 Z2507 113),Z7474,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3205,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z4863 u32 32) u96 96),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1859,Z6422,Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z7534,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3439,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1161,(R (R (R (R Z5128 u32 32) u78 78) u91 91) u96 96),Z1161,Z1161⟩,⟨Z2032,Z6812,Z2032,Z2032⟩,⟨Z2731,Z7666,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z362 16),Z3680,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1299,(R Z5515 u90 90),Z1299,Z1299⟩,⟨Z2177,Z7162,Z2177,Z2177⟩,⟨Z2840,Z7807,Z2840,Z2840⟩⟩,⟨⟨Z767,Z3880,Z767,Z767⟩,⟨Z1544,(R (R Z5773 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u109 Z2326 109),Z7410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R (R (R Z4911 u32 32) u76 76) u78 78) u96 96),Z1091,Z1091⟩,⟨Z1886,Z6499,Z1886,Z1886⟩,⟨Z2575,Z7574,Z2575,Z2575⟩⟩,⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1183,(R Z5158 u78 78),Z1183,Z1183⟩,⟨Z2057,Z6851,Z2057,Z2057⟩,⟨Z2769,Z7684,Z2769,Z2769⟩⟩,⟨⟨Z406,Z3722,Z406,Z406⟩,⟨(R Z1328 u28 28),(R (R (R (R Z5588 u32 32) u90 90) u91 91) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2225 43),Z7210,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2856,Z7840,Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4216 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1594 u32 32),Z5807,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 Z2360 109),Z7428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3291 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R (R (R Z5013 u32 32) u76 76) u96 96),Z1123,Z1123⟩,⟨Z1964,Z6590,Z1964,Z1964⟩,⟨(R Z2651 u20 20),Z7611,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z320,Z3555,Z320,Z320⟩,⟨Z1199,(R Z5209 u90 90),Z1199,Z1199⟩,⟨Z2078,Z6873,Z2078,Z2078⟩,⟨Z2786,Z7728,Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z3793,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1495,(R (R (R Z5665 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u43 Z2243 43),Z7237,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2876⟩,⟨⟨(R u84 Z925 84),(R (R Z4574 u32 32) u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1742,Z6174,Z1742,Z1742⟩,⟨Z2482,Z7456,Z2482,Z2482⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3337,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1140 70),(R Z5071 u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1986,Z6755,Z1986,Z1986⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7632,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z342,Z3610,Z342,Z342⟩,⟨(R u84 Z1234 84),(R Z5418 u90 90),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2094,Z7103,Z2094,Z2094⟩,⟨Z2820,Z7784,Z2820,Z2820⟩⟩,⟨⟨(R u45 Z627 45),Z3829,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1516,(R (R Z5754 u32 32) u96 96),Z1516,Z1516⟩,⟨(R u45 Z2309 45),Z7264,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2892⟩,⟨⟨(R u84 Z1019 84),(R Z4761 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u43 Z1789 43),Z6316,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z7478,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3209,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,Z4868,Z1063,Z1063⟩,⟨Z1867,Z6438,Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z7538,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1166,(R Z5140 u78 78),Z1166,Z1166⟩,⟨Z2044,Z6820,Z2044,Z2044⟩,⟨Z2749,Z7672,Z2749,Z2749⟩⟩,⟨⟨Z372,Z3686,Z372,Z372⟩,⟨(R Z1305 u90 90),(R (R Z5542 u32 32) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,Z7191,Z2201,Z2201⟩,⟨Z2844,Z7821,Z2844,Z2844⟩⟩,⟨⟨(R Z775 u80 80),Z3884,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R Z5778 u32 32) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2331 45),Z7415,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3259,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,(R (R Z4916 u76 76) u78 78),Z1096,Z1096⟩,⟨Z1890,Z6528,Z1890,Z1890⟩,⟨(R u49 Z2590 49),Z7579,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3521,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1187,(R Z5170 u78 78),Z1187,Z1187⟩,⟨Z2061,Z6855,Z2061,Z2061⟩,⟨Z2773,Z7697,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z3739,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),(R (R (R Z5608 u32 32) u90 90) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2229 107),Z7215,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2860,Z7844,Z2860,Z2860⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4490 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1614,Z5830,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7432,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3296 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1127 70),(R (R (R Z5017 u32 32) u76 76) u96 96),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1968 u6 6),Z6598,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u124 Z2659 124),Z7617,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z325,Z3572,Z325,Z325⟩,⟨Z1211,(R (R (R Z5237 u32 32) u90 90) u96 96),Z1211,Z1211⟩,⟨Z2082,Z7041,Z2082,Z2082⟩,⟨Z2797,Z7771,Z2797,Z2797⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1499,(R (R (R Z5670 u32 32) u91 91) u96 96),Z1499,Z1499⟩,⟨(R u43 Z2249 43),Z7242,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2880⟩,⟨⟨(R Z957 u20 20),(R (R Z4586 u32 32) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1768,Z6190,Z1768,Z1768⟩,⟨(R Z2486 u80 80),Z7460,(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z159,Z3353,Z159,Z159⟩,⟨Z1149,(R Z5098 u78 78),Z1149,Z1149⟩,⟨Z1990,Z6781,Z1990,Z1990⟩,⟨(R u49 Z2688 49),Z7638,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z346,Z3633,Z346,Z346⟩,⟨Z1243,(R Z5439 u90 90),Z1243,Z1243⟩,⟨Z2098,Z7138,Z2098,Z2098⟩,⟨Z2827,Z7788,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),Z3847,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1524,(R (R Z5759 u32 32) u96 96),Z1524,Z1524⟩,⟨(R u109 Z2313 109),Z7275,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z4767 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u107 Z1819 107),Z6342,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z7483,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1068,Z4876,Z1068,Z1068⟩,⟨Z1875,Z6460,Z1875,Z1875⟩,⟨(R u113 Z2552 113),Z7563,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3491,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1175,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1175,Z1175⟩,⟨Z2049,Z6824,Z2049,Z2049⟩,⟨Z2756,Z7676,Z2756,Z2756⟩⟩,⟨⟨(R u70 Z383 70),Z3708,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1314,(R (R Z5546 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2205,Z7196,Z2205,Z2205⟩,⟨Z2848,Z7829,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4010 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1584,(R (R Z5784 u32 32) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z7419,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R Z4935 u76 76),Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z6581,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z7599,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3533,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1191,(R Z5177 u78 78),Z1191,Z1191⟩,⟨Z2065,Z6860,Z2065,Z2065⟩,⟨Z2777,Z7702,Z2777,Z2777⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨Z1468,(R (R (R Z5612 u32 32) u90 90) u96 96),Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z7226,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2868,Z7850,Z2868,Z2868⟩⟩,⟨⟨Z883,(R (R Z4558 u32 32) u96 96),Z883,Z883⟩,⟨(R (R Z1621 u91 91) u96 96),Z5853,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7438,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3304,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1131 70),(R Z5035 u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1975,Z6688,Z1975,Z1975⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7621,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z330,Z3589,Z330,Z330⟩,⟨(R Z1224 u20 20),(R (R Z5269 u32 32) u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2086,Z7073,Z2086,Z2086⟩,⟨Z2810,Z7776,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z556 107),Z3816,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1504,(R (R Z5710 u32 32) u96 96),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7247,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z2884⟩,⟨⟨Z962,(R Z4747 u76 76),Z962,Z962⟩,⟨Z1774,Z6232,Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z7469,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3169⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3385,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1153,(R Z5108 u78 78),Z1153,Z1153⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,⟨(R u113 Z2712 113),Z7653,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z350,Z3652,Z350,Z350⟩,⟨Z1255,(R (R Z5465 u32 32) u96 96),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7142,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2832,Z7792,Z2832,Z2832⟩⟩,⟨⟨(R Z665 u78 78),Z3868,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1528,(R (R Z5763 u32 32) u96 96),Z1528,Z1528⟩,⟨(R u109 Z2317 109),Z7281,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2942⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4828 u32 32) u90 90) u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z7488,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3202,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z4860 u32 32) u96 96),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1853,Z6406,Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z7531,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3433,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1158,(R (R (R (R Z5117 u32 32) u78 78) u90 90) u96 96),Z1158,Z1158⟩,⟨Z2026,Z6809,Z2026,Z2026⟩,⟨(R u113 Z2720 113),Z7658,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z3674,Z359,Z359⟩,⟨Z1278,(R (R Z5471 u32 32) u96 96),Z1278,Z1278⟩,⟨Z2155,Z7159,Z2155,Z2155⟩,⟨Z2837,Z7798,Z2837,Z2837⟩⟩,⟨⟨Z750,Z3877,Z750,Z750⟩,⟨Z1539,(R (R Z5769 u32 32) u96 96),Z1539,Z1539⟩,⟨(R u109 Z2323 109),Z7290,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,Z4894,Z1083,Z1083⟩,⟨Z1882,Z6492,Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z7570,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1180,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1180,Z1180⟩,⟨Z2054,Z6848,Z2054,Z2054⟩,⟨Z2763,Z7681,Z2763,Z2763⟩⟩,⟨⟨(R u70 Z392 70),Z3716,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1325,Z5568,Z1325,Z1325⟩,⟨(R u43 Z2216 43),Z7203,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2853,Z7837,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1589,Z5792,Z1589,Z1589⟩,⟨(R u109 Z2356 109),Z7425,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3278,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1113,(R (R (R (R Z4992 u32 32) u76 76) u91 91) u96 96),Z1113,Z1113⟩,⟨Z1939,Z6586,Z1939,Z1939⟩,⟨Z2626,Z7605,Z2626,Z2626⟩⟩,⟨⟨Z308,Z3550,Z308,Z308⟩,⟨Z1196,(R Z5186 u78 78),Z1196,Z1196⟩,⟨Z2072,Z6870,Z2072,Z2072⟩,⟨Z2783,Z7720,Z2783,Z2783⟩⟩,⟨⟨Z484,Z3767,Z484,Z484⟩,⟨Z1490,(R (R (R Z5653 u32 32) u91 91) u96 96),Z1490,Z1490⟩,⟨(R u107 Z2240 107),Z7233,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2873⟩,⟨⟨Z908,(R (R Z4570 u32 32) u96 96),Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6118,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u16 Z2455 16),Z7453,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1137 70),(R Z5066 u78 78),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1982 70),Z6742,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u124 Z2671 124),Z7629,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z335,Z3598,Z335,Z335⟩,⟨Z1230,(R (R Z5275 u32 32) u96 96),Z1230,Z1230⟩,⟨Z2091,Z7091,Z2091,Z2091⟩,⟨Z2817,Z7781,Z2817,Z2817⟩⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,⟨Z1513,(R (R Z5716 u32 32) u96 96),Z1513,Z1513⟩,⟨(R u45 Z2300 45),Z7261,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2889⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1781,Z6306,Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z7475,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3206,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1038 84),(R (R Z4864 u32 32) u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1862,Z6426,Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z7535,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3452,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1163,(R (R Z5130 u78 78) u91 91),Z1163,Z1163⟩,⟨Z2038,Z6813,Z2038,Z2038⟩,⟨Z2734,Z7667,Z2734,Z2734⟩⟩,⟨⟨Z363,Z3682,Z363,Z363⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z5517 u90 90),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2178,Z7167,Z2178,Z2178⟩,⟨Z2841,Z7816,Z2841,Z2841⟩⟩,⟨⟨(R Z772 u80 80),Z3881,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1554,(R (R Z5774 u32 32) u96 96),Z1554,Z1554⟩,⟨(R u109 Z2327 109),Z7411,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R (R Z4912 u76 76) u78 78),Z1093,Z1093⟩,⟨Z1887,Z6500,Z1887,Z1887⟩,⟨(R u49 Z2576 49),Z7575,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3506,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1184,(R Z5161 u78 78),Z1184,Z1184⟩,⟨Z2058,Z6852,Z2058,Z2058⟩,⟨Z2770,Z7685,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u28 28),(R (R (R Z5598 u32 32) u90 90) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2226 107),Z7211,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2857,Z7841,Z2857,Z2857⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4382 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1596 u32 32),Z5818,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2361 109),Z7429,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1124 70),(R (R (R Z5014 u32 32) u76 76) u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1965 u6 6),Z6592,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7612,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z321,Z3559,Z321,Z321⟩,⟨Z1201,(R (R Z5212 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2079,Z6874,Z2079,Z2079⟩,⟨Z2787,Z7729,Z2787,Z2787⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3794,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,(R (R (R Z5666 u32 32) u91 91) u96 96),Z1496,Z1496⟩,⟨(R u43 Z2244 43),Z7239,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2877⟩,⟨⟨(R Z934 u90 90),(R (R Z4576 u32 32) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,Z6182,Z1754,Z1754⟩,⟨(R Z2483 u80 80),Z7457,(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z139,Z3339,Z139,Z139⟩,⟨(R u70 Z1141 70),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1987 70),Z6758,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2681,Z7634,Z2681,Z2681⟩⟩,⟨⟨Z343,Z3613,Z343,Z343⟩,⟨Z1237,Z5430,Z1237,Z1237⟩,⟨Z2095,Z7109,Z2095,Z2095⟩,⟨Z2821,Z7785,Z2821,Z2821⟩⟩,⟨⟨(R u45 Z628 45),Z3830,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1517,(R (R Z5755 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u45 Z2310 45),Z7271,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2893⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z4763 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u43 Z1793 43),Z6328,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),Z7479,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z4869,Z1064,Z1064⟩,⟨Z1869,Z6442,Z1869,Z1869⟩,⟨(R u113 Z2549 113),Z7555,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3465,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R Z5143 u78 78),Z1167,Z1167⟩,⟨Z2046,Z6821,Z2046,Z2046⟩,⟨Z2750,Z7673,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z373 16),Z3688,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1306 u91 91),(R (R Z5543 u32 32) u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2202,Z7193,Z2202,Z2202⟩,⟨Z2845,Z7822,Z2845,Z2845⟩⟩,⟨⟨Z776,Z3885,Z776,Z776⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R Z5779 u32 32) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2332 45),Z7416,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3260,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1097,(R (R Z4917 u76 76) u78 78),Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z6574,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),Z7584,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3522,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1188,(R Z5171 u78 78),Z1188,Z1188⟩,⟨Z2062,Z6856,Z2062,Z2062⟩,⟨Z2774,Z7698,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),(R (R (R Z5609 u32 32) u90 90) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2230 107),Z7218,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2861,Z7845,Z2861,Z2861⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4514 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1618,Z5839,Z1618,Z1618⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7433,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3298,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R (R (R Z5019 u32 32) u76 76) u96 96),Z1128,Z1128⟩,⟨(R Z1969 u6 6),Z6599,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2660,Z7618,Z2660,Z2660⟩⟩,⟨⟨Z326,Z3574,Z326,Z326⟩,⟨Z1217,(R (R (R Z5248 u32 32) u91 91) u96 96),Z1217,Z1217⟩,⟨Z2083,Z7044,Z2083,Z2083⟩,⟨Z2801,Z7772,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z522 43),Z3810,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1500,(R (R (R Z5671 u32 32) u91 91) u96 96),Z1500,Z1500⟩,⟨(R u43 Z2251 43),Z7243,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2881⟩,⟨⟨(R Z958 u20 20),(R (R Z4733 u76 76) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1770,Z6198,Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z7464,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3357,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1150,(R (R (R Z5105 u32 32) u78 78) u96 96),Z1150,Z1150⟩,⟨Z1996,Z6784,Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z7639,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z347,Z3635,Z347,Z347⟩,⟨(R u84 Z1246 84),(R Z5441 u90 90),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2099,Z7139,Z2099,Z2099⟩,⟨Z2828,Z7789,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z660 109),Z3854,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1525,(R (R Z5760 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u109 Z2314 109),Z7276,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4774 u32 32) u96 96),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u107 Z1827 107),Z6344,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z7484,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,Z4878,Z1070,Z1070⟩,⟨Z1876,Z6472,Z1876,Z1876⟩,⟨(R u113 Z2553 113),Z7564,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3493,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1176,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1176,Z1176⟩,⟨Z2050,Z6825,Z2050,Z2050⟩,⟨Z2757,Z7677,Z2757,Z2757⟩⟩,⟨⟨Z385,Z3710,Z385,Z385⟩,⟨Z1315,(R (R Z5547 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2206,Z7197,Z2206,Z2206⟩,⟨Z2849,Z7833,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4012 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1585,(R (R Z5785 u32 32) u96 96),Z1585,Z1585⟩,⟨(R u45 Z2336 45),Z7420,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3264,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1104,(R (R (R Z4956 u32 32) u76 76) u96 96),Z1104,Z1104⟩,⟨(R u109 Z1924 109),Z6582,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z7600,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3543,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1192,(R Z5178 u78 78),Z1192,Z1192⟩,⟨Z2066,Z6862,Z2066,Z2066⟩,⟨Z2778,Z7703,Z2778,Z2778⟩⟩,⟨⟨Z471,Z3761,Z471,Z471⟩,⟨Z1471,(R (R (R Z5613 u32 32) u90 90) u96 96),Z1471,Z1471⟩,⟨(R u107 Z2235 107),Z7227,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2869,Z7851,Z2869,Z2869⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4560 u32 32) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1623 u91 91) u96 96),Z5859,(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7439,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u124 Z3099 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3307 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1133 70),(R Z5046 u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1976 70),Z6694,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2665 124),Z7622,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z331,Z3591,Z331,Z331⟩,⟨(R Z1225 u32 32),(R (R Z5270 u32 32) u96 96),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2087,Z7077,Z2087,Z2087⟩,⟨Z2811,Z7777,Z2811,Z2811⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3817,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1506,(R (R Z5711 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u107 Z2273 107),Z7257,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2885⟩,⟨⟨(R u84 Z968 84),(R Z4754 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1775,Z6298,Z1775,Z1775⟩,⟨(R u49 Z2500 49),Z7470,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3171⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3388,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1154,(R Z5109 u78 78),Z1154,Z1154⟩,⟨Z2018,Z6789,Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z7654,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z351,Z3653,Z351,Z351⟩,⟨Z1258,(R (R Z5466 u32 32) u96 96),Z1258,Z1258⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7143,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2833,Z7793,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z683 16),Z3873,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1529,(R (R Z5764 u32 32) u96 96),Z1529,Z1529⟩,⟨(R u109 Z2319 109),Z7282,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2946⟩,⟨⟨(R u84 Z1028 84),(R Z4833 u90 90),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1841,Z6366,Z1841,Z1841⟩,⟨(R u113 Z2520 113),Z7492,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3203,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z4861 u32 32) u96 96),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1856,Z6414,Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z7532,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,Z3434,Z180,Z180⟩,⟨Z1159,(R (R Z5122 u78 78) u90 90),Z1159,Z1159⟩,⟨Z2028,Z6810,Z2028,Z2028⟩,⟨(R u113 Z2725 113),Z7659,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z360,Z3675,Z360,Z360⟩,⟨Z1279,(R (R Z5472 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2175,Z7160,Z2175,Z2175⟩,⟨Z2838,Z7803,Z2838,Z2838⟩⟩,⟨⟨Z761,Z3878,Z761,Z761⟩,⟨(R Z1540 u32 32),(R (R Z5770 u32 32) u96 96),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2324 109),Z7292,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3239,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R (R (R Z4908 u76 76) u78 78) u90 90),Z1089,Z1089⟩,⟨Z1884,Z6497,Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z7572,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1181,Z1181⟩,⟨Z2055,Z6849,Z2055,Z2055⟩,⟨Z2764,Z7682,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z395 70),Z3718,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1326,Z5573,Z1326,Z1326⟩,⟨(R u43 Z2222 43),Z7206,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2854,Z7838,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z792 16),(R Z4176 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1590,Z5797,Z1590,Z1590⟩,⟨(R u109 Z2357 109),Z7426,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3289 u32 32) u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1121 u6 6),(R (R (R Z5002 u32 32) u76 76) u96 96),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1943,Z6587,Z1943,Z1943⟩,⟨Z2628,Z7607,Z2628,Z2628⟩⟩,⟨⟨Z309,Z3551,Z309,Z309⟩,⟨Z1197,(R Z5188 u78 78),Z1197,Z1197⟩,⟨Z2076,Z6871,Z2076,Z2076⟩,⟨Z2784,Z7721,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3769,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1493,(R (R (R Z5663 u32 32) u91 91) u96 96),Z1493,Z1493⟩,⟨(R u107 Z2241 107),Z7234,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2874⟩,⟨⟨(R u84 Z921 84),(R (R Z4571 u32 32) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6136,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2456,Z7454,Z2456,Z2456⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1138 70),(R Z5068 u78 78),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1984 70),Z6749,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7630,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z336,Z3601,Z336,Z336⟩,⟨Z1231,(R (R Z5276 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2092,Z7095,Z2092,Z2092⟩,⟨Z2818,Z7782,Z2818,Z2818⟩⟩,⟨⟨(R u45 Z622 45),Z3825,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1514,Z5745,Z1514,Z1514⟩,⟨(R u45 Z2306 45),Z7262,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2890⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z4759 u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1782,Z6308,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z7476,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3207,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,(R (R Z4866 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1864,Z6430,Z1864,Z1864⟩,⟨(R u49 Z2530 49),Z7536,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3456,Z194,Z194⟩,⟨Z1164,(R (R Z5133 u78 78) u91 91),Z1164,Z1164⟩,⟨Z2041,Z6814,Z2041,Z2041⟩,⟨Z2736,Z7668,Z2736,Z2736⟩⟩,⟨⟨(R u16 Z370 16),Z3683,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R Z5522 u32 32) u91 91) u96 96),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2199,Z7189,Z2199,Z2199⟩,⟨Z2842,Z7817,Z2842,Z2842⟩⟩,⟨⟨(R Z773 u80 80),Z3882,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R Z5775 u32 32) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2328 109),Z7412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 Z2983 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3255,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R (R Z4913 u76 76) u78 78),Z1094,Z1094⟩,⟨Z1888,Z6518,Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z7576,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3517,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1185,(R Z5165 u78 78),Z1185,Z1185⟩,⟨Z2059,Z6853,Z2059,Z2059⟩,⟨Z2771,Z7686,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5603 u90 90),Z1371,Z1371⟩,⟨(R u107 Z2227 107),Z7212,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2858,Z7842,Z2858,Z2858⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4384 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1612,Z5819,Z1612,Z1612⟩,⟨(R u109 Z2363 109),Z7430,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3293,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R (R Z5015 u32 32) u76 76) u96 96),Z1125,Z1125⟩,⟨(R Z1966 u6 6),Z6596,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7613,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z322,Z3563,Z322,Z322⟩,⟨Z1204,(R Z5222 u90 90),Z1204,Z1204⟩,⟨Z2080,Z6879,Z2080,Z2080⟩,⟨Z2795,Z7732,Z2795,Z2795⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3795,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1497,(R (R (R Z5667 u32 32) u91 91) u96 96),Z1497,Z1497⟩,⟨(R u43 Z2246 43),Z7240,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2878⟩,⟨⟨Z936,(R (R Z4582 u32 32) u96 96),Z936,Z936⟩,⟨Z1755,Z6186,Z1755,Z1755⟩,⟨(R Z2484 u80 80),Z7458,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z1143,(R Z5093 u78 78),Z1143,Z1143⟩,⟨(R u70 Z1988 70),Z6763,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2682 49),Z7636,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z3620,Z344,Z344⟩,⟨(R u84 Z1239 84),(R Z5432 u90 90),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2096,Z7114,Z2096,Z2096⟩,⟨Z2822,Z7786,Z2822,Z2822⟩⟩,⟨⟨(R u45 Z634 45),Z3831,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,(R (R Z5756 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u45 Z2311 45),Z7272,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u84 Z1021 84),(R Z4764 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1815 107),Z6334,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z7480,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z4871,Z1065,Z1065⟩,⟨Z1870,Z6446,Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z7558,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3488,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1168,(R Z5144 u78 78),Z1168,Z1168⟩,⟨Z2047,Z6822,Z2047,Z2047⟩,⟨Z2754,Z7674,Z2754,Z2754⟩⟩,⟨⟨(R u70 Z380 70),Z3691,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1312,(R (R Z5544 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2203,Z7194,Z2203,Z2203⟩,⟨Z2846,Z7823,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z778 16),Z3887,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1572,(R (R Z5781 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u45 Z2333 45),Z7417,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z2997 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3261,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1099,(R (R Z4919 u76 76) u78 78),Z1099,Z1099⟩,⟨(R u45 Z1899 45),Z6578,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z7597,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3524,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1189,(R Z5173 u78 78),Z1189,Z1189⟩,⟨Z2063,Z6857,Z2063,Z2063⟩,⟨Z2775,Z7699,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z449 65),Z3758,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,(R (R (R Z5610 u32 32) u90 90) u96 96),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z7220,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2864,Z7847,Z2864,Z2864⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4554 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1619 u91 91) u96 96),Z5842,(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7435,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3301 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1129 70),(R (R (R Z5020 u32 32) u76 76) u96 96),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1970,Z6600,Z1970,Z1970⟩,⟨(R u84 Z2661 84),Z7619,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z328,Z3575,Z328,Z328⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z5258 u32 32) u96 96),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2084,Z7052,Z2084,Z2084⟩,⟨Z2807,Z7773,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z531 43),Z3811,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1501,(R (R Z5708 u32 32) u96 96),Z1501,Z1501⟩,⟨(R u107 Z2269 107),Z7244,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2882⟩,⟨⟨(R Z959 u20 20),(R (R Z4738 u76 76) u90 90),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1771,Z6200,Z1771,Z1771⟩,⟨(R u49 Z2491 49),Z7467,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3359,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1151,(R Z5106 u78 78),Z1151,Z1151⟩,⟨Z2000,Z6786,Z2000,Z2000⟩,⟨(R u49 Z2700 49),Z7642,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z348,Z3639,Z348,Z348⟩,⟨(R Z1251 u96 96),(R (R (R Z5444 u32 32) u91 91) u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2100,Z7140,Z2100,Z2100⟩,⟨Z2830,Z7790,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z663 109),Z3861,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1526,(R (R Z5761 u32 32) u96 96),Z1526,Z1526⟩,⟨(R u109 Z2315 109),Z7279,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u84 Z1025 84),(R (R Z4803 u32 32) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1828 107),Z6346,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z7485,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3234,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,Z4879,Z1072,Z1072⟩,⟨Z1877,Z6478,Z1877,Z1877⟩,⟨(R u113 Z2554 113),Z7565,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3495,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1177,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1177,Z1177⟩,⟨Z2051,Z6826,Z2051,Z2051⟩,⟨Z2759,Z7678,Z2759,Z2759⟩⟩,⟨⟨Z386,Z3712,Z386,Z386⟩,⟨Z1316,(R (R Z5549 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u43 Z2210 43),Z7198,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2850,Z7834,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4082 u32 32) u76 76) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1586,(R (R Z5788 u32 32) u96 96),Z1586,Z1586⟩,⟨(R u45 Z2337 45),Z7421,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3266,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,(R (R (R Z4969 u32 32) u76 76) u96 96),Z1106,Z1106⟩,⟨(R u109 Z1925 109),Z6583,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z7601,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3545,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1193,(R Z5179 u78 78),Z1193,Z1193⟩,⟨Z2067,Z6863,Z2067,Z2067⟩,⟨Z2780,Z7704,Z2780,Z2780⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨Z1475,(R (R (R Z5615 u32 32) u90 90) u96 96),Z1475,Z1475⟩,⟨(R u107 Z2237 107),Z7229,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2870⟩,⟨⟨(R Z905 u20 20),(R (R Z4564 u32 32) u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1624 u91 91),Z5978,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7440,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3314 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R Z5047 u76 76),Z1134,Z1134⟩,⟨(R u70 Z1979 70),Z6696,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u84 Z2667 84),Z7623,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z332,Z3593,Z332,Z332⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z5271 u32 32) u96 96),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2088,Z7078,Z2088,Z2088⟩,⟨Z2812,Z7778,Z2812,Z2812⟩⟩,⟨⟨(R u16 Z570 16),Z3818,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1507,(R (R Z5712 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7258,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z2886⟩,⟨⟨(R u84 Z969 84),(R (R Z4755 u78 78) u90 90),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1778,Z6300,Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z7471,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3173⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3415,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1155,(R Z5110 u78 78),Z1155,Z1155⟩,⟨Z2020,Z6797,Z2020,Z2020⟩,⟨(R u113 Z2714 113),Z7655,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z352,Z3654,Z352,Z352⟩,⟨Z1261,(R (R Z5467 u32 32) u96 96),Z1261,Z1261⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7144,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,Z7795,Z2834,Z2834⟩⟩,⟨⟨(R Z696 u6 6),Z3874,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1536,(R (R Z5766 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u109 Z2320 109),Z7286,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2956⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (R (R Z4839 u32 32) u91 91) u96 96),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1849,Z6368,Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z7499,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39071 ok39071)
