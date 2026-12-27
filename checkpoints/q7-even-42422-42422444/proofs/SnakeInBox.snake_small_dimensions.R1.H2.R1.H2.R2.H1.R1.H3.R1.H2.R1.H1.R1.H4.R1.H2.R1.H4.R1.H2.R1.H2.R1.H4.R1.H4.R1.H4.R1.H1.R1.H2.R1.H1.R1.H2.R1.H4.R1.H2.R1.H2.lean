import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s33497 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 7527091322972686172188) (lf 15101075617) (lf 15101075617)) (node (lf 5033746499) (lf 9371900854828492554298) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 8560172032700990390284) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 352267) (lf 85766739034123) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 1080963977402253366) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198019) (lf 7896161338824648720460) (lf 13893198019) (lf 13893198019)) (node (lf 8523735147) (lf 8191246163922941165590) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 1144013270727770164) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1080958476085690412) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353681) (lf 6124994647185017716744) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563640414) (lf 8781532974780047196196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10404224882845061103626) (lf 963882479772155980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 8855446060660679245876) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 8781541966586139164680) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 7305793455477668479024) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 85768618442780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 8265060184905422045248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 7969687075554907602964) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 139275) (lf 102265856147467) (lf 139275) (lf 139275)) (node (lf 1351106279510458404) (lf 116559507521608) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 963886875201421396) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913457) (lf 7969759136447480545306) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 1080963973643681803) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 9371954890327439704108) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 7674539163777948139528) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 7305766428382346068006) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575444) (lf 1053958870366240852) (lf 87971467575444) (lf 87971467575444)) (node (lf 69823350956091) (lf 8265006136212335362102) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967005387) (lf 6124985642184786214924) (lf 14967005387) (lf 14967005387)) (node (lf 3326257) (lf 7969885257028256448574) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 9371909845535072895004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113263053914246) (lf 9371954901322555981888) (lf 113263053914246) (lf 113263053914246)) (node (lf 7047258185) (lf 7305631311597431685142) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302667) (lf 819749693805658123) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1144030864859971668) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 8781415878990712094752) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 918839882200645643) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 7896071253637961613364) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106587159) (lf 7305658325498614562824) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260687) (lf 8560181054193896308774) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 1080987063388209163) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 8265096208204882935862) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 6272586616372495335436) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 8191291225207982391364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 98967321378868) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 1144030862041055304) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7305703369191469744150) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 8855247897879028072492) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192783) (lf 5460866824533992112136) (lf 62128917192783) (lf 62128917192783)) (node (lf 974935) (lf 8781587015776552484896) (lf 974935) (lf 974935))) (node (node (lf 10805764233) (lf 112155286896651) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 8633995059783214399540) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 7305766411889671651336) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522847) (lf 7969849217236121141290) (lf 3522847) (lf 3522847))) (node (node (lf 10625756967207516225552) (lf 1080956280015552540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371806279240076607646) (lf 9372026953419035902006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587295) (lf 7453232280287582666764) (lf 17114587295) (lf 17114587295)) (node (lf 3457353) (lf 8781623065464292442182) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 8855256896282189807644) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8634085135074296856634) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 8191246158425383026700) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 1008892084880637963) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 954865386858905658) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634004080183119200394) (lf 8855392030659290234956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735787) (lf 7969930271034297679894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422740499) (lf 100060390408203) (lf 3422740499) (lf 3422740499)) (node (lf 106114751733905) (lf 7896161321232462676012) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906966672) (lf 7231799291609604079624) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 14093884494345342271550) (lf 8560181053094384680996) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627475) (lf 112156897542155) (lf 12550627475) (lf 12550627475)) (node (lf 1414162721943142426) (lf 1144013269855141940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691792317210438565960) (lf 8191291192222633558024) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309867) (lf 7969885249331675054128) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 7896125283639350624284) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 8265096213702441074752) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449944135) (lf 7969741118750436147220) (lf 7449944135) (lf 7449944135))) (node (node (lf 253963) (lf 11275395144) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 128654135607368) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432133) (lf 1008922871475208276) (lf 14027432133) (lf 14027432133)) (node (lf 1657386792662138928) (lf 7969885237237047148570) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 99516339626131) (lf 1144014370239397942) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 7822239241346715402292) (lf 12550840499) (lf 12550840499)) (node (lf 5704933445) (lf 7674566185375712411656) (lf 5704933445) (lf 5704933445)) (node (lf 3482023) (lf 8560145025396877279270) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1144030862041055243) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 954863182198407222) (lf 69823216672815) (lf 69823216672815)) (node (lf 14899888282) (lf 7231790286609372577804) (lf 14899888282) (lf 14899888282)) (node (lf 3473717) (lf 8560199081786545356862) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 9371954881531346681884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 9372026958916594040896) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145129) (lf 8781388851895389683734) (lf 16175145129) (lf 16175145129))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 123156577419360) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 8855491115348650704982) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 7305766425083811184672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777044239291965446) (lf 963875882433953856) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517749035156) (lf 8855301945472603127860) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641470535) (lf 8560036922513145774088) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 7969930279830390702118) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 139647037456484) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 9371900852629469298742) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 7453178237092054122508) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309887) (lf 8781623064364780814404) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 1008905283852566580) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333810761) (lf 1080981565829988424) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925325) (lf 7305766419586253045782) (lf 1925325) (lf 1925325))) (node (node (lf 5436219409) (lf 918833285130780683) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 8264961094718503436332) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 6272523563778688778248) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023639) (lf 7305676355290286866468) (lf 2023639) (lf 2023639))) (node (node (lf 14563942549) (lf 117656804573256) (lf 14563942549) (lf 14563942549)) (node (lf 855784546461073558) (lf 8265096207105371308084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118211661586583) (lf 7305793433487435923464) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277089) (lf 7674728333653995716650) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 8264916049926136627228) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 8265006138411358617658) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 8781695125257353756746) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 864776895194464284) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 954868679756546112) (lf 15235342531) (lf 15235342531)) (node (lf 827491) (lf 8191264172823892541452) (lf 827491) (lf 827491))) (node (node (lf 80999653353768227677749252) (lf 1053928084040663068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 918839888374759488) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 1008918473428697164) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374734) (lf 8560262110191096102934) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 14161191059) (lf 14161191059)) (node (lf 7084346957107568115856) (lf 8855392013067104190508) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 8191029983444245594120) (lf 5839167571) (lf 5839167571)) (node (lf 140203773386943) (lf 7010528451209908797478) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236557) (lf 963886877818667092) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 837769591081353270) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564384981) (lf 8560262102494514708488) (lf 14564384981) (lf 14564384981)) (node (lf 3440941) (lf 8781623053369664536624) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 8855355975473992138780) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 9371900858127027437632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6644359207) (lf 7969849205141493235732) (lf 6644359207) (lf 6644359207))) (node (node (lf 647199) (lf 117659019567190) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 1008918477992099916) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 1053958868151599188) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 8191093047033168429088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295474325) (lf 954865381221548043) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 8633895980591412068404) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 7231862342004387381256) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 7969876236634862157862) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 1080981567373705302) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608856825886) (lf 1080963973643829302) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 794709) (lf 7969660049559096819724) (lf 794709) (lf 794709)) (node (lf 3227961) (lf 8191327250706466537534) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 94569274867756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 112156897542216) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 7674593214670058078230) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 963864884028997643) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 128654135607396) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1080987063388242016) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7674728328156437577760) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 105559827677195) (lf 12282224791) (lf 12282224791)) (node (lf 4228309031) (lf 1008905279020531764) (lf 4228309031) (lf 4228309031)) (node (lf 52232641372183) (lf 7453250292487068925960) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 8191327237512327004198) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 837761900137103388) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866527) (lf 9371909859828724056118) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114603743) (lf 7305631306099873546252) (lf 17114603743) (lf 17114603743)) (node (lf 3178821) (lf 8560199086184591867974) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188989884648439812) (lf 92369445945355) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044931881915957412) (lf 837769597523804214) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485877828) (lf 1080987063388209224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1679533) (lf 8560145016600784257046) (lf 1679533) (lf 1679533))) (node (node (lf 14026940557) (lf 1008905279020367883) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 8264979109117012951084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 7674476113383164837896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 7969786163542802956324) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446996) (lf 123151745351691) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220062870) (lf 9371900851529957670964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116066455) (lf 8191237149027105013768) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195173) (lf 8560181056392919564330) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 810733699665920028) (lf 10805813393) (lf 10805813393)) (node (lf 106115624206496) (lf 1144016568389795898) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690018337) (lf 7453277316283856453644) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 8781650092559614853200) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1080969471201968192) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 8781623033578455236620) (lf 15772442787) (lf 15772442787))) (node (node (lf 6346382602072256233604) (lf 94569274638347) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 105564391374912) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1053954470105088076) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788145326) (lf 7969714100451206758426) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497287824) (lf 9371909854331165917228) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295916739) (lf 6125012661583527231496) (lf 14295916739) (lf 14295916739)) (node (lf 140203706269886) (lf 7010555472807673069606) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88521223397525) (lf 116554944118795) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 837769592960401462) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 7969876249829001691198) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 8634031075386093895708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5839069255) (lf 9371909865326282195008) (lf 5839069255) (lf 5839069255)) (node (lf 13208400242012188327974) (lf 7969885233938512265236) (lf 13208400242012188327974) (lf 13208400242012188327974))) (node (node (lf 1187975) (lf 131952670539787) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1008922876038611028) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9371999948313946046548) (lf 7449747535) (lf 7449747535)) (node (lf 16175145137) (lf 7674593220167616217120) (lf 16175145137) (lf 16175145137))) (node (node (lf 99516339626117) (lf 1144016568994218042) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 7896044232040197341236) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 8560027915313891016712) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244301) (lf 7453376409769309945894) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 123154362826848) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 918834386253217846) (lf 106115691405487) (lf 106115691405487)) (node (lf 696349) (lf 7231799293808627335180) (lf 696349) (lf 696349)) (node (lf 3359035) (lf 7969885260326791331908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 1053936882079842348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1008922871206674504) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 8781397859094644441110) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 1144008872412823596) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 7822230229749414133804) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 9372026976508780085344) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 8560181050895361425440) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1080969471201902603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1144013269854912564) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 7305703361494888349704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277083) (lf 8781695105466144456742) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 954855490448949276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371810785588751548590) (lf 9371954895824997842998) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14967038159) (lf 7231862344203410636812) (lf 14967038159) (lf 14967038159)) (node (lf 3227975) (lf 8560226107782356140102) (lf 3227975) (lf 3227975)))) (node (node (node (lf 756683911430455428) (lf 837755301926486044) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 954863187835650102) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 139646433263688) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826572574827) (lf 7969876227838769135638) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783081) (lf 8855301941074556616748) (lf 106114751783081) (lf 106114751783081)) (node (lf 132505178595533) (lf 7231790284410349322248) (lf 132505178595533) (lf 132505178595533)) (node (lf 16510681304) (lf 8781505953182282924068) (lf 16510681304) (lf 16510681304))) (node (node (lf 1269787) (lf 139647037456456) (lf 1269787) (lf 1269787)) (node (lf 20938489910) (lf 8855401024664405458996) (lf 20938489910) (lf 20938489910)) (node (lf 9076770979996205891734) (lf 7674737322161552801800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 7231979457584931782704) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 8633886960198017777692) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953452704) (lf 9371864826031473524794) (lf 12953452704) (lf 12953452704)) (node (lf 12986944728738332016672) (lf 7969849200743446724620) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 7822239228152575868956) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570617411) (lf 8265105217603160948794) (lf 5570617411) (lf 5570617411)) (node (lf 123709958062288) (lf 7453376395475658784780) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 614411) (lf 918820090991050763) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 1144014372185554998) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 8265096220299510841420) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449960527) (lf 8560181045397803286550) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 864791193073483830) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1144008871808401452) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670284) (lf 6272568599774962565128) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1720444884563640382) (lf 7674737337554715590692) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671595675) (lf 1008918473160097803) (lf 10671595675) (lf 10671595675)) (node (lf 1414164371814629418) (lf 9371954894725486215220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603593) (lf 7674755336560062316552) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162411) (lf 7674728336952530599984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1080949679992668188) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 918839883811356736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134550210374361710628) (lf 7010483405318030360596) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253969) (lf 105564391661632) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 117659019165768) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980293) (lf 8634040113371674230868) (lf 13758980293) (lf 13758980293)) (node (lf 62129856716849) (lf 7969849208440028119066) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981046450943836164) (lf 1080963975456096310) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187619) (lf 9371999926323713490988) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 6125039683181291503624) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 7674701309857208188966) (lf 3227907) (lf 3227907))) (node (node (lf 87971467575436) (lf 1080980467862077524) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823350956087) (lf 864791190724673590) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967005339) (lf 6272559594774731063308) (lf 14967005339) (lf 14967005339)) (node (lf 3375413) (lf 8191246185913173721150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 1008892085149630492) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117661100425350) (lf 1080969471202197568) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584161865) (lf 8191075027137100775446) (lf 7584161865) (lf 7584161865))) (node (node (lf 1433739) (lf 837764092583575563) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 117659019280470) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 9371954913417183887446) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 7305703374689027883040) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 954868683179196480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 8265006135112823734324) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 7674593206973476683784) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 8781541983078813581350) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 1144037459715145824) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117047) (lf 954863183272247350) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364418591) (lf 7010456379322219577356) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162431) (lf 8560226106682844512324) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 918833291304992820) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745221) (lf 1008923970718318664) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207851638955) (lf 7969786155846221561878) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 98960878764039) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 9371756731943835041836) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 5534653800828964536328) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 8560262115688654241824) (lf 974903) (lf 974903))) (node (node (lf 14563942551) (lf 116557292929096) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 8855355988668131672116) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 7674701293364533772296) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 8560145027595900534826) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 1144006674798854172) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1581121) (lf 864793387868880954) (lf 1581121) (lf 1581121)) (node (lf 140202699579599) (lf 8560036924712169029644) (lf 140202699579599) (lf 140202699579599)) (node (lf 3490121) (lf 8560289158177139441734) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 9371765730346996776988) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8855446063959214129210) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 8560181039900245147660) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1663115) (lf 1008892087766876188) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 1008908582387449914) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 8560226081394077073430) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5570256915) (lf 918834388602028086) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607913) (lf 8265096202707324796972) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670224) (lf 7305586267904576503816) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140204310388959) (lf 7969930278730879074340) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6862900449933387776138) (lf 1053954470104891403) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 8855491096656953032756) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549291054346977352) (lf 8560226073697495678984) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326251) (lf 8191246178216592326704) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 8265060165114212745244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 954868680830386240) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944103) (lf 7674611227969055965204) (lf 7449944103) (lf 7449944103))) (node (node (lf 385035) (lf 11275427912) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 131952670539848) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432077) (lf 8634085149367948017748) (lf 14027432077) (lf 14027432077)) (node (lf 13577312605488242360368) (lf 7969903251635556663322) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283283) (lf 864793392096739386) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 7896026217641687826484) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 8560009900915381501960) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 8781505954281794551846) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1144030862913814612) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 963870381587365942) (lf 69823216672799) (lf 69823216672799)) (node (lf 14899822746) (lf 7305577262904345001996) (lf 14899822746) (lf 14899822746)) (node (lf 3522869) (lf 8781560010671462629438) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196643) (lf 810742502201393196) (lf 96218610196643) (lf 96218610196643)) (node (lf 48933166964805) (lf 954875276826345544) (lf 48933166964805) (lf 48933166964805)) (node (lf 16108036264) (lf 7010510428015306260502) (lf 16108036264) (lf 16108036264))) (node (node (lf 1695879) (lf 918828887084204043) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 1053965469382164576) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 9371999949413457674326) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7969849211738563002400) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 963875879145439243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148048020) (lf 9371810779537410097204) (lf 12148048020) (lf 12148048020)) (node (lf 52232641470487) (lf 8781397851398063046664) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211543) (lf 8191291208715307974694) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 1144046255808168048) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 963870382527004726) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357382309134366) (lf 7969687071156861091852) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3350935) (lf 8560289157077627813956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 128104447385737) (lf 98967321608244) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 1144031961552699464) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925293) (lf 7674701301061115166742) (lf 1925293) (lf 1925293))) (node (node (lf 9731940489) (lf 954862082686615563) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 8855256905078282829868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 7231754255613330292744) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023607) (lf 7969759141945038684196) (lf 2023607) (lf 2023607))) (node (node (lf 14563844233) (lf 117657073008712) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161190) (lf 954862083760619572) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 7453367386077380771848) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293473) (lf 7969876238833885413418) (lf 3293473) (lf 3293473))) (node (node (lf 12953329823) (lf 8855211860285916020764) (lf 12953329823) (lf 12953329823)) (node (lf 4362477601) (lf 864793389747929146) (lf 4362477601) (lf 4362477601)) (node (lf 6510338129) (lf 7969759128750899150860) (lf 6510338129) (lf 6510338129)) (node (lf 3342667) (lf 8191327260602071187536) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 7527136358968959959068) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 963875879145504832) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8781559983183671934988) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 1080949679992307723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 954868685393788992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996997) (lf 8634085144969901506636) (lf 5167996997) (lf 5167996997)) (node (lf 1144046262788374702) (lf 8781623039076013375510) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 9371900847131911159852) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839151123) (lf 8559964864919107715080) (lf 5839151123) (lf 5839151123)) (node (lf 140204243271902) (lf 7305676356389798494246) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15944730714125) (lf 1008922873824018516) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 7822257256844736544822) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272279) (lf 8781623031379431981064) (lf 15101272279) (lf 15101272279)) (node (lf 3457325) (lf 7305793463174249873470) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 9371864809538799108124) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366468) (lf 8265105220901695832128) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449665575) (lf 8781505944386189901844) (lf 7449665575) (lf 7449665575))) (node (node (lf 647215) (lf 123156577706080) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 112161461141580) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1080980466318475348) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 8560027928508030550048) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925125) (lf 954865384912748602) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 7305649318299359805448) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293449) (lf 8191237165519779430438) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1080981565829988363) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 1144014369366540342) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794701) (lf 8191020978444014092300) (lf 794701) (lf 794701)) (node (lf 3277113) (lf 8781623061066245931070) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 13221666949) (lf 13221666949)) (node (lf 783718705347707014) (lf 954857690277511212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57729796874311) (lf 1053954470104891464) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098570) (lf 7969741119849947774998) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 963864887586111532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 139649252048996) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1144037459110953056) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8781532972581023940640) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1053947874981527616) (lf 14429708439) (lf 14429708439)) (node (lf 4228309015) (lf 98962757976116) (lf 4228309015) (lf 4228309015)) (node (lf 65426780905495) (lf 7674611221371986198536) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326231) (lf 8781623047872106397734) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 864783497901375516) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833775) (lf 1008906378800791606) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321375) (lf 7453205258689818394636) (lf 15101321375) (lf 15101321375)) (node (lf 3227973) (lf 8781560015069509140550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989885118226438) (lf 774704907143184412) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1044928033423917192) (lf 864791195288076342) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 1144037459110920264) (lf 1663051) (lf 1663051)) (node (lf 131957100478636) (lf 8781505945485701529622) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 10805715081) (lf 98962757812235) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 864785691287486508) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 7969624018563054534664) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577798361) (lf 8191147092427720228900) (lf 16577798361) (lf 16577798361))) (node (node (lf 118757323341960) (lf 9060515912) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362526773) (lf 8265105214304626065460) (lf 4362526773) (lf 4362526773)) (node (lf 9076798002144061571270) (lf 8560172030501967134728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227941) (lf 7969930282029413957674) (lf 3227941) (lf 3227941))) (node (node (lf 12953329821) (lf 7527082315773431414812) (lf 12953329821) (lf 12953329821)) (node (lf 12953567408) (lf 7822338323837052616762) (lf 12953567408) (lf 12953567408)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 8781650096957661364312) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 918820090991411228) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1144019866924679232) (lf 46734412161093) (lf 46734412161093)) (node (lf 128658095751330) (lf 7969669061156398088212) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 7526974222789667537028) (lf 98967321214987) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1080969474960392256) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 1080976068271964236) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144045712696787118) (lf 7231862351899992031258) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827363070096) (lf 1008900881242652716) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14295916691) (lf 6272586614173472079880) (lf 14295916691) (lf 14295916691)) (node (lf 1148553160883421374) (lf 7231916401692590342182) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397517) (lf 116557561495636) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 864791188845625398) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 5682263784414951669772) (lf 15101272277) (lf 15101272277)) (node (lf 3244337) (lf 8560172060188781084734) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 810742502202319010) (lf 8855392004271011168284) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5839052867) (lf 1008911876358930496) (lf 5839052867) (lf 5839052867)) (node (lf 13208400238713250562086) (lf 7674755343157132083220) (lf 13208400238713250562086) (lf 13208400238713250562086))) (node (node (lf 1302673) (lf 139649252122750) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 116559507652692) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 9372026969911710318676) (lf 5302214727) (lf 5302214727)) (node (lf 16174948529) (lf 8560036935707285307424) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136348821) (lf 105562176553024) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187621) (lf 8264979113515059462196) (lf 3557187621) (lf 3557187621)) (node (lf 118761551593620) (lf 6494001586253917896712) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162383) (lf 7674737338654227218470) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 123154631262304) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 8855355989767643299894) (lf 106115691405471) (lf 106115691405471)) (node (lf 630813) (lf 7305586270103599759372) (lf 630813) (lf 630813)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 1144008874627416108) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 116554944118856) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 7010528442413815775254) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288473613) (lf 1144008871808172043) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 8264952087519248678956) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 1080992560946430052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1040503) (lf 8781541979780278698016) (lf 1040503) (lf 1040503))) (node (node (lf 10805764245) (lf 1144019867529101376) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 7822338320538517733428) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 7674638242969750470664) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326235) (lf 7305703380186586021930) (lf 3326235) (lf 3326235))) (node (node (lf 10625756950164884652048) (lf 963862689703706652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9371810785588751548574) (lf 1144014369366769718) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114587351) (lf 7305649320498383061004) (lf 17114587351) (lf 17114587351)) (node (lf 3260743) (lf 8781587036667273412678) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 864776899422322716) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 963870387090407478) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893214411) (lf 1080992560946430024) (lf 13893214411) (lf 13893214411)) (node (lf 62129856929871) (lf 8781532967083465801750) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027071633) (lf 1080962874132037643) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607919) (lf 954857684640268332) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 7305577260705321746440) (lf 132506252353741) (lf 132506252353741)) (node (lf 1900760) (lf 7305793448880598712356) (lf 1900760) (lf 1900760))) (node (node (lf 32437673631771) (lf 954875280248963148) (lf 32437673631771) (lf 32437673631771)) (node (lf 20938489908) (lf 9371909858729212428340) (lf 20938489908) (lf 20938489908)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 7305766433879904206896) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 8855247889082935050268) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 8265096210403906191418) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 8781505939988143390732) (lf 123710025179345) (lf 123710025179345)) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 8264961085922410414108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 9371909862027747311674) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 7674737324360576057356) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155211) (lf 954848891969896476) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 864793394311331898) (lf 102815948431523) (lf 102815948431523)) (node (lf 15772278987) (lf 954875277900152908) (lf 15772278987) (lf 15772278987)) (node (lf 8523735087) (lf 8781541974282720559126) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 100060390408199) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 7822338316140471222316) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008921229322190992) (lf 6493929528659879837704) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 7969885242734605287460) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12550643867) (lf 1008918476045942860) (lf 12550643867) (lf 12550643867)) (node (lf 1414164371814629402) (lf 1053941275965554740) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348809) (lf 8560199052099731406856) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195179) (lf 7969876242132420296752) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 1144000075715379228) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 9371864829330008408128) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 7969714097152671875092) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 105564391079947) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 123156577386568) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 8855401042256591503444) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 7453367395972985421850) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 1144014369970962486) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 7084369478396991160372) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 7231844327605877866504) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 7969849215037097885734) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 1080980466318344203) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956063) (lf 8855301946572114755638) (lf 69823350956063) (lf 69823350956063)) (node (lf 14966939803) (lf 6493920523659648335884) (lf 14966939803) (lf 14966939803)) (node (lf 3391797) (lf 8560181067388035842110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8634085118581622439964) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 1144019866924908608) (lf 117661570228358) (lf 117661570228358)) (node (lf 62129454227529) (lf 8560009908611962896406) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695883) (lf 864785690750451719) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1080981569588297814) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1080981565830103126) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7969786161343779700768) (lf 811059) (lf 811059))) (node (node (lf 10256777031044682629126) (lf 954868679756480523) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148162724) (lf 864790091213045812) (lf 12148162724) (lf 12148162724)) (node (lf 52232775720983) (lf 7969741112153366380552) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 8560199068592405823526) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 1144037459110920203) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117039) (lf 8634031089679745056822) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393488019486) (lf 7231817308207136849932) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244351) (lf 8781587035567761784900) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 954862088324022324) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 117654455763016) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 8191147084731138834454) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 98965106786356) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 7822239236948668891180) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 5682227753418909384712) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 7305658340891777351716) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860617) (lf 116553870278667) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 9371864822732938641460) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 7969849198544423469064) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 8781505956480817807402) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 7527046286976412385308) (lf 10805829789) (lf 10805829789)) (node (lf 4362592305) (lf 7822284280641524072506) (lf 4362592305) (lf 4362592305)) (node (lf 140202699579551) (lf 7231889365801174908940) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162443) (lf 8781650087062056714310) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 7822257242551085383708) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9371954898024021098554) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 8781541968785162420236) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1155085) (lf 85768618082315) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1144016571208810554) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 8265105227498765598796) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 8781587010278994346006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 918834384642424843) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 954857685714108460) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080987069898653840) (lf 7674521149379438624776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140204310388927) (lf 8191291207615796346916) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1286173) (lf 1080976068271767563) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 9371999930721760002100) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 8781587002582412951560) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375405) (lf 8560181059691454447664) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 918820092602056732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112163408068740) (lf 8634031095177303195712) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047012391) (lf 7969786154746709934100) (lf 7047012391) (lf 7047012391))) (node (node (lf 385031) (lf 116559507939412) (lf 385031) (lf 385031)) (node (lf 11879686315) (lf 139649252048968) (lf 11879686315) (lf 11879686315)) (node (lf 13758931085) (lf 8855446078252865290324) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792259289136) (lf 7305649331493499338784) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10537312389) (lf 102259413696523) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 8781370829800298774536) (lf 5704818709) (lf 5704818709)) (node (lf 3211529) (lf 7305793449980110340134) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 1008906378532159542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14094516378) (lf 7453151215494289850380) (lf 14094516378) (lf 14094516378)) (node (lf 3178809) (lf 7969930293024530235454) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707747) (lf 819749701456150572) (lf 100616656707747) (lf 100616656707747)) (node (lf 57729259987013) (lf 963882476215304264) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7231871356900223533078) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 954857684640038923) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 1080987067146436704) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 9372026971011221946454) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 8560145022098342395936) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 1008911876090232839) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 954862082686779444) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 7231889363602151653384) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 8560226090190170095654) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 810740302372831260) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866551) (lf 8634040096878999814198) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321431) (lf 8781343810401557757964) (lf 15101321431) (lf 15101321431)) (node (lf 3522881) (lf 8781695121958818873412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104984289417) (lf 1080962877890625588) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 123152013983816) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974477) (lf 7969849206241004863510) (lf 1974477) (lf 1974477))) (node (node (lf 10805715085) (lf 963869285364187188) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678124) (lf 9371765739143089799212) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192721) (lf 7305541231908302716936) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114783959) (lf 7305703376888051138596) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942537) (lf 123151745351687) (lf 14563942537) (lf 14563942537)) (node (lf 1107989974220161174) (lf 8634031088580233429044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976533143) (lf 7674728314962298044424) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326241) (lf 7674737340853250474026) (lf 3326241) (lf 3326241))) (node (node (lf 15100813471) (lf 9371720694350722990108) (lf 15100813471) (lf 15100813471)) (node (lf 1441187619047604256) (lf 954865381221662778) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338081) (lf 8560054939110678544396) (lf 6510338081) (lf 6510338081)) (node (lf 3375437) (lf 8560262142076933308496) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 7822284264148849655836) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1008911876090298432) (lf 15235375299) (lf 15235375299)) (node (lf 876643) (lf 7969930265536739541004) (lf 876643) (lf 876643))) (node (node (lf 112710479126669) (lf 1144000075715018763) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 963875884648546368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 8855446073854818779212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913600174) (lf 8781650060673777647638) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 8265105209906579554348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 8781325793804024987656) (lf 14430150867) (lf 14430150867)) (node (lf 140204243271870) (lf 7674611237864660615206) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888187405) (lf 1008922874092453972) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 7896044233139708969014) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272279) (lf 8560289124092278980616) (lf 15101272279) (lf 15101272279)) (node (lf 3522861) (lf 7453367415764194721854) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 8265096193911231774748) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 963875880085143616) (lf 1630279) (lf 1630279)) (node (lf 7986536487) (lf 7305793440084505690132) (lf 7986536487) (lf 7986536487))) (node (node (lf 81605370723245044590002182) (lf 123156577386507) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611185293) (lf 1053954474265886796) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 1144030862041186388) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 7231871362397781671968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 963872580610506763) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 9371765743541136310324) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 7674584199774221926408) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326217) (lf 8560172046994641551398) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1144031962157006934) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 7822338321638029361206) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794653) (lf 8559955859918876213260) (lf 794653) (lf 794653)) (node (lf 3309881) (lf 8781695118660283990078) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 819747502366670982) (lf 963864889532268588) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120453641) (lf 1080976068271767624) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 8191102048734865047574) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 1008900883859898412) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 1080992564704575594) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8855491120846208843872) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7674737335355692335136) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 1080969471201902599) (lf 14429905047) (lf 14429905047)) (node (lf 3691307031) (lf 1053941275965325364) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151174) (lf 8560054936911655288840) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195163) (lf 8560289140584953397286) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 92369446305820) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 8634085132875273601078) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025162959) (lf 7674566187574735667212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293509) (lf 7969930297422576746566) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342520453) (lf 810733698323546123) (lf 11342520453) (lf 11342520453)) (node (lf 1044931881915957384) (lf 100066833006646) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12175202411205714526218) (lf 128649974808648) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 7305793441184017317910) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1053941277911760948) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333661712) (lf 7822284272944942678060) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 8559919828922833928200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2015464) (lf 7305766427282834440228) (lf 2015464) (lf 2015464))) (node (node (lf 118757994446984) (lf 128651921014856) (lf 118757994446984) (lf 118757994446984)) (node (lf 171528109342772) (lf 963869283015376948) (lf 171528109342772) (lf 171528109342772)) (node (lf 8191327264458147414166) (lf 8781532959386884407304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 8191291210914331230250) (lf 3309861) (lf 3309861))) (node (node (lf 15100813469) (lf 7822230220953321111580) (lf 15100813469) (lf 15100813469)) (node (lf 12953567392) (lf 7896125300132025040954) (lf 12953567392) (lf 12953567392)) (node (lf 6510223393) (lf 7969786150348663422988) (lf 6510223393) (lf 6510223393)) (node (lf 3260753) (lf 8781695136252470034526) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 954848888547246108) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 7822338327135587500096) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 7010456383720266088468) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 100066833522742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1144019869743693888) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1144026463994675276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7231889373497756303386) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 100064618643510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8634085127377715462188) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 7305604282303086018568) (lf 1761491) (lf 1761491)) (node (lf 3162371) (lf 7305703377987562766374) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1053958870097805396) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777877) (lf 5903624713299868942348) (lf 1777877) (lf 1777877)) (node (lf 3260721) (lf 8781532989073698357310) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 774711505958748292) (lf 9371900838335818137628) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98530627489893313900199942) (lf 8634085138372831739968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 7305604289999667413014) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 139649252048907) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1053958872312397908) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1008923970986836054) (lf 6375989323) (lf 6375989323)) (node (lf 132506789224625) (lf 8781397864592202580000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136283269) (lf 105557948629003) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187605) (lf 864790089333997620) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 7010510420318724866056) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 7969885243834116915238) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1053965467167572064) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117051) (lf 9371864823832450269238) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826911) (lf 8559964867118130970636) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 8781541999571487998020) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 819754099502661684) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 1053958868151468104) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 7674611229068567592982) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 1144008872681259052) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 810742497637990444) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1144042956669141092) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 7969930276531855818784) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659209) (lf 1144019866924613643) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 8265060178308352278580) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 7969786148149640167432) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375389) (lf 7969786166841337839658) (lf 3375389) (lf 3375389))) (node (node (lf 10625756967207516225564) (lf 1008898685977493532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9371810785588751483038) (lf 8855491097756464660534) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14967038111) (lf 7969732107153134878732) (lf 14967038111) (lf 14967038111)) (node (lf 3293511) (lf 8191327255104513048646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 864776894657298443) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1008906383364194358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 1144042956669141064) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 7674737329858134196246) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 1144013270459334708) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766697) (lf 963864884029227052) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556881) (lf 5682272789415183171592) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 7674728330355460833316) (lf 2089087) (lf 2089087))) (node (node (lf 32437539397651) (lf 954875276826345483) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1008905279289163828) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8191246156226359771144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 7969849220534656024624) (lf 3260711) (lf 3260711))) (node (node (lf 12953329809) (lf 9371756723147742019612) (lf 12953329809) (lf 12953329809)) (node (lf 4765294659) (lf 954865382295502906) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 7674728317161321299980) (lf 123710025179297) (lf 123710025179297)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 819740900799725596) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1008908577824047162) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062240) (lf 7969885229540465754124) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1269899) (lf 954848892238331932) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 102265856262202) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246211) (lf 8634031101774372962380) (lf 15772246211) (lf 15772246211)) (node (lf 110621361578709332567638062) (lf 7969903249436533407766) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 100064618414134) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8265060173910305767468) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118928) (lf 7010438362724686807048) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1720444884026638398) (lf 8191246171619522560036) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12550660251) (lf 112159246549068) (lf 12550660251) (lf 12550660251)) (node (lf 1414164371814563866) (lf 1080962874132430900) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287332425) (lf 7969930263337716285448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 7674737344151785357360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 7822338307344378200092) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 7896161332227578953792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 8560009907512451268628) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647185) (lf 11274878983) (lf 647185) (lf 647185)) (node (lf 1351106279510409228) (lf 11275108424) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758980237) (lf 9371909876321398472788) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662138960) (lf 7674737332057157451802) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295408787) (lf 1144014369366392843) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 819754093060210740) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 7305631303900850290696) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 8191210143922015158310) (lf 3318163) (lf 3318163))) (node (node (lf 87971467526284) (lf 1144030862645379156) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823216705591) (lf 9371810780636921724982) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899888330) (lf 7010429357724455305228) (lf 14899888330) (lf 14899888330)) (node (lf 3424565) (lf 8781541996272953114686) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 3691372583) (lf 8855446047466539712540) (lf 3691372583) (lf 3691372583)) (node (lf 963883583311200390) (lf 9371999937318829768768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621357445551784008) (lf 7305649325995941199894) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1302663) (lf 864785695515344940) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 1144031964371599446) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 1144031961552814166) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 8191147090228696973344) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 963875879145439239) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148162708) (lf 8633941016587685855284) (lf 12148162708) (lf 12148162708)) (node (lf 48934106488855) (lf 8191102041038283653128) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 8781559997477323096102) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 131950455947364) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117023) (lf 8855392018564662329398) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 7305604284502109274124) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277119) (lf 8560262135479863541828) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 963869287578779700) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 1053959967663112264) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974507) (lf 7231979443291280621590) (lf 1974507) (lf 1974507))) (node (node (lf 5436088337) (lf 98960878764043) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 7896026213243641315372) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 6124949611188743929864) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089207) (lf 7674593222366639472676) (lf 2089207) (lf 2089207))) (node (node (lf 10805747849) (lf 116557561364552) (lf 10805747849) (lf 10805747849)) (node (lf 135801968320663) (lf 7896161325630509187124) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 8781505937789120135176) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244321) (lf 7305793452179133595690) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 7822194192156302082076) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592289) (lf 7896071256936496496698) (lf 4362592289) (lf 4362592289)) (node (lf 9371954918370892693662) (lf 7305676342096147333132) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195211) (lf 8781695123058330501190) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1144016568390025274) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 7969903243938975268876) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 1053928081825431563) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 105564391145536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448843) (lf 9371909871923351961676) (lf 5436448843) (lf 5436448843)) (node (lf 140203773485263) (lf 8191327228716233981974) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 8634031084182186917932) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 7969669054559328321544) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 8560226089090658467876) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888236565) (lf 963886877550231636) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 9372026952319524274228) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 8191327221019652587528) (lf 14564384981) (lf 14564384981)) (node (lf 3391789) (lf 7969930285327948841008) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 8633995046589074866204) (lf 95119098552483) (lf 95119098552483)) (node (lf 116561454579844) (lf 8855392024062220468288) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449894951) (lf 7231979442191768993812) (lf 7449894951) (lf 7449894951))) (node (node (lf 385055) (lf 116559507521547) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 954875282463555660) (lf 11611234469) (lf 11611234469)) (node (lf 936861435992506508) (lf 9371954912317672259668) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194345) (lf 7674584212968361459744) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147990677) (lf 918836583665713163) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 819754094939258932) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 6125057697579801018376) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 7674728331454972461094) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 117656804687958) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856891422) (lf 100062269603894) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 122059885199514) (lf 7674512144379207122956) (lf 122059885199514) (lf 122059885199514)) (node (lf 3211577) (lf 8781587032269226901566) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 864785697729937452) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1008918473160097864) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7305658333195195957270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 954857688331354156) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 1144037461929738336) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1053965465221365856) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7305793446681575456800) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 1008911876090232843) (lf 14429642899) (lf 14429642899)) (node (lf 3691405351) (lf 963869282075738164) (lf 3691405351) (lf 3691405351)) (node (lf 65427317907527) (lf 7305676339897124077576) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277079) (lf 8781587019075087368230) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 819747501627588636) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866543) (lf 8855401025763917086774) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321423) (lf 7010483400919983849484) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 7969903275824812474438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 9060286475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792726454291169416) (lf 1144013272673927220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57730333745161) (lf 1053965465221333064) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974445) (lf 8191210135125922136086) (lf 1974445) (lf 1974445))) (node (node (lf 11879456909) (lf 963869285632622644) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 7822257251347178405932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 7453115184498247565320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783927) (lf 7674638258362913259556) (lf 17114783927) (lf 17114783927))) (node (node (lf 87970997764232) (lf 123154362794056) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107986125593821334) (lf 8855392017465150701620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804653068439) (lf 7969876220142187741192) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178789) (lf 7969885246033140170794) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454623) (lf 6715425576528734748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1008908577555415098) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 7305703363693911605260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 8781623070961850581072) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 7896071240443822080028) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 105559827742784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 8560226075896518934540) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 1144000076588236828) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 1008911880922333248) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 9371954907919625748556) (lf 5436448837) (lf 5436448837)) (node (lf 9372026984762365821102) (lf 7010483408616565243930) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 8855401020266358947884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1745107) (lf 5903651732698609958920) (lf 1745107) (lf 1745107)) (node (lf 140204243140798) (lf 8560054953404329705510) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10477894764999764770828) (lf 116557293060180) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102816283967642) (lf 8264979114614571089974) (lf 102816283967642) (lf 102816283967642)) (node (lf 1777879) (lf 8781695088973470040072) (lf 1777879) (lf 1777879)) (node (lf 3178801) (lf 7674728344649111994430) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3539307) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 954848889621086236) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 8855401031261475225664) (lf 5302198343) (lf 5302198343)) (node (lf 13208400242012188328006) (lf 7969876226739257507860) (lf 13208400242012188328006) (lf 13208400242012188328006))) (node (node (lf 1187979) (lf 11275395172) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 963886879764824148) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8855491114249139077204) (lf 6376005711) (lf 6376005711)) (node (lf 16175145169) (lf 7305658338692754096160) (lf 16175145169) (lf 16175145169))) (node (node (lf 14295670933) (lf 1008908580441292858) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 7822257255745224917044) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 7969732104954111623176) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195149) (lf 8781532975879558823974) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1144031961552699403) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 8265060179407863906358) (lf 106115691405495) (lf 106115691405495)) (node (lf 696397) (lf 8781316788803793485836) (lf 696397) (lf 696397)) (node (lf 3326265) (lf 7674737355146901635140) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800968704134) (lf 1008900885806055468) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57730333745223) (lf 963886874261880904) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545428901930) (lf 8560036930209727168534) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 1053936880133685292) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 1144046258022760560) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 9371999954911015813216) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 7969885240535582031904) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118209782145171) (lf 1080969472745799744) (lf 118209782145171) (lf 118209782145171)) (node (lf 7986405415) (lf 1080962874132201524) (lf 7986405415) (lf 7986405415)) (node (lf 103367511432038939215151126) (lf 7231916385199915925512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 8781650069469870669862) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 918826693429919772) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084410014100092207262) (lf 8855446061760190873654) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202833862871) (lf 7969714092754625363980) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162439) (lf 8191291226307494019142) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342585993) (lf 819740897712504843) (lf 11342585993) (lf 11342585993)) (node (lf 1044931881915941000) (lf 918834390816620598) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99740291179273090748661770) (lf 131948912345160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 7674728322658879438870) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940553) (lf 1053941275965161483) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 8265006130714777223212) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 8781280757807751200776) (lf 123709085573325) (lf 123709085573325)) (node (lf 2015448) (lf 7969849213937586257956) (lf 2015448) (lf 2015448))) (node (node (lf 118757994430600) (lf 131950455947336) (lf 118757994430600) (lf 118757994430600)) (node (lf 20938407988) (lf 8634040095779488186420) (lf 20938407988) (lf 20938407988)) (node (lf 9076798002144061571222) (lf 7453376393276635529224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 8781587021274110623786) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 8264952078723155656732) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624206496) (lf 8265060181606887161914) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1008892084880998428) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 7896125303430559924288) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 7453178241490100633620) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046286980976582794) (lf 100066832859147) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 112161460944968) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432139) (lf 8265105231896812109908) (lf 14027432139) (lf 14027432139)) (node (lf 62129856913489) (lf 7453250302382673575962) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1080963975187660854) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 7453178234893030866952) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 7231979452087373643814) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 1053958868151468043) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244511) (lf 7896071254737473241142) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843417) (lf 6051198665889813790732) (lf 1843417) (lf 1843417)) (node (lf 3309873) (lf 7674737351848366751806) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 810740302977712260) (lf 8265105201110486532124) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583311200390) (lf 8855446067257749012544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161893) (lf 6493974572352735019030) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695889) (lf 810742494416699403) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1080980470076670036) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8634085150467459645526) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367650955440) (lf 7674611234566125731872) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7822230220957683957892) (lf 918839886160166976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 7822284277342989189172) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721043) (lf 7231871349203642138632) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244303) (lf 8191246172719034187814) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798358) (lf 1080987064931844192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691372719) (lf 7896161326730020814902) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701911) (lf 6125012663782550487052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 7969930296323065118788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 864790095776448564) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 1080980466318344264) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962027) (lf 7010555464011580047382) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 819754091852234763) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8633886968994110799916) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 1144046255204073572) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 8560226086891635212320) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563860629) (lf 112159246352456) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 918833286741590068) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 7231979435594699227144) (lf 122610110881943) (lf 122610110881943)) (node (lf 3473693) (lf 7231979454286396899370) (lf 3473693) (lf 3473693))) (node (node (lf 87046201075363972919820304) (lf 1053934682251280412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9371810785588483047582) (lf 9371999931821271629878) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587343) (lf 7231871351402665394188) (lf 17114587343) (lf 17114587343)) (node (lf 3342663) (lf 8560262136579375169606) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 85770967253020) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 100066833236022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 1144046255204073544) (lf 15772262603) (lf 15772262603)) (node (lf 7584210991) (lf 7969885235038023893014) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252833928) (lf 1144013269854748683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390276241) (lf 1008900880974020652) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178579089) (lf 5903633718300100444168) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438225983) (lf 7969876235535350530084) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404098780955983101962) (lf 954875280517398604) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576115755) (lf 8634085131775761973300) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 8560181037701221892104) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 8781505959779352690736) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 7084369465202851627036) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 8855392020763685584954) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 7969876222341210996748) (lf 123710025113761) (lf 123710025113761)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p33497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ce85e87c4a2e3179c889c51d0b59423e07d85068f9320443e4477b859201740da91130ef6423a8b7c1b322db0d543bf477b8ef6215c3e247eb8f961faa8b5c087039a456a8b4c02f003610ba03cc06100f1459e087803284cf011c13351658386034a8b1c4d922754586107823ca1cf1af407a826105a20fd418c5009a1ce0a023a0c089201102d63a080b4a2bf03d4011801d22ad457607e84c901a5456e07e91598996034a8abc26d00f1455602c90b6a2a711548a8c6a309e1453e3eb872aa29b0194222514b8c6e45264278826a28f13d48a2c5b309e11cf605a87e70e7943d687a81e0a2471004891514380b2450a039c05900e5450e3958072a28301640358005049144fe161908ea27b17cc0f050bb81fa2b5a3f3c85d0fcd2b5e04482cf01a50c1e18380d28b971bfc2e547d980b22b5a39fc0b52176051239dc0b50e761cfc42d88570e561f6456bc06d000e10f256acad50d022b5a89dc06505a2034a89cc20107ed44de03990e103c144c60da807f226144d62f484f4a2670d643bf5131820e44be1ac90dea25b19dc63e512b817e0c62037c06f016944a63f784f080df1cfc397806e8e8b1d1405a51278dfe0ed2892c0590289448e3278478a24317cc80c511f85320baa88ec73b0169446e05a873b10b61e5c88cc3eb05e5213e42f884f0d9129c61d08a70a22f1af418c511580b200ec035511387020eb2888c72f0f3542268448072a21f037c15e877ea21b016401e846700d9442e1f482f2a14b17cc27a477f80b2431c408877f0492003c00290a4a18f01643998751218d1f1e41d87c6a2131af418a50a7816a429c0f050af802a02d485787208f1320443c447d390ae1f4a3efc7cb0fbd441e3598318a20b1cf405a5019816a13d480c873aa20743840ec510181760c4287fc72f0e71050e083814284fb0e0413e508380ca420a87ec2d307b943ee040827ca1f321943ddc85f0f7543de02c80df035a07640a190f5a17a1d9a869c08501de0acc86950f384021832878c2d104a1420e16890828e871d0c05a486b900e205c435503386420e123c1c78320660baa877cbc50b622f52876c6dd0b7e1c12875c1cb07c1421e07690868e8f1d1c42e872ca1d3133406950cd81d64332873c0b5215e1e12872c85b0f05438e42b877aa1c31d9c397c8570e5d437e02d80b52176052a3dcc8630f71437606783e0a1b71e1486282ee8e6f217439b50d9a1160bba86bd00510314356310909d8d92427440c50d3809a0262868c85d0f09433e0fd83f8a19b02140218098a1971cfc05a50c990ae1f623cfc05b0e9b00dc06b90b68e4b016c3cf471f80b6038405a873b0e7e1c7c392872b0e9a431e035800302854076023901ca18b21743cc50c3820e1e7a860c08b098e034a85fd0bb01691e7e3cf80b4a17b215c3a650bb8e9a215c39f479f8e8240b40a147278e4e1e7a843c085033e421a3a4c85b0e9142e602d803b01be42de0359089816a4224395475990761d62850c1f307f11dde8508776a16b06cc0a150b387d60baa858c85b0eed1d5642e87548faf216c3eb50af90ba1cf2856c3ef07b942ae02e83eb049207643bb885b0ec542a605a90a7a1121d8a3a7c74f10761df2852c14300d6428e3a490a190b61caa84fc85d0e8d4276431884c84870224121509b80b6050a84cc7270efd425e0fd8608a12b2194418c85f1061424e07381d8a1231dfc05a87270e85090e16c8290847708ec00e8242a11f0834124508d85d6422e05a87972113216c39d508780960262842c06505ba420e10782508a1b1434381508180ca0b741078252908f21a435487298e52211a83fc16d07f10f6e024900e87b30f6c06683d8a0fb08041fc507b8b1e1bda83cc21904361b5a827d04f163541de37390758b3a1bda839c15506dd41c60f881a68f4b217c3d2506f825e41aa836c6e108721552835c327068d41a606885e6a0cf1bac37b50658dd2165c37b505f8a2a163c82f50638dbe1c12830c12f20b9417e09d8534a0bb0ca41a3505b8a2a164482cc1310a69415e1949055826e0d1a829c67d08723f6a828c58508723f82827c5b11619214642886c8a09b1b9c38a47ff90c61ffa825c393072a0cd41475047a08e1b5a3d3c8590f4d412618782fb01a5411e016802f0c35411604a81f90345410e10f82db051d41060fb8095034540fe16c828ca07b0b5c14747d1884600543e8885b0e392186380850d8d4e218443188408a07140c05f850c8427084c1088396a0770e4c1cb90398112084416c828ea06f15b42b2811c9dbb40dc76b84531db940de23484571da940d681a8d8708a635ea81ad0311b16115c6bc503390b61e5a3e1c85b0f8540c623484511afd40be3ed902d90761d3a815c329068940a606280cb0065085610982150dad15d62ba8067099e110221fc067099e10fa813c4d901a5203642d880ca04b1b9c37b50238bfe4086265850aa03f0334102426780c203d41338078a03b01841358078a03703e418b501990b61fba119c125046600ca2bdc57b0d9a15d280bc575202b1324809c067080a1102808c4c90a15403e03080f700f1403603084c90881402e264843ea0130b6c1485007842e0a3240dc85f103540164318860a007146428d8032a0030b9c3564fff864a0e741c14ffd842e0b5c12c4ffb8b0a138c7fb4ff985ce0a827fbc43908e1) (ReplayFast.packedGroup 6 0x2f4189526b84f619e47b25269876e0cbc1c8526785a60f82931d26307f149962cf86faa4c746b43064e5386a6394a930c6110c41497e31c925d904a206286ac61121a9496e2cf8606a4b304bc1a352578d9e0d1a92ac51d0b51494e087818aa4a319e4381524f85b20f7a926c599247d492e26c8698a49310342205247a48214ca3f6c61f093720744194433a4161fb424d44298852007c219524581e20272921c6e90ded490636686f6a47f145c29a523d86520e5a91dc329069148e6378857ca46f0c9c91652358de20db229bc5150a6d48ce28a8534a4630c9c1a4522f905e1e32302c15b0c0948b6378815506d9195e33c8656a45707ec1fa522988fe169a3f6c82f0fd9489e0c285a8a44b0c2c1fc522385b20f72910c23523890c1e28b85a685ef0bdc183521ba436182290fc68d0d16034c90d85010c11487634680d2a43707e40f480d2a43304ec1a4521785ce0a8a90ac30507f1484e1438390a4230ca41c8520f86420e22906c211051d482e0418081240d482617e83f2a40f184c32c520589a61a52875c2d9071e43aa901c083097e205a900d04101a602140d15149a29218e28d4c1d9235202428ffc04f01350ed61c083b4a36303ec8d84df381c6035c0708df2a3fb071c07d9158a3f70afc1f483aca3f300f4070846700d947de8a7806ca3eb47d47c484651f0147d622784591f0947ce70986331c0547c616a86b5099a1a528f7c5d923db14742d351eb8392044c0c5510984d244228f4c3532135479e18883170d6609ca8f2c1190652062a8e7c0f50092473a8f1c51d0b9a169a8f0c1590abe05da8efc10f038206640c551dd847608f41958346a3b7062c08d85a6a1b70a6410590daa2f718648bd51d985a60c5a8ebc411081e1b5a8eac7df0879402604082c5070240220a1c35902861d3c12451d3899211028e8c5150a65473e1368078a39b1a2c38951cb87ce440a8e4c209222a1ddc12451c789ae11028e2c3270689445e07e9116a387018c0e780d2a38342c48db51bf8e6a1fe427a51bd8d1e1c4a8ddc01900f14616161820d01020174865874321c61e248c251b985aa1acc18a51b786a244fa8b2c06322c946d60688504a367003c0c051b18bfe08128d7c3bb01a546b616981d322b5409e0e99026a35704340ac517d839e018c8be51a98e6e1d928d3c04700f14696205842ea33f13648cf502785c2409a8d1c4d50ada11128d0c4d5088d45068a0913ea33f1c448c5519d86aa42d28cdc3210705466634e864aa32f15b42235195880a15742235193806210b28c8c46b00e5463e10a823ca31b15440a55129902e44a28c5c2e10d31454e8a983d6a31310142235187841a42c4872918584920a041a6837d07ad460e10a8240a3031cbc036515d89ae404a8abd0350f0d454e1708712a2831df43d98374a26f135c06950db8576436c13f51318e220b841ef512586aa201e89f874f21691b2640386c8a2471d2485a511d81d601e2887c37d07c60f5a885c72f00e542e6397806a8f07020414c820b0f05102e20584090dad42ae03590a321690ad615a8098a0630af481850a581f6141281ad0e3227d0da61b486cf06e140c607290aa90c7016489b478385761e0a42fc0e922a5217606f914090b706b485c479f80fa1e7a119c133046509f6040827c90b312dc8524857857e442a42ac0832245172e26285ca90a70b2489848518c7a40d2426c06722ad2126033915c907f06b4892483d835a443a41dc46b206101ae02c806a80e30164038406d80b201b2124c05d049109fe040827e82ff01fc0bf418180fe0602048c07d012111de0418476887b017c21e414b80b6052a0a2c05b0289051e02d81468293016c0a44475810611d2049c07d01250a06040828088f3020c23c483990b22142414c8591051200e42c8802903b216440e478f90be1e3a00ac857002920b642b882c8f63215c3d8477390ae1dca40bc85b22391c7642d871c8fcb216c41c47cf90b61f920dfc7cf037d1f363e787cc8f831f3c3e047ab8f9e1eaa3cac7cf0f29205640b8814900f205c40347fd902e1ff23f1c8170fc520d642488349057212441547e190921f8240fc849103d1c8e4318722905f218c417482590c620923e5c7cb107d204e3e5881290171f2c40547f98f961fe2408c81110791ed640887b48eeb20443ba480f9076203a404c83b10111ece41d87b28ed320ec3b4472190ba1c823b8c85d0ee11b2642a86c88ec3214c3644723909a1b220dfc761037d005639180148e431c8400a471d8e3a0052881c0df00b2440a89fc05d227d42d6083805b21694536264914ca1e30194878507b8dd241ea821c089208540f6044903ca07f022481f500b80ce402a808c0f72021408e07d9022813b021404e425180ca0942244c08b09110966032825884ab019412a425380ca094a12bc06504ad0a560448294851b0224146428f81120a3a148c0890521401e044900685270224149444180ce11020acc06302b1026e042809a8133021404c409f810a027a0c5c0870315110e0338442888b019c222443f881a10fa8bfc0f720393ff60328ffca2fb0b8487447838f0609fa881d10300d544de2fb846b226d45ee30b80328f2721243c95179857e03941f482eaa18b0d443bd4785a18a1e120a1c1b500ba0d640a15177804200bc22051758c02142a223c067088d)) (q (ReplayFast.packedGroup 6 0x18bc7f1862b1fc918be31686331fe90dc62cb880506e2031c06585e71e96192431e857f0b3a18ba7a5c0cb019202e403380650a161a647a58fd70c663fc2402c59d25fa201406383710196165c2f38e810b3a4cbc21c932b8b3a4cca740c06700ca018c74083551e7d4bf637586f49f8306140d04e6b85520c424bac06500c60c9c1b748b7883e24721b8c6e70afe019c0308025002e16742cb86f506e21c4c46a8d891fae10bc7e0844f2665201648b85b1121d0dc637386f5019602e497e83708fc3107c796462f915218bc21c88b08c5f22c445688b70a22107c83684710fc220121b8c6e70dea01940318025002e0dc49958e6b06de0c744ba8f4f0c9210bc317933392c616c44b7462f8c5e4cbe4d6932d8b62263a317c06708723f6c7db862f0d9214444d189970cee10744ce866912f51b2637086c920d93d3e45985b1115925d60328f4f12ea4cb4454532b8dce1bd4033806500c2009400b932f1e9e3cec6a18975265622a24bac06500c2350c0338f3b004a005c324842f1e5e113c4b18977130e19dc3348974a65f019c03183551cfa18cc7464e6b920e245421c890f120e019c0128017123a10bc99743718dce019c0328063004a005c38883711cd6241c48a890f123a10bc998c439265f107c7db532d80ce01940308025002e3cec6a1932b889e10bc7974e6b80ca39ac1a983551e4539ae03280631ca20d4473548d5819602e446a532980ca018c1e18368a64f007412847d98e621f6c22a87d8a3f706bc8fd532580e64c8e8518148a6431b4436a8220a63f0a5498ec32f07254c6e1fe844b08794c662779317a3021fca3e9c4b3091a11d421187d30fd14c568148440a62702fc05e87110d354c463778714a61f41e4128530d87ca0bca893c1bd059a449a985c1b3020e052a984c05b03761d0a983c0ed03360262982c1b9020647a297ac51f082b105436b52ef817202dc203805300653c46029842c9cb711ec8f74e238406388a72cc4d30cba10542444e2389fa18226efc06504a600a40694db98a3210b24d5c41f1343184c30f49918dde0f0c38b4981838a1d1a4b5c1a30342012c04e49378cf21fb630987ed0ca524ce33b86150ca5246e1f982e30d51244e32586f491bb207442248d78a1e16b243cc08501120bf411a82b690e721cc46e893725c621e42dc88d691bb16c446bd2e11265233e0b383f8912308041fa48879ce60d4472c48739226221c97192f5112221cc37b89a111ba235a439c8730b3216e446748dd8c9a388c06280c301821b9c34d83e111ba1a041d38e73112f0d547954891a5ea4b8c71180c30182022448d89ab112209ec2cf86f70dce0f8444b83a712d5246e4c0891b04f626444d5d2f913430314061808b01121b2c37392ea93234b842dc89a093030e9c97092e50b7226aa48dd2f51c46030c0608089123625ae78883551cb5246e97283e091173cbc1aa8e76910f4bb4970888725de222a443c88712264bd4711808500560064889891b11a6264437a896b25fe2604047841b085636e41aa8ddea607139435353018116021c2d54887a5da221a97ac0c300520962793ce6f06aa3c9a46ac6b10a15221e29e92e11236221c46a85b1119d221e37a92ff018a02dc042802b0032141421592f5110e26544bf8967011e138c6fe841d13354bd62d892f4a5ff031405b808b010a00ac00c842f095e4bf635b850aa5eb16e4445491b818a030404580870d9a1b9c2f385ae92274bd448d92e112254bee37392f98b3e1bda97bc59324854bd606280c30182022c04391e325ca16ac2d683e10d9a1bdc96083f4a5e7401438152f1874e49aa977c5b1110d244e2d88912a5db021404392daa5d719943338698a5d3207c3d452e3810a021c97152338b1a48ca973c6130c414b9604580870ba216aa971c1fb03454b86045808725ab145c2d64e97806e01aa6e7c8350f7d370e6e78dc29c470304013911302b1373e96a8e230326373a6e1cdc31d2d4b7e13383f8a5bb3a8c76581911bf1444e045808722254b6e0f981a2a5b307cc1fa52d7810a021c0fa81a29c3b20e44334dc39c3a06546e152d5831e06446d34dd78326375a969c2d7042e094a968d0a321354b3e12d9160a59b0b44107825b04a54b2e027809ca5932aec557841d1541087e10e821f0dad4b1e36b821f072d4b1604082bb0e854b0e107825f04a54b062fe85e6a57f041c39f52bd810612f440b52bb859206f486552b9841208aa95bc13306954ad62f785c8a56703bc155809ca563072c1c7818aa55f1b6c38152ad81f24aae0e280d2a55303e4953c1c701a54a9626b8444a5471af4950c4c90a0d4a7e108828ca53b1474913529b8c26189294cc05523494a5e3a380d3010e0e5a4c3d29512be107c4c352958842106c4b95293892212346d45291a3ee10f2947c0fb01da36ba946ce831d0a18ac727528b8c9e436a87fc46b08c239e2048d0ff01214a2632786868e8f022416c80d28a571194295874700d94a1e08181071b351d1e3a381228e7f016c39f52858536083487d528380aa00ca940c0bf017a1c4434b478585760bac3c290faa4ff0aec105829904fd49f606880bf24f7094c93cc01d00f149de35182f2a4eb07240898158a4e71574938c4d5088949262679248a17f06b485f8148a4df072c1c782d907ad49b61c7903e863703bc04e43138636) (ReplayFast.packedGroup 6 0x1b3437c4f158c7a1bd275fc61f083a239a72ed20b11e538ae24b86ac9c3b0f0c988470990861aa22c8c2d104ad154e39d8001001a4a422a6c20f04a904261aa91328207032c0848017004a019c7b684390205048e298842e820701846a980671eda11647b9844f1ed2040c2cd842e8207019c7b680651e2a018c72e80611aa611642278f691ee60d5421785270a62164471589ad020600e40a3874b213e16d4091410980ca3c540318e5d02120d544834109a6da0d340338f6d00ca3c540318e5d00c2354c1b4839b26de05a475f80df035a01cc992877f0e5615442a9854d05961d247ba8f7721361c4408489790e1218c470e536f80ce3db40328f1500c639740308d53018e38ac0b78103007201c43958749028e4ce429e8f75258218cc3888f76a6db019c7b6806500c639747b9854712d21bc42bc936b8daa0dba9b4c3290725420e12d9082a6cf46ac0bb536581e2027a74cc29922f1375e26982db0cc21a520cac1951bae3a62896c4552655346633e912c90a334644284e95872e0aa481d483b9a32362c41d8d909a333a5468c53638842107c54f4091806e02429b0c62711ba1aa29afc0b3016209243a78148a6bb08241648248a6b7084411e53598a2e16a29abc1cd24a54d561ff848d08e94d4e1cb83e0a07b085c81e409181ae0244035535181be01aa9a7c26304ad4d3607c934b862219bc18c53498072038403551cb835e472a9a3c1cf07bd1a4e10782588d231a440688692a4bf1844930867d24bd4d161688252a0330afc07486a520314d0e0278098a57f018c95f844f08aa39da6c4c4491b114d060cd809aa67f009400b84a308594cf60d680e50e7d4cee87d8789258946a61a6926e9b9703648d44195832a063c6e5533983764cde2a88144a66b127491f842aa65f107c2c18fb8a6574cac23084671fb14cae7db846d1f7534966928d290892349a994c06700c24c7698e8d691af2117c6bf531d99f235cc2248d8aa57f018c0308d090892343267cc45319f14a561ac883ca2670824124506d84f63ffa7fac67d0c6d3fce33e8ff187464aba7f2c6d50d9e15f27e5c0e1057a205c39f872b000601aa7a5c45708c635a2768ced11f7211bc7dd4ed188ca119c7ef4ecf889e116c22c8fc69d2b116422a845b1fd93a3e6bf844b1ae53a066c1849519e1265e0c2931c92f7261c4bd841d132d351e76784551da1346668c846b08da3f7a68ccfd508de3f62688c7db219240b48658009028933e62268d6c938f184430f46c3859244ca2aac6c70d861552485c749213520161ac82c9217d20060658025056910c60d992be86e3089c31342b58cda199c24441938862064c31e8d110afe0dc44028649056a21fc2ce859711ca13a44c989ad1372144420f861120da187c40d880091cb009400b842f00ce019403189a3138e26c420f84391cea0d54796487f9fe2245a15acd110b2e16740c984310de615fc032806306de0c7415a8993135a26e4288887e856b34442ce83710862064c4028649056921fe30886c8900b34442ce8f4e88634cac68841938862064c68880cb0192031c03280630ff64bf41ef8979120e24ec1d185970bce3c9a3fdc6e70de9064e688859d032510c61b886f51e963a3a0c9c37103264bf437a86e71e963a3c43f89071d021fec07188050d3a3a3c0328025002e12d447280730e6a1fe4278848b086123967e5862d1e6521fe7478963120e2014740869d096a1fec071803d00da1cd43fc929509e11fee03280611d2a351a0c9c193023e21fc3fd85b11346192445648b78a2241b23fdcd110afe1fea43fc3711a22064c08f857f10fe1fee4b789931372165c20f89ad0a2214bc3fd87ff20d921fe2748fe48327064c1b88025002e4ccc2178cf8856b13a44d185b1137d064e1f1837100c601840c9816f03e60ad4999837100ce019422a84611ea23cb215ac03901c6019c0318025002e01ac39887b306f60de41aa842f056a11542308e74856b258c090887e83273444063806300c222dc4b1859702de25a40f9851110fe04844728975068e0d2c18e91e5121602e40328061002e34640c982b519cd242e4b489070dca34442bf83550aae25cc4008611109d22de68883710196031c032806300c23d442cb88b71ae2342469f85e706aa4ca448b84e309d2242c3368ff2916f0dc406580c700ce01940318061089235f46858d4106aa179c99488b7121d33e60338cf908aa118471a4cf980ce018467d844919f13fce03180611346247c4e3841f06aa34227f8c4e9123d3f962d889629ea3009400b842e9d2b01843168d949d1f019c0308e8f1fc611b46be4e8f88aa114c6ca4d8f8dd21bd2688cd1106e2019c032806300c23fc46c78e8f1ea23f741aa845520ce241a688c06700c634444598ff10af622c42c288a89a230dc47f886f700c6019c2bd80cb01921bac37386fb0c921a647f28d111d2a11ac4bb867d12f13f9648a896908a23a024bac6eb12e93f5e374806700c614542bc4f4b8196031c3748fd69a23019c03180611b1e34442a38d7c86e30dc47a586f69d2b019c0318ff31fca151c74a4f4b86e23fc403180670af61bac37386fb1fea19247a54ff5916222a444e84391d013fc606580c70dee490c7ebc6e70bcd3d5e06580b90a163cfe3368504900b032c064806700ca1a64317c62f1eaa3cfc3148f568c5f))) (q (q (ReplayFast.packedGroup 6 0x4feca0a85b30b6a286ca038a28a82b50542dd8a3f280e287aa0acc8d280e313aa09c22714ad4e7e5ec83731881163e2c7939e8d8b1b141a053dda7ba0e42a08c3df2095503e025940d81de0262a05c39707260b64147540988d2118c22b8fb6a80719b4a0154078dba184c3408e2b087219044199405905218daa01c59b2803145ca004135826a00caa00c533247e3c462038f10a7ff166c30153fd8832047c29c4a2da7fa16cc2da8a2ca7fb32442dd8a42a7f74fec64b85bb14914fee2d985b5146527ce4f98b5d0b7627da4f9c5b30b6a27ca9f3c6811c56425495753cf865e1bac36b505196262c2c57d905116114f2671590950f4d3dde1138a4e98a7108420f8c52944f047c1a047a78d021b6c38046258cda104c3d3866d0cde4fec9e48f770cde19b49fd87a7279e28f42398a370cde279c11386130cda289c50e841d27ce18929e8c5511b654f3e7bb87a70b7619b49e88c1d13ca4f3a9e8c66d155e4f7c9eb4f778cde19b49fd87a716b616ec4fa47a78cda104c3d348519ee646542698f7688271b9c9ba88510e26122472c84130b520e3436b48f1877a23c23d3c66d0cde4fec3d385b90b6e28ba3d3c5b70f4d27962cf93808f4f27949fe866f0cda4fec2dc866d08e64ffc3368a2d044e4f4441987a706820c7c4eb93df14014ffe516822708e64f44419881d0a5a4a6a4f2c66f0cda4fec2db89e4a4d30cbc93483b70dd640f41b549e58cda19bc2dc89e4a7fb19bc33693fb27f943c600e90f0a7fb16dc33685b913e54fee10e8f72a7f3061c1e885a90d9a1c5a9fbc5b114094fd618f86e30e454fce30a868127094fc618583f2a7df16d45b453ed8b6a32ba9f5c24f06d14fa637486f8a7cf20644178e2aa7cb16c44fb4095812a07c40d145778de205542bb53e389f618229f0d04907f14f7e375909ea7bb40f43c853db8dce1c4a9ecc6490ff54f5e1b98bb4a7ab16ec64253d38b6e28b2509c5b714253c5640e8f150c414f467158a32a703080430350cf8d9e1bd220ac4130829427e32486f49c5718543408652862303f418847738ee608aa10ed09f219e38ac81e808b232a06140d180d1019e120481485a9034a412c10e86cd02b607cc9c053cd8d9a16a284fc02d005e427a51ad3cd279e289c2d98a34a79f16d42dd8c82a79b16dc2d885b914554f2e60e85bb14294f2664385bb14714f1e9748340a78b137430153c3898e12229e0c39b07e54efe1e686ef0e2d2cc65988b8ca77b1034267848891e323c438b449b8c8a126a9ddc49d248d4ee637686d6a76f131c30153b5819e0f7a8b3c08b0a6614d42039166a76720cc40e89a0a763167429953af8c8218449c253ad939626fc2df89b0a757072c1ee53a982f2068a9d3c51f00654e960ea81a2a7470794069539d879a4e729d0c60309ba1a9a9cfc6e90ae54e76377871aa73716542b94b3187462cc29ccc0fb0a151c661de8718a72f20c442186a6a72b1b6c33e8700a72719f465b539195360dcc540538f86e62a0a9c6c1eb07e94e2e29086d690a31b9c8e6449b8c26126c4d5483b90a220ea9c4c52102ae48e29c3c373178944a607491288cb34d9c0ba449b893619629c2c4390c6d31ee33e8c7aa7070dcc5ea538186de0f7a9bfc83510d21c0a9bec67d255d4dee0e080d2a17f016c85f53798b0e16045a75377842e0b5c14a47199bae1c629bac6e70e2d414e5c68b8b16aa2ddc2749052a6e7070410250518d02414298cc0e326314dc602a842ca3c307448f05009836a4022431c0e310c5497e31f925e9feb1b6c7fa47d981c61f62986d2e125fd4aee15f930c8fa70ffc3e9527781d249da95ac05d257544b625b92b4a167039485943b5858a0ed20a1c2c90285217e25c885e9da313748964cf988b633e2767cecf1da14dbe0db8180a4b707d492d52b980764ae2951c0fd25454ab616992aca583071c960510981fa44228f4c1b923d109f6162827c90b3039c42c485781ca215a42ac4bb10a9172e0de85caa6ab12cc9aa534f85a24d3a9b6c63f24c14c9616f8258a263074c89851b1838e46c2426c0f510993f5e2c78fd6a23b010c88e50438cbe410a803c2d7200d483e32d84a7056238aa470c66d0d3a23844c44e2b9c56433c04e4213842601341205195891200c420992270525433e00e801f213f0a3c06884889eef1c4c38c86cd071e16a27bac1850b553dce0c285a90daa0e5a75fc07f0102483a715c0bd017e0a3c018848891ef136416d80d291e713548ca48f18d9e0e42475c227054923a60c2935891c3238403e8081131a232c333822713160a94917920a91c319bc338898c8f230cbc1b5443391ce38ac47d8791010601f447588e909ca23c447082e7117e19ac47988f7083a10ca478c79105c623ac47485bb10ea3afc86788f091d73afc47888e71c5623ec33488f311ee191490586131066207430f89ab083223ac7b6c599248d3afe4738e2b11f613a42d988e90cd223cc47b8645241620c44218e5d8cee1a9a715ce2b11e619044734e2b8cce23dc479920b10662074309866d1d7e23a23c8c07d01021e4447d866f0cce22fc47b88f3241620dc3ca82a28f231e4447b8e5d1062210c41b8795106620747b6879111ee01f404082a3117e19c447988e90c2638ac30f4f6d8c7e23ca3c8c66b117e01f404082a30f22207433488e911e6184431f8ebe9ed3) (ReplayFast.packedGroup 6 0x61423e899c87a30614309858f07a249a4825944b082651d4339850f0daa4104a148393072e502c1cd83bb077209e401180d308f63dd42de88eb212a49045ec8cc31706522441943d1a84e235c0c2858f07a251d482986d10daa19b4a148393072e502c81d839b04f240f404a8837285a11ec7ba85bd11d642549208b2119b220cc113881d26d923ae340867719b120de0c294750daa0e5c13c8393073650a446b858f03ca28bc0d185ab011a11cc90388370f2a23ac9f38b2087a3163c46b93c907a22f142db8c2106e62eda5e2cbc106e630a246bd427030a163c46b947520a61b543368393072e0e6c13c906117062dcc5c086dd0cf24b1a46bc58f20c20f445ae458fa0ca2f14830858f24d24f5c0c2947508261b4436a85170ce650a41c9903b072e502c820839b077640f4a16847b1eea16f465194310b621c145b58cb11786219c18f88d6994716c465a4bc59c9251fc19c858f24d24f5c0c294750a1e1b4436a851707260e6c2d884132902328c5e286dd21da0c7ca37c8670c2220e2209c18528ea1b541c983bb082619b47ba946f0bcd52060c28397207a09e41c983bb0736502c81d94290ce64104a16847b1eea16f4a405489863e1b9441c4e49a8fe163c9eb94750a1e1b3436a85170a4a392437a948783e6521635c83f89c930614a058023072e0e4c1dd867320821d1c23d8f7509b23924a41c5b11971392693483930776056481d86130b62329c5898cbb1792089c18f86e50c7e19dc8a483551c9151fe2c7947f20c24f5c0c294750daa145c1c983972816008ca41866d287d520e13c83bb0736061433990410e8e11ec7ba85bd0b622db4a40c681212951fe9eb945128ea145ca3ec5b116e151ee3f18820a8f3435c973546f83e602fc4b55095a4824254383546d84be1bd2a18c6dd0dbe2f2a9bfc1310b3a14d2963d37f2483184c32a458fa7ae06142c790530dd2444c94e851d0bba17642d68625277a1224197801f282250ec05e809d0b2e068c0ad8578a0a70614a3a86cd0daa502c1cb801d207a50ec10e94310bce493c05f809d06de41460ad81a28b1f06142c786e922264a7428e85bd0b5a064c23e8625133b51bc19b4625a58e502a2c7c18527ae51ac36686d5072e40f42c79431249e49041b7816302be06822c7c18527ae51ac36a940b0a2e418404a839307360e5c16c903d04f2008c81d85ab08e6189423d8dd70a160c5c4c081a1034602342c79053030a16ac21f8473133a16c490388370f2a51b44759050933b06142d5816b04de2672829c5b127ce32d24cec5b11339163e21f858f20a52676239946d133a4f9c56054778b62316a10ec185043a16aaa3ac185244e16b4a18942ea8e7089c1b882a528e31e54411546f825a025c0d2546d96e24f9c5b65469830a50a492781e5145e51a2a35c1850b5a489c23d94310bcd51a62d5945b894e068a9ebd3d707a30614a3283d10daa516c2d69227072a022c25385bd0bc20f3c0d1819303e2034aa2dc3350716516a1e8d4652852502c1cb839300460b641e8809501a551962ef946388f616aa89bc067226d51861e7904d05b648429ebd3d7030a412a9ebc5b30b625194a31818528c24f5aa33c64124c14f5e9e493d6a8c7518c60e5465a0c250fca31c18528c3145c2d6859d28014b560c292d4a8bf0dcc5df545da3ae111aa2dd04d05b60a3aa2cc373152d515e2c28b4ca8ab49148fe81a2a8a702fc2f35451830a512aa27c2e715254ee628f93b8a89b147c36b544b865240ec81554498b7e4e52a23c5bd0af9511633c8ff0a49f0e5c9278392a8870b9c35453c9879a4fea46bc615279220e423988d6a88320944204c97995e16dc64b4c958b6e3252a1fc5b10b662d6a5aecb690b6e2d72825c3bd209550f62688488a82f0844a0b543b83420694076809ca8730074018842aa86f312c2d98c58a86b176c94e5433866a0e4280bc15b202d50c60608a2e8827104ca17c4d10bcd50b601182210512034aa15c06300c205caa14c0870052502aa13c131284b167491f542389a2134c9ed54218c2a19dc32a541f87260e540448336a83b021c0448394866f0cd419b8032a837021c04281a4a0970e541c980890d9e412aa0cc3bd07e9505e167828ea0970ef4825839505b61c52a0ac3bd0e2d4f762038488a70f167437d50c380b6430a1fbc1f707ed3fe6375859d0df128be06681d320951c6619793dc8b1f28bc2098ff90b1e1c642d89386a80f0cbc1e68392a70f30b40c292270daa0e4c1e69386a8070cbc1e683909ff328bca0185b1133b2c3c65c8cb1044e3dcc10e899d161e104c65b8185253a3dcc23d85a9194609e436a8393073643b404a88650e8e1e3c1dd8ff91859500e2098a2f1956333ca0185b71925500ea01841f18dd500e58e8cd50c7e089c4de837110461e540c28f7308f616a413c86d51ff20e4c61e83b90776410494b4a39a80616c42da8a38a80732ac2dc8a44a7f70cbc37593dca77f13a41b888dd200128be2098a2f094619ca517c517276128b621c8ff4945313a436d867d0c8616fc43048f1876e0fd2474c16907e91c6661e93bf2705163e38c88f088271894a018625082619b4474858f11d216d42d98a2e8b1f324c2dd8a448827189420985990c06131c9dd84890a2e101c29944138b1e19b4209458f8c4a145c33693bd0b1e11cc4748a2d11d2)) (q (ReplayFast.packedGroup 6 0x26fc31e86d5063a26e44b792390c2226b437084390a961d8441586371fea19d49ed89c2a95f0d54a55d4b1116652bc97e891700ca018413a87fb0196032406380b900c60d44a55850b06161ad41ef88870c5239c2a58c8b3295e4bf448b806500c209d43fd80c9018e019c0318e8306a239a41ef830b12de190c4df54af9166032c05c806700c6018401280170c9252b44b7850b1cfa342c230846b1cea39fc2ce842ea95b22cc32480cb0172142ca55c96f004a005c95f8439085e3f5c4d654a98aa220faa53c2e307e54c7e16d821f263d5296835823ea4bf1b6c92f47d9896a1f6293bc2c124ed0ed60da83b4a9471bac97c480580ba20128f3c2d523cd461e16191869a23016c68854a186a24d72a4fc2bf0e861c9c95d529188c200f4036483f8fb21154816883f0022000c948549d80fe10c2a4dc6e70e260b849ba5499846a0d12215c0530855525e07d90e8a92b166c29a43ed85ce0fb290ec68b2439524e11a902aa92311ec2d3548fa9161c5438b83f507e6523616a92a8a9170f1c1e280d2a703166c9c05489810e022c2d653f99d9e35bc9fc8d90a6034cec9c25171810e022c0609171260152060a6836e81d703ac04e547f82da069a762cec51efa0fac7655437a86e16c42db8c4ea8eb07dc1fc544d865e1a32378c6f1289951c60cc946fa6d20714927545b84f60a8294ec1312499325e94e8c96a0e3022ca2d4f5d825e41c2778c1d3072537766ee8f5d1bea0a747784eeb873a0e126eecddd05320a7c6f54ddd9bba0a6c775546b87420e1257bcaf50b622bdaa34c4cb0bcd0a461678290a8c70b3c1465101819a4402a2fc2110525516e2038032a8af03441465455828a002440b545185b20a52a25c13b0a721b541a3543b85322bca27dc4fb248950c6170869aa853135422054118aa210c2a05ca930b622a5a9fdca790b6229f27c1c27b15d1356e6ad8f83089e3e1a9fcc44d1af54f5e0c185a8a58f2a842d88aa497230e845c84a9da7064962546c82f0ca92a0e5418a8d073a2a72538d2c714e229ca9e4d1e102dd4e967be8ef705323d829d1c36f271f045c36b538b817a02ec1ee53858de24e2a094c12900654e0e195832d00654cee198933aa6f307440ba533b866600ca282c4cb0a094bce68985511afd4b1e1d183a715094ace16f82529f9701747e550f981c647221c3c3a10e0a43e41c3529d8b6216cc64541e5830607940d05297a6f2515c5b3457782aa15dc2bd851f088149a60aa8368a43f04bc1a552078daa0daa5cac3a107462e52762c3e507ce3b128d7ccad1982160c638455380be154a8cacbe5074e2e72889c1c70bcd42560f893a2a0e729bc9c78a9ca0c70dcc53e505387424df2828c3b9235d412e9138f752093148c2445045a8be2d9a73bce771a12115473a5041a4ea0682724c1850b59328e05e80bb07bd2f5636786f6906f101422148018f1e0d1210ec095043a1b5441b8bd5030a16b440092e303f6489c2e985cf27c12f5633686d517aa328a41bc21d0ce61b5404a883703f60614a2d85ac906f1b545ea832f0daa02540c292270b5a174c0459411019220da5eacbd50129328e19786d5012a061491385ad0ba6022ca0880bd03ea25aa62ac5b716d92f562e89226879f19dc9c243bb98622dc41b98bc8843b0f3c1dd821d030a02540fd940b072e068c00e92b307f108760c2839717aa493c04a818528160074a1d8393072e0b6481e8031004650a410e81f50b9e5154306848902be16b4366836e97ab025406785d3232a3dd21ddc3cf07750f26a3882a687770eec0c2946907260f241e58bd4877706141c983b907762f56a148095030a502c822802301a611ec2e78f74978b167c3064a5ba13a4db2517d21f0e25214627e84f701a50f3e04a9429030a17441c9940b27f23dd41e7802310a24114a3280d2937b16c4615499d8d4a436246bc185072521ae018823c8aaf21ac2ab476d8ff21db23c7c231046e00ca346c6f120e5163e9d9924088270aec99d43f7844e296a1e8c68d20920fdc06942a38842107c62a40958b1e0254151942719510a8e151818507a2512c20943d18b1e02543368cd1054649a45e98ccf030a412ca258cd316fa1b7c33c831f20ca06148258cd3199e32f4a3585110daa0e4c1cd870310ca185442742a385460f449e488d68af34bcc42042a38b1e025461d8b1b0cda33441738ccf030a15e465e83d127920cbc9fd8cd3072e0e6c33c86dd04f21c0c432886d0f1e1f3415183ed011a4e921e8c0950b1e2f4c61d945106e62df204ad451012a0f44209c185209619cc832841287a302542c783d1030a412c832946b133a145c655499d87a2163c04a926917aa06148258cd70dbe4104a288b7f063e26f465f946b0a221b541c9839707360eec3a3847b1eea16f4a379062812b163c1e88c3d28a22dfc04a899d11ad02562c783d10af232fc0c28c3d163a51445bf8227137a19b466a82e7145e335ca3586dd0daa0e5c1c9827905b20e6c04a82a106e61e345ea900507961c1494b85bd28c528be2c783d128a22dfc4ced3c92705235e2bc90528c4b1c8c40c92e68bb3025c0d341a58dce06940d181690ded0f4683283d08af34a742de81930a3a06143748625065e1764a1a85dd22e2444ca0880bd253a176428e81850dd218948898597106e4ef42448579003e50ec04e9050906f) (ReplayFast.packedGroup 6 0x4421e496f92de3c9a1cbc39703960e42aa8c6d30cbe4d4aaa7c3a107462e5aaa6c5b10b6a2762aa5c11903152e461d18b9098032f24600839d186130166028bd1073a30e27bbca5f1eee2a62aa4c455089235caaa3c45f1fa94cae00e8031085d265609d941a930b04bca0d497f930a26542d9897e930b16c42db89849c431b542d64195832a38828b8c0c522e121e691e887910e52a36a2d827b151a1e32857c63d08b64caa0bec6eb0df105ee0bd817d215d55163168d80aa87030c060887307ad550637d816b24af495c37a553f9b3e18746d4553d8116021c36685aca37702dc8dd52eb818a030c045808925d554ee04580870c7a16b436686f4a47b0224043923c941f08d490f4a0daa76283c2d88a0caa7716d42dc8bfaaa7300bc29194db8b5a536c2d34a15985216d450a55378b6a16c451b553588f6173c2d349f78c8a27daa99d02b20ba014414350e1a1c2078a866c35521e90aae15590ccaa6317cc0d881e0aa5f2cfc2d88b42aa5b4db431c8223048a09baa95c66f10e554a65bc84e9169d549e0b1836caa4b16c46195111a2220bcaa09d4131591548e25080f1098e141aa90c1fb0c0d427684e861e8e131c24524508b81d2422aa3cd47924a10a1e143828b0479547e2ae843eaa3b0b74987551b877a0fcaa8cc5170a6a4d5e2d693570b4d545e10f828eaa2b34d422c8f02a32700748c9551389ca3bf2980d301006554461e189911c3a0fd41f9948d89b25232778c1cd1de10f3e32183ceaa1f016402d805f1a1554360d981ab19fd539ea7391148e0b4f6c8d6904c8aaf1b742ab87048b03144436e90ed0b7e16042ab40eb808603aa922c04d2489542e0298532aa130e9c1928382aa0f1acc6eb55058c7e540e33e86db10c1540604482db292d481e3669206a9ff1a4434a84d90e2d53f616d8294a9f7132422254f9a9161c5aa7bc41d0c3d53d632486fa9fd3180c07d86069e8f3d1c7a28fd10c663fa27a3d4f51e7218a47a354f58c5a18ac7e94e2584c25362710cdb11c42064471254f39b4253c63198daaa9df00ec03641df83be1da43ce4e639cc6341422c8e60a9db1c9c17554eb85360aec17554e9843e40faa73d11105d54386870806aa9cb1da40f054e38176033c28354e1822e05629eec4c727b9537e23985a6a9ab006ca6a54dd864a0e12a6dc1cd031553661b083f09b83020403f8dc0a1170b0484592768f0b082c14c8784a9af36946cf87831b455356017842ca9a703d41fc50f5835a43d484d54d181020aec14c908ca99f0aec17949ad86aa26b2a66c04f095a0272a65d0d305560882a64c21705ae0942a63c0f505a20c62a62c23b22c20c9c0288346a98717442d454c185be095a9dbc5cf276e169a390c5130e4113c625984f0a97f015412054bba19e0d12522d383006604941a34a2b8c7a4bf2502c6ed0bb61c4a48dc67d24c252bc40d839b1086246a4fbc4e5083a207e35388dd0c3d1c264ee8a19140a207c3848a46903f0c2c32494bf24491c2633e881f05c60bf44f494bb145619a45218a450c7e27dc38454bb903e0b8c33e8a430c2218fc3548843103652ec30f481f87e60e6c9be8869103e290aa5fc6fb02da09daa5ec13706954fc6a59925093ef206c41892e72482089c13d89f72056283a502ca19140a291c185922527e219249ef86fb02da09d416e8692940b088c502839b295e290a502ca1907e609a41118a05148552ee20e8a1e940b4bf450294b9a4be0d44a5754b7873609141b554b5905621a2a59c39b294d207e33e863f0c22207c41587290c3e3fd43538449143d52c624385a6a95f4df486b936ca80b5014433539781d212dc8464653a72e194aa56c05520e1507e031941f022600caa55c1c1031545460749150a15b0714856406f80b201ba99fc23920ba40fa996c355227d4ca625a85472635456607b806103a6456291cc08905ae034a8c6c4bb080210f2082c105035605fa295c0390a553b1e0dd918c8a0b03dc2fd85049c7f3b1c76185511c7d268e27489a29ea31c442d449a3887239f41aa8f3a915b152c4768193204a16743fd85bd27b623542d885bd27b61fec06580c900ce263c4b19329121e3d4445693df2472268a994c963131e032c0648067004a005c456864911ca10bc91cc695087213a4334897b1f6d392e070806c91db392c2a588ed0b3a4cb2725c8ed0a96064c2ce89938b7e392a48bc037215523b637b8193122e3d5c2a592390dce1bac374899306e623b291cc54b0b7e245c7ab86e70dd623f41b989249eaf152c0c986e70dd2256c2df8948910b16c42da88849cab19bc04a4e4b8b62269a4e1c64d0d2926b61a98f2092d3037c0ec90e100d9245e4d686e903261b9c48b86f30a96019c03089691eae3d44994932b1da233e44dfc44f1f85245e37580c700c601840108017122e19624b4c9690b7e25e24dcc06700ca018c7398e4b0c6639a24d6c6e90d9a1b9c06580c70bce169c99f93b0932724542df892492df0d4c1a88e54922f05cc0f9813e9167019403187e18da61b2c1b7472386421c8a2a5c1930b7a019c031896f0a961f844d686e90a3a15f22a5c54b00ce019403180611a02393c22d94ad1cad1f862a5819300ce01942a885451e7a16744c9896f00ce01940128017137210bc3f0454b832616f4459806700ca018ca5594af122e1bac9ef92fd06de)))) (q (q (q (ReplayFast.packedGroup 6 0xb6c6d08da30ef655ca941c40b25054cfe032911500d6367c01a820f007a00cc2058da8a233017c259808301ce4cfc22484511b5236c48e78da52b5a56c440b87630f2e569c2749118ab6306b49c5c1651b314cfe073840100be12cc041806127163694ad6933f0fd21fcc86581af036206b40d58da71b6636646cd95b12aba568aad8c08709661a743518db7204e4a043268478ab5f0d846d055a58fce4d529c5c4dd08e6473c257929304da2a7a99fd0c9231a4cfcad28db2a67f56b4864918d0a7a438c0ea80612b5e06bc0d681ab1b4e36646cd808724ea0d341b08da10c6644cc124913f1b6e367c1038da3233e1c44813804704d64cfc1c79215271556bead684b30802039c02f8083102e44143b187970fce569c1f5847509ce0bcaad5c08308a636d42248da9239e3694ad695831b3a039c25a805f0362205cad555ad85720aec15e8da31b42085c1328252ab57560c6ce85f3036211246d484531b6a473c6d280e72b51565615e84b500be03a426c84d31b6636b404195951b3a06c42f988172b531d8cad3c3eb03c156962a885431b32568e0b28db0ab2b020c25a805f2b06565486490cb037655f2ad0c62d1b69567eac1805f1b4a03a401d806d0e561f5c858959f1b420af41048633049236dc1a684d909a636cc6d692bd231a06ec0db853d1b3249d46cd559fab063694074803b00da1ccc393872b0fae55fc6db84d909a636cc6d6918d0aa2150c6cc959d82c636c2abfcda501d20b04ab786a325a60bbc14c8da2aac705646cc535f803a00c410d821926be085c11180bf01e603dc07a8da5056e085c6d182991b6236bc6ce85f70062111c2b2860b14ad4d7eab38447017e01e280ccd9900b6368c16e814700f2035407980f51b3a36941f581ad29a12956107825d04a5051e260957f1b65004652a8da1028e004415c80a5015e02cc15d82bf058205246d18da71b6e40b410b8731222a33849168daf08a246346d6866109a60964a1883cd26ed051e3ed87df205a1cd49859561028e05246cd8d9d0006028c0dc81bb010e01ac6d38db319c20b742bd91591b6a1ed6ac48dae802329546d087b519c2038422c91150e561d240a38149002202c421e47b58f6a12d422880e9087a003485f8d9d0af640646da47b59b5e48b405884c3098205246db8db30ea20b7cabf87b5266b369c1f28378a45b15fc98d8da900920f6c1328db508ae463421e8dad07f64cd252ac2bd06aa18cc10491331b6e4d7c3be8781216240b43ef872b261655840a381491b3636740088003014606e40dd8087087a01ac6d38db32b06338417091591b5d1f762bd8da101e605b4aa98db11b520af41aa8a551b3e45fc6d793290fb61f748169099028e003e007824894ab0d54104913326be1e043ef931a8af70b8ca638db701e6018421a82df04ca4b4c1298257258605b46d180290662367c15b8db102c20a646cc854714aa15ec813922ca98f18cc6d082652b2605846cc94c71b4a18cc6d0816d1b62130c07995531b52112c98d87db219240b43f99563069a0d4c6d382dd264d558e030814702924a1c0d481b90376021c6d38db305ba45640698daf09a2558c8a854c7ab26130c8e78da902da36c4225931b0fb6432481687f3298e566e3198da0a98f473c6d4826d01e6531c1a690f0a98f03cc98581491b3606a405181b90376021c89d8da71b660fbc26884cb298e36b46d7869d09e15666326927f1b45565e89d94f2ab2b4634ac9d57d0a8e1e629e8c0f300c245940698d99038e4f42ac8c0e300d9563e15f8da6ab131e6480cd53b01e6560c03084b500be562400684011b5a5634269862d0876368416f80d30352071c0e28db31b4e17bc80c8da52b1e1d4c405858aab135624ac6c6291b6d5626ac184b52b1210f42a3957cab1354ec079958300c212d43ed90c9205a1fccac6958f1b4a5624ac5558f81e6018416a948d255a034c8b28db31b4e07046cc928706a63b1aac6c7db1012560c26c8db30a8617bc2c5558b81d21a9427a55898bde36cc0e380d32b0f0b7cac2c62d1b41560e22a845119c21e660b68db08f170a6417742f18c9e0aec040927f05321e2c86887cb0f32441494483a505e14c9e9938078a1e309848788078aad742d46cd470f80aa06a40d881af035a06ac6d98da71b32366c26585fb0abe018c04381130bce49d438785a306ba0854ab555818102020c6d18dad098e1d1a9eec49d27b91a5e265806101ee0b8438890272a7636d435885070cd21a5aabfc4bb096a36b46d7808b22b1429633690a4aafb05846cc557b8b4a36b2abbcd9d035606c4abb5579837a06d4abbd5731b6555d60d595738b4a366aab7cda52ade55c63148db4aadf03a422a86331b421a8c25a825f1b3e00ec03687350ff245442d984f4aadb0bcc1f58d9caad7102c01941dfa2f20fa40d781deaad312e407186a3237e01ca607cc0f1ade11547df4c0f8892113c6c34beb97b631141ce8c0e97332e645d183a717d52e661d183a11731559e2b0855b0dad15962b2856b20f138ee71d8256aacb037c0ec4e3b8d2609da24ad5631c7612546d75563893212346d6531781c64c5c2785561835a557e2a38148aabb12d42fb845109e9556e00f8440aab3131440b5557891a13c432787f10fce11daaaac053027d13c624684f0aaa7012403c5289858e4a22793c73f1a22) (ReplayFast.packedGroup 6 0x557c3a887530f921f7c1d9931b0dfa12c4ae448d3a0ce4d3a2bdc0f30af6368413287ddab961ed600f80788af703cc80e8d9f0af6234c6d394a10efa1ecc1368da507ca1e661a883788af7234c6d3824501e605b4aa980791b6236a40b0801f1b320da48e38359037236dc53a845d1b5e042480542ed8af6368417695930fb914dea638db70f3236843da826d1b4a14dc26695951b5d1ed6a638db72b2603cc3da8da50fbb1f74abe47b585c20fbc883479981e64f4403c82dd038a03cc03082651b6a54ec3cc80d31b56563426687b4a7a30b740e2806100324f441328db50f3236acac48daf292e56329e8c01d05ba094a3ccc06101e60714a9d82dd01a613246d784d71b6e1a7c26a8db3096218f49e88da50d7e03a43cc84690bde13d43f9882d0c8e2954a9f8405009210bc221923318e14f4607982dd07de09849a548d3a8aa14da176c0f3203a367ca5090e30f361df4407902d04da36941f283510592531c6db82ed1b46022416d88d3019e07040e193d12ba6366a469c2db011203cc03095011b5e565406942eda98e36dc079901d1b3e0a6417682eb0d3a028c05380e92b2636bc266850b204617a42e28db28a6f03cc80e8d9f0412091403081c51302368c161853704da369415b95e5053209243bc877d21a240b487d837d2bce36aca638db705c2034cac980872a86234c6cd81552ba5579e03080f31302368c80e8d9f0a6e09b46d282c3041209140e295e504921de4868927f2bce36dc32795e9a49236b229bc06101e626046d182c3038a40746cf8209048a05b4aa9807902c236a400c801f006a366406992ad06aa0b846d282b7049236dc14c877929e629443b88447045a14dc20f8a52a8ab51546d0826524f951562678dad099236bc26a84b100c203cc0e295e71b6e57a46d291cf04da5152af4c2cb01e640746d680831b6636bc0748d9f041209140b095e51b32092484c9308abcf0b848e384d70056034aaf2cda106aa55f2af1c381030144a63519128abc30adc14c8a50abbf06b40d795db9b324e3e1b08da6a6470d840ac8115271d216e02c885b102e36640d581af1b36369c1b09274a26b03d4670803b01f2367407e8daf01aa02f40d695db1b4244d425984b52bba36b46d58259087e0d3429e932300d544d606a80f519c203e46ce95db1b4206b401d8081017e02f489a8dab2bbe09641a6806b10b61cac16287491b4e05241ad83630a7a517289ac0f91b3a03d467081ad0102016407e8daf01aa02fc05d8455107e1544a77853d1b661cac39a872f102e1fe4adc82c71b4e36dc8cf87110d3a44d42f355df806202fc22055dd896612d425b8dad1b5636cc2b2843eabb706b4161916ca21f0aec14c94e7221e43eaab1c53d0aa2558aaecc1bb036236646ce81612b3e33829c4c02f005a021c16e806504b2471c9c49313a04e467c3339312abaf1d247fe834d06c205246cc55d588b636d2ae9d30b1b3157462b68db2a24312dc89055cf8cc216b2ae6d16d1b4151560b68da9095e4a4c6d88a9f88ba2a7a084c53d059651543158db522fe04246cf54558efa40b41aa81488fdf1fcc3f790bd28a9572e93e8440ab9318b434c86b31b69571603080f501a553661a68361216a36621d7c6fd069a0df41e68da707ce0eba3ecc45508b236bc2fd8db08b971f646d985cb0a8636c40b18d9d036242c42d0834d00b20354a6c8da706c2368403987310e6a1da43fc95c52b8f205c0058248ab8b06c406a80bf017602e485d8daf0be6076c2dd84eea9b306c43e185a1029a0d3402c80d501760f9c4b495bb1b4a03f46d785f303c2442c3b3496980fe02ac0008d9b075a25a41be8a3f831a062a3ecc4390b9736cc2d0805901aa28fc3ec84551b5e4a3c07e8d9d0b9636940d88dad01064af4add82bd2b5e369a51fcdb3101a17a40ff8d9d036217122e5c80d0fb2113c22a845b1b5236bc6da849d0a061ac46db85cb1b4e0d84acd47d982aa16843ec8d9d0362035405f80bb0172154c51f8daf01fa42ec6d28da107d653646094a3f8be6318a3ecd28f03e207fc0b184551b6217bc2a18a3f0fb220242dc8588ab87035403955c181fa36bc06a8da925221cac3e79354ab7b17b40f055bb835e0afc40b514fa29e01caadcc081058a432aad9c3e5267e1cc43d9837890bb1934a6b45a182a2018c1a684b10ef633842d08db12b7621746d584bb098656cc6d68db71b42022c16f80d290bb055425884448b430554ade877b19c212c40aa815100c653ec6d595b9098212ec2618db31b5a36dc2fd885d0116179c6d086ef0b420d7c16f86d701a6396432e84ff29fd1dee0b2877a90bb01a405880b3096213740aa8151069a56e46d395c11b3a05dc1f385fb0bce1bf41d987c50e5e438c42e55c180c6058c94795b31b6142ee15e82c31b4a42ec6d155bf899a1c442fd85e6ab7305540a88063096212ec26084c31b5a36cc6db808b0e22409c2f385fb2b751dee0aa81612b7236bc3bd8da706ba0d94adf8dab0986051c1708db6ab7f475c80555b982aa56e2addc1552b7605dc07b95bdab7236baaddd28f2b7312d42598dab2b6f10fc6d6477b8ef656d607b8176ab67029c05984b108b212ec2618dad1b6e022c06982db1b4608343bbc2490eee01ca3bdcd9d02aa0544031834d09620f9ca7d8dab097613042618dad1b6636dc04580d305be)) (q (ReplayFast.packedGroup 6 0x9f41e58ce1264e096c12f8da51b6a0384ab5872b23f201cc6d4846d08b6564c6d753278796338413e8d9f00764c9c6d282631b6a01c4ab5872a80e301ac03880e308ce116c6d795bd9b52564e80a8daaaad70f2c1a6874915e63674a6395bc95e7070c0e08af2a64f0f2c670803b069a06a4070806b0e561f0c3a48e99075a369a74cc1cf03962bceab58d98875b03841f282bf29ce0eb414b8299264d0f2e13e834d03520bb4130825d02a236746cf8d99020e36dc0b883cb0ea242d40a48d9b0a7a072c9528da7086e36aa1e5c27d020e36dc6d283eb01ca367c126834d0f921c9c1e58da715e647ec74c93279b460df480343cb9b4a033c1ea83cb231650c434e864d05ea535c14b903e93a311146d5427d93a209f46708151264d09f6ac989d10386367406f805903a236cc0e48d9b039e369c0d480bb019a01ac39587330e5e439439395d304a25324103820f1b46367c74c95b904fa369426284b7052e0c546db86b51b5d574e0a889d0ab27033401d8d9f041e094a4e8d5930176007403c89d1298e36624e8c0cd04a636740e28da70382366c06780cd018e030410c82171b460e641c081ed212a2a2c2da89d0a64f02ec0669326ab7b05446cc5593819a094aa9fc1d1038e4f466cc9127a98e36721dacdb32a3e36b2083c107038a4f446ce41078352369c166810705da09941308d9d1b6a36941f486a101ca0d4c179879b0f2e42f43e190b50766366c37f953e820f369c670810700020024050806b06031cac3a491e8820f33846d382cd298e36740e081c71b3636cc26283010076367c12d810701c23692180c1c71b661bfc26281c1250e366c166805b0352033c05d90b701c2038c6d28daf04c636d41a991e90ea240b43e48731076a449c0388da306fa11bc10b94631b620c048ba53d18396074c6cd8db300fe4f44984c4c504ca09846da8da505821a8407283eb26121c9c17953d183a636cc26281cb1b3601fc0d480cf19c2037ca2a941127a236aaac4c07f0e4955f685f80812abf4b4c6d1553f839a36caa98c2a90629534635082f2a98f0754a4bc14102dd041e083807f03520d4c3925455819e02ec06382c7059a368c6d38981039e05ba9e8c07f293a455429e803d26f746246d44023842e368c1078d9f0a7a00c40148023269e36ac2a885471b6636c426c90270e22074c89a92c12b7e03fa9a7c4d7088d4d168138db2a4f7073c0ac5279aa760ae407e913b10921334918d58d1b5545966da84531b320d348b28ce101c605bc07c80730e561d2485a8d9b24624b346cf523199c20b44a9d806502de076c9bd516584c203d493c82612689457e13082d122be094a8a3c0f922c9076e25a803b08da564439a87f901c6076c6db869f228d076e25a803b08da564439587d709a613646d68db3231a150c2a88db11b3200ec23695910e621da407181631b3a06c42f981db0b764c620bfc17f0b7611d28bcc0e32a61439e26e826504c6097c6708da51be6367c01d90e71b56115425a95910e561cc487287cf0ed245e4acf84d91b3a36cc0d8913d87d644f28bccda505be1a54326927f1b46375c6d6840108f1439e01d84dd09ae404c8738da90c9a1184ac8872b21ca1f3c93f8da31bae36b424a84b307fe11da8b1c69f0d4636d41318da4a1cf0b7c26b8694a0330994ab847f5886e369c25a84311b420b748b187f51b6e18a46da826524f51fd625a84311b4205043fa8da504c24acc969801d20311fd625a9163086236841768d9d01ce06b402f806107d653448738da30fea0224969902704ca36cc6da85f308a6562a8b1c4311b420bb46ce80e7035a017c07a8da507d653448738da30fea4b4c1328db508a617d4ac5443185da367407380610c6618b46db8db5223236b421880f51b4a0af41f5913321ce1df2218c4d301160b8481380d31b66072c2a88d9b00fe201c2188da3057a541c6d25107886e369c1768d9d035a441c6d091170efa40b40a485511b661a5c8acc6331b6d445e07b80610c6644cc89f8db705720af46d1862d099a36946da87472b9209b41e39116a20f0bb46ce81ad05ba441c13082651b4a36d407283eb2a7645646d98551029242f43b395bca20f0b7407b927a886f10dc6d7900d80be0bb46ce81ad096a039c7bb8da106a60f9c8739107217a1d9c806510785da36740d6805f0292426c2a88009250e36cc05a8087039a0afc1668da51b6e03d48b150e785da367407381ad0ed240362fa81e09eef0d4c10482c9049218763be90e3205a432c004909a886f0d4c1768d9d07ce06b421b8da104120b2412481430efa366c81687c702920ecc29e85510dfa36cc0e685fb28d110de1768d9d073618746d483db04c209946d283f1086e2bce07283e7035a0a5c8bc879d0ed2234e0f085b503b110de6da835307ce10dc5d18b9b0c8a215c3dac3790f661e7221bc0e507ce0e6c0d68141086e368c803832f0dd60db221bc05f0532534421b8af28c3b03dc1a982ed1b3a0f9c1cd82230f6a48c430e826521ce0fc41118f7725a60ada30ec2ed1b3a0f9c1cd8db5089a18745538c1704c20fc23dac2ed21e20fc45398b9b04ca11346da457b86a63662008c547002114de3da900c85db05b437d80f30af636aca6385371b6e369c1768da504da473c16a86b302da36a418c8db107c6234c6d082c906a205846cc85470372) (ReplayFast.packedGroup 6 0x36bc08380a70b1233841768d9d00e236cc0e881d3039a36646d38d9b250e0b241ac807f0e4a137c2184071801e36bc2c48ce105da36742f984b7020e008c6d0805d035201c46cc81cf0392369c6cd82c900fe02d43b4827080e3003c6d784b70b1233841768d9d020e01c46d580231b42033c2e281cb1b4e0b241ac8445249214f46d68083217d17160118da10b1233846cd800f1b5e0bb46ce85f3096e01c46d581a9019e46743a98813088a14f42e24589814e003c6d780711b56033c2308437a02636a2053c00f1b5e029c2598dad096e36cc0388dab086e547c6d84437804636840078daf014e12dc6d981d31b4e07446cc8359038e36740e69287020e17dc218c3e721e9029e0078daf020e029a138c3e703c1041e07180e7020d054e1768d9c814f029c0a98ce083830844154828e82a70bb46ce80711b56008c6d080cf08821114924840f0a7a36b404181531b3220146d381cb03a616ba053c0711b5606a406780a7088249242028dad1b52020c01e806e814f008c6d082c9048e369c8868e9880e3008c6d086331b6e003c6d780711b32070c6ce80e7096a07246cd807f0352008c6d0805d039e369c16481d11b6617cc0538ce108aa448434e80b5101e033c06686990dfa171a053c0711b3205940078daf00e236640e18d9d03a236cc2f98db10c1611442a1815318c501c60078daf096a008c6d081a9014e367407380710aa236cc0e981cd1b4e366c94382c906b25622038c00f1b5e029c6ce80e7096a01c46d381cb1b3652740118da1057a36940388da7001e36bc0538d9d096a039c41f8ce1004636841338d9f06aa10c2038c00f1b5e029c6ce84b501ce20fc67080711b62008c6d080bb0c5a36d480e84371b3d029e0078daf096a008c6d082ed0382071c0e28ce11b3636cc6d380e30aa2214a038c00f1b5e12d40118da10a8e01c46ce82ed038207146708d9b1b4e038c42940718a8e003c6d78451096a039c2fb80710ea61fe440584ef0b6e1622038c0231b42558499b9324801f029c0078da500e233840118da104e236640e78da72942099c6cf427184e201c4670879985da05040b84271814e003c6d2807119c2008c6d080cf0176099c6cf94a10412369c0e78d9906aa092488b82cb1b5636dc22286b50b2a142a053c0231b4206a4067877d205a09c46cc80a706aa36cc0a4853d0aa22742138c1cf1b4e1df43d9807119c20bb46ce80231b420d441f38378801f01c467082ed1b3a03940118da10352033c05d800f0a1617a41388da707d207843b387b10f3109c62f482ed1b3a03940118da1039e072c6cc928707d64332007c69d00e2003c670414385c609c2007c2ed1b3a03940118da1057a06a41f582f30f361e7485e90e30ed207840538db30be236c40b28d9906aa003c84d40a783a657946d34071804636845798da7039e072c6cc8d9b00e240b48ce407180e236d45798da703a636cc0e581c51b3a037c0538dab223e366c03f80231b4201740d48731222a367c0a180b4a21336dca9f8dac8287008c6d080cd05860af40a140a795e6369c0e58d9b00fe07146ce80df03a636cc0e78d99250e01c46da80231b4206a406684c10aa24ce47e59411205a369416187311b4644540538d9e95e701c46da80231b4206a406780bb05922bcc6cc81c903a2070c6cd8db31b3a01fc06f93271b4a1af41f391090ec607842f4850aa213008c6d0805d03524422a9fc40d238d4c9e5798d990386367406f81c91b3601fc0e88db300e236d40d480cf01760fa499381e10bd2142c0118da1059201740d4869d0d62215c6db95590f2d4c9e5798d990386367406f81c91b3601fc0e88db300463684164805d03521d8c884d455102d2bce0118da106b20b240d4910915e6367406f916ca2131d4484c80231b420d640388db503520334361935d227e03846cf81439b463694053c2a9221101c60118da1014e037c6ce81c3038207146cc8d9b1b4e0d645798143205a00143988070814f008c6d080a7256b18b46d5510da14601ca053d2491b5a4c9c6d980a7256a4434a63d0151b514ad604180231b421cac3978749256a369c0e781cb1b3246746cd421f843e0a52053c0a7264e36cca2ac4c1097a57a46d55327804636840d481d103a636643618da6a64b0d646d3511f897a57a213ec46708b656f2011c27d0352564c3a4911f1b4a098467080232a7e01649938da71b661cc43978769264a367406f83e703c2531c8bc85e91b3236bc0e48d9b00fe4e2c35a8db728aa1314865538b819e02ec2855325838615ec579511fa23e0f2e07280e1020f36741768ce08047564c3a483cb04fa06a40e781cb1b324a1c08381451b6e008c992511fa23e0fac1f28d9d038a369a88fd5930e9209f40d4911f0f361e743978769264e3384176825d1b3a367c0f0938b2ba636aa9c5d3371b4e57949c58db2abcb07440e68d99250e47a29c5c2ed1b3a17c46d884372715574e1e580cf019a09640188440a23f0f2c13e95d31b3e3ff46d182bb223d574e107825f264a36d4a688db6a66f06a40e781cb03a6366494393371b65564e1e5827d0e561e5c9938ce105da098412e8d9d1b4a367c7fe8da32ad70aec14c90b2a9a30b04a68532784fa4c9c6da826304be36946cf80e122294c9e13e93271b4a096c6cf803b00e14c9e1e580cd01c244543498d9e8797))) (q (q (ReplayFast.packedGroup 6 0x10046cd875b19c209746cf94d900221d2c6d887e7220e10bc23b92931b5d1d6e84d90ab205a00ec3988d9f00e64b0caea469b801e4b3413082631b3e33846da83b324f236ba2e3c2cd1b56005415c802d05823694129830384c655c2166c0ab002a00b41818333059a369c1b085c70d3636dc1638da30cd640fa34dc02f269e14849c4811c859b0ccc055802f059a0b146db8da30cbe4e149a745c786fa0c0c1a68015015e04041b08d9921361d2c3aa917709ae13546db8db3058e4dbc6d1838f1b350c368e38db68607005415c90cc815700540558db7058e368c1608da5055a40f217bc303029502ae00a82b9020200b405584cd09ae13642698daf1b5636cc6d68259069a054c17b8d990aa23b1c181d02f23190bde016801505720964089811706ce0d846d3931f222d054e22a95ab19c102ae00a82b90042009c016800f01a602ac14a8da30576369434a830d04a502ae01382b90042003c0698015005a096434a82530d360c341e6958f1b49005615c8021004e00b40078da105960af41618db71b4a368c00a80ab051e0bdc34a40ab9b420b0c6d182c91b4e02ac1c782cb1b6e02b629295ce8157368415e8da5001e009c15c80152b8a33841648da700424ab46ce80d3215236bc1618da3059636dc05980a5005e00b414a903f0cbe0c0c1eb922306664e1438890911b66045c9a78d99295236aa00ac0211b4242a46d782c31b460af46d282c91b4e0b2c6db80a505720404016800f09b236cc0a9801507c242b41ee8295069a0ccc6ce83e30cbe17cc9d1836521ea366200ac2cb1b6e134c6d684d71b56100426c8db3004242a46d782c31b460af46d282c91b4e02cc05680ab020200bc00d802706fa0cdc1c78d9b26de1d5c3ad87eb08f24d543268da91d2a367c1048015007633848e795a082a70b2c6db84d31b5a135c6d5840109b236cc01090a91b5e0b0c6d182bd1b4a0b246d380b3015e02b405582b9020200b437e868f051e0a54154837d071e367c6cd820926de1d5c3ad8015102600ec2e38ce10be6054a854c2cb1b6e003c26690baa1231c3432f86d68437375c6d14219a12215946d982190436559c6d88217006200742208db71b4602fc2678dad0cca193c8548ce104ca01e2854c5ef08d6478c63750918062110a803c05b00ba56bc6cc4a3f8972130c25f8daf1b5636b4045884890c70b5490e80d3063213644c8427d9b3a03546d2806901fe06b41a682df001e0fac86387c9075e218c84d902d0e6201cc88a827d1b3e4b0c6da4863835a04040019287147e440a1d9c03b020e01a400782631b6a54ec236909100da44ec395873101f20bfc18487c3101a1da49e88d9d020e01a400790a91b4e06bc1f3917910c607846d98db10bd2157c2f386fd221a0d341d783b3200e445e1628da2a21b0b7c8f090cd805a0962854c2df001e0d848988ca31b661bf438684b7036217cc2e4853d2646086c12c509189ae076c6d550118e621da40dc83e7239640262da81e09d3312e416690ca9a2318cc6d08c4f84c64b4a579c10709ba36b424a84b309dd214e1768d9d1b6217dc26e85bd0c16492426e84d71b5a11042028da9095e4a4c22e8c4e9017135c00782d52b8a0064a9d884d1b692016a9d8db48f330b5487445c58986017c16380810b8a06f40dd81b70362369c6cc8d9b1b3a0b4c3a98087228e4d343198da104c6096c3c3cdb503b6367a2e2c455020e130c02f82c70102205c39586331b424b342e2475387c6041c1f78d9d036242a48bc469790aa368a2e2d4ef1b3d09fe083800f04e2338422a85c51b420b4413192cd25a6377c12983151b3e368c26c84d1040e0a5c01d8db71b5a0b1c327827f23021e1a2e2c27119c212d4083805f001e18cc6db84d905aa1a548cf864d1b4e171456b80d31b46021c10690091b35171616480630b1336640dc916c84e3003c176826d1b3a46ec88c8dad09a244ec13895c48a0b0b548ac41cd85da367488c8dad09a2022c00785051b4a03d489d86b303991416ad6869d05da3674ad884b5020e017c2828d9f203a02f40b292c307d636646d082f306aa1e6c3cb90e32b8d1416ad6869d096a041c02f84311b461abc6db86331b420994969443181020a6486c40a7899603dc0538db10bf6142c3368504814f03dc26580711b56018400780a71b6a54ec0699587246236d2053c0f7099601c46d58061001e029c6d2826d2376034c89d827185aa07368ac8da0814f45fc6cf80f7099601c46d582ed1b3a039405383db04ca36841f586331b6e1a5c3588da70a1606bca5085e929ca1df2053c2e322fe03dc26580711b560bb46ce8061001e36a422580a71b5a022c06983eb039a36dca79826505ba0fc454741cd85da36741f582e31b3e1a5c16d83f11b460adca1d41099a2210f2053c0711b5636a422595ad05da367407282e322fe367c07b84cb00c2003c053923904ca57846d140a79b5612ec041805f05da36746d094f31b6e1a5c6d381af21225282038c2ed2852029c6da81a900e204240b841a9803e21346d282ed1b3a03942068dad080a36a46d78495096649cc6d885f708ba13bcad287f0814f50a420684051b52029c257849524e636bc22f82ed1b3a36c42fb860d189d029e0538d99021315b4a7d40a78f3201c62fd85050cda4042011c2ed1b3a36640d68108801f06a40118da1001e) (ReplayFast.packedGroup 6 0xb480c82528607055c6d580a51b32151c6d8853d016636cc08c8011020200b4181811b035a06e46ce8da7070236dc16681571b560294016825904a655bc13191648703136438892c0860702cc6d980ab028e366a08dc11b0e490b360598db3023202ac6cd81571b5602946cc805b002200bc0108027001e36bc8fe84cb1b3a034c0d680f719c216946d68083080244148aa87e7007a00ec23a8da91b3e122c9b84147810655ea08cc021004e003c06a810701a6132c6d740b3805a051c6d080b305ba046408dc34d04b104660a38da101660b740528d990376055c6d585510156366c08d81190022040401682cd21be02040418da31b5a0e3c9bb82590cc60d8c36b42cd82ae36ac01683cb059a0c0c6d240b3828e36840ab8dab0042009c016800f0d36369c0ab8dab020202946cc80b31d8e42f40a38da1037615440558d9b0232016c008802d21be56e46d182d7030209646db836d246a1bbc37f89b6828f055c6d59159028e36940528d990376055c6d585510022040416a82cd0e7e06060558d9b005a02040418da3030236b20a3c0a51b3206ec0ab8dab0aa2004408083cb028e33841768d9d0e1a36dc39f802d0102020c6d18dad07021984a7e43818156366c0ab8dab014a3664080837d071e369c1ac8ec722e647ea0a3c3cb028d060633081890529051e0528d99002206ec8b640ab81561d646db865d1b4202946cc81b30022009c00782d5059a051cae2916d19c1051e3ac8db7014a36640d9807f02ae36ac02d80110962134c26c84cd0e8a36b46d98daf0fbe10042a88153087902ae0528d990cba36841aa8da5015619746d081571b5602946cc8021004e003c0c08da7070212c425a814701a64a3c670883d1b390e066d281811b4e0f2c3ac8db7014a36640d9807f02ae36ac00881010042009c86f8551262636ca0c0c0ab079619746d0868902ae36ac0528d990042009c00784b1096a034c6d780f7251e338494a8d9c81571d646db865d1b4202946cc81b30022040417082db1b4e368c1c080ab03011d6632e87579b421c360ab94f08cbb055c6d58021004e00b4007865d0d37035408383cb1b5e369416887990607094c1818db68cbb05e438680a51b321a6c16e865d1b4d1a6e0528179005a1a6a386c1571b56029401684c31b6e0b7c34dc2590666149408e4689814a366403f81b30cbf040400887248cbb06cc03f805b0022040405a902d0166426a2e3c4c91b5d15ee0528d990042009c007857a82af00bc0ab84408af746b407e8da722760d646d044ff8d3a1a8c8cf8db6873300f498b957a86cb0e3c6d1415782ae0d340528d99005a034412c817f86aa36820abd17709aa36cc0528d99096206ec2648daf020e040400884cf1b5a020c392414f879601ca08bc11700d905367258117800a0922059c0a50af502b612c8447069a14f498540ab8eae438c10683590491029605280ad1b6e0b7c6d082e11b4e0b6c6d191b7014a02b46db81131b360b846d382db1b460e04055810101661de2056c0a5015a369416881171b4102ce3aa8180815b02cc0568daa816704040898d9b014a045c6d082dd1b4e0b5c6d1838101560f2c03f8011029a338402c84c3016505360898d9b014a045c6d082dd1b4e0b5c6d18381022a0e646d382ed1b3a0fa41e582e30f0a367c12e83f11509045ea7880ad814a0344017814f088d02ae05280d1017a044c6cd802f0042009c0db81b51b66369c81382dd1b6e36848cb94f0814b02946d5814d22ed02960558db7014a566a055c0270042003c0a680d30156369c0528da10226045c08a802f0b8e1a2432e8dad015a13fc36b865f2aa2368c1a68157227e1de43f38364815b003c08981150156369c34480ad02fd197632e866102fe1b5a344c5c7029a02aca188da68b8f02ac6d38113022e3d421b2c64d08f24d3c2008daa82ff1c341b29352829b044c08b814d1b56135426785ae829b02946d0814d096201740898d9b00fe004408086331b6e13642698db31b5a06dc20080b50e8a1d643f5817e829b044c08b81071b5e132c26385ae8157171c3ac814d0226366c1cd8117022a00b434480ab1b451a260da81012bc502aeae780aa89ff13fc6d984c11b5649549a744ff801e1c2c6d584b51b5e13fc25d8dac89ff1a6c27f8501287a396434486d70ade179a385c56d269d171e0a682cd0226366c0da80a51b42017403f8011005e02d42e38db30e1612d42598dab1b5a15b421f470b805e045408b814d0226366c0da807f002202946d0805d059a02d40138021001e12c406985c71b661e746d7928f22b636746d283e905e61a748e38dab097636b434dc6950d32197438586d68b8f13048e38daa859b0084013800f01aa041c06984cd1b5d05360528da10042009c0078db7029a035408380d31b5e1324a78414d9b6e044c6cd81b5014a368402e807f0022053405a880f059a53c429e81131b3606d4017856d0ac636cc6d886ff225a474c6d742cd814a36840178633088636aa059c0b30169053608a8113005e131425c84c31b6636bc6d59037201502ce3ac818081570e4c14a40a5829a433200ac25f1b3d004601682b9002a0964199834d0b8e36dc1668dab0156193400a80b3015e029415c8101005e006c0108027005a094c34d8da505760afc6d18da70cbe19841b083630dae36b46cc90030236)) (q (ReplayFast.packedGroup 6 0x36648458e2512a9053e236814e860706ec0de95da829f016404182c1096244a40379293006a10148144147815a36cc25b8107259a367c01d814709ae133c6db8dad029e36d4236869f00da4c5c39587351b521d243fc840509ea17bc6d884430a7a158c2ad85611b3241e40dd8259069a05220a7c2630432094a0a3c2ff001e051a056c00f09aa02b416882ff028f1a5c0a38804815b49cc6d8846b09aa01646d28303088e14f42b685651b32053c395872f0e921a6c12c80ad069a366c0a481b91b4e13fc1cc84368d37041c16e82d705be369c6d18db70372020474c4303880a36a401e840d1b5a49cc6d8846b09aa041c03693170d4636dc16f83028d2f003c17f913a8d130df48fd43b39b4a0224126824f07d60d341d98da7057e1a2414682970f6a42ca344d5df069a0f2c008837d065e47ec3e287c90e5e431c99f83671b310ece0ea806906c205ba17fd2cd1b3e00ec07c8d9d01fa36bc03480d500220bfc2c88ffd04c60ecc6d1806b1b6a36dc89a873508da458c6cc87f910b2197e8f08db285ff4b346cf803b01f2367407e8daf00b2035405e95df05fe36d403582630e5e094c96995dd1b4656e489a95da85ff03f46d780f91b3a577c1a692cd1b3e016406a8011001e11b4039872b0e5e1f0c17f8d9906c2369c1f389691d3236dc2d083b32b72557a17fc0d501fa36bc23692cd1b3e01cc395874901f236741a6803b226a42d46d18d9b20224b4c10b8da705fe49b232ec207221e368a2fdcd9f017e02f46d286af0d2a375cacc457b8022003c29e85471b320d840ac43af8796442a186c405079613d4351830c875b36a401e846b09fe4c5caf443038e6a1fe439587cf0966404c6d49293007a4c5c1ff915108ee1a744e18db6859b116423295bc8047008c6d042c580760f2c319806d1b421cac03290e5001e49fc3198da32472368213ecda32562366a0c0c0fb0d6213348ba415782ae36946da86b1099a13740078181016e02e405e928f01ee3674670827d1b420b141668d990606368c1d283ad036206bc6d98da70abe56fa1d6c3eb07960eb46d4803d26a2440c398876920110eb615e83cb069a47246cf821100b20fac008805520e200cc6d68405010636ac25d908d0e860a5c3e48699075e0a321d2cda51b3a33846d082cd1b32004400783a48607055c6d284dd1b6a06049478d9d01ee338426686b104fa36841668d99058a00440078303069a0e962cb81588607055c6d282bd07d60f2c89f91c90efa42c46cf87690e5601ac01e8da90e1e234a166c35510790b160c084dd251e56d213ecda51b3a0fac05e83cb25861a6434a8d9f0c9a4454a6b872b1ffa1f0c1a695df04fa0eb4aed41819b4a1ac426681811b620b148128698858b0f2c15c82e105b60b7c6d38da31b420d441f2913f21c642c43cd872b05d60a646cf917f19c201cc23284591b5245746d541818d62133428585071b4a0f2c2fd86011b663674a2a81b107d606046d0805d052a0b8416d8da71b460d4481a95b8852b19a434a41819b4a0f2c007806505be377c91c825f10ba1a520abcdb5099a03f48f886b1029719a4283414784c6377a08dc5432b39046602c8ffd0d26368c6cf8081058a00ec85b4101a1ca19d400782dd0232368c32781011b564b0c6cf927f1b4a098c1298029043221246d74119897e04646278da48233085c16e808307963ff41b090071b32205c0d98d9b071e49b4335829482031f3c42a40b38f9e1a5c25f87d70c6636848c6853d00be020c16b8d1125a64b0c6d2956f1b3e0f2c6d7881710b6367426e928f0f9e019400781bd1b66132c91c86968157003c03292391b461ccc393872b0fca0164a9d80d322760b7c16e8da51b6e369c1e586a1097e480ca6883a52511029607e87988043004401480190056022c6d684bb262a36aa008c1571b5602ac6cd8011098212ecabd8db2802302ac6cd80a51b3200440808021004e003c0598db3028e052c1668db70302136406981191b5e4a3c8b58d9d267a369208cc14b016636cc1668db7030204640a380a51b320044080811b0606367208dc1571b56046c6d09583059a36dc0598db305da33843168db5014a3664008805b028e052c08c81810e7606e46d385058d5e467a181c1ad0e7d052e0a3811b1b4202cc6d980ab1b3602946cc8011020216946d6808302960b346db82e11b4e06e489742cd82361d5a0a5c0d1028e02cc6d980a51b3204040518107079636bc6d2857b05aa0b3c0a58db71b461d2c3f382cc828f046c6d080b31b66055c6d58147079604642828da4828f055c6d580a51b32151c6d8853d023636840598db3028e06b40dc8d9d1b4e0e048ac4147814a366408d8da106aa02cc6d980ab1b36051c052865f1b31046e0598db302360b5c6d182df1b6e020400882d11b4a0f2c0528d9900b60b746d381b90e8a1fac166c0ab1b36055c6d585a510aa36b208dc0b31b6602ac6cd80a51b3200440808021004e00b4007811902360b346db818109b20964069834d21be06b40dc8d9d1b4e1c449c485e70312080c1ee42cd82360b340598db30232055c6d580a51b321974670883f06063672331cdab08aa01ca181c65d19c2055c6d58021004e00b4129956f259a098c3c392a8823702cc6d98119014a36640088101005a0c0c67082ed1b3a06b432e8db70302046a32ec1571b56) (q (ReplayFast.packedGroup 6 0x4400782bd00463664209862d1b56029c3d087f902ca36c4234958b10b236cc2b6877b02b1029e1e582ed2ad9008e0068db5256a0bb46ce81ad057a01740068db50d4a0f2c01180a71b62446c25984b70769029e01182ed1b3a06b415e805d001a36d435283cb08d2448402dc0711b65008e04195e8801b0bb46ce821b1b32016c0d680231b5e041c006826d04ca09ac6d28da11b3e56b41f5835522661df48719099205a1da43cd909b0bee0bcc00484e10e8500360118daf020e0bb46ce821b1b3206b402d80a71b4a56b408d8db7001a36ac8e39249035236b46d992bd0be656a2006c0231b5e0bb46ce91191b5a086c6cc800d0aa236cc084807f2ae504260538da52b5a086c6cc805b05da36740d680231b5e041c25a90cb217a205c3b1800d0aa236cc29e811b1b6e44646d684d3001e569c2f485e70b4a1c4494391e91b4d00361768d9d043636640118daf020e029c6d295ad096a06b40068f27217e11241a68da92aa602f412b817e801b029c6d295ad043636640118daf05da36740d68107001a36c408d8db7223236b426980810012368c0a282db0cc242f434a8767039a44f46d9400d896a06b4228854702120034793411b814e3694ad680231b5e041c1768d9d043636640d6805b09721a8c2a78dab023636c4aae85470fdd046e6d580231b5e054c08b811a82131144084454f804636bc0538da505da367410d8d99035a0fac0388db30be617dc3b582718e4e49da053c2ed1b3a46ec0118daf020e086c6cc81ad00b603d40538db70972099c03c8d9f003e05c41388dab2b9636841aa82cb0c3a44ca138c0231b5e10d40a994f2814f008c6d782ed1b3a003c405854f1b5644646d6402384360bb40b8821b1b32029c6d980231b4a19446d5855104da46ec030863d02ae1af43828db70b2e2b1c33e8ac4804718f40ab8db7043636641768d9d01ee029c6d984c522fe367c0d6805b00c2003c1e595ad04e2008c1328da106aa44cc7bb90e31b4e560486540238c7a055c6db821b01ee01e400f900b2b96008a138d5ad079618f40ab8db7043636641768d9d014e36cc2628dab0aca154400e86331b420994abe834d04a9086ead1863d043636bc0ab8db704e203dc0538db3098a10c48bf8d9f0a7a0bb46ce8061001e17c42c584c90ca236942fb876b0ec61c9c406956b0b92368c37f87471b4d1946264955b1099162e1768d9d04e2086c6d780a71b6617c431e81571b6e131429e8dab0aca01246d4931b08961f6c404858a8bef0f2cad345658c7a055c6db80f700f20994a79443185da36740d880a71b65086e13882ed1b3a086c0d88db30ada36ac88c95751b59086e138800f0436369413680f5237610c42a785651b6e36cc268856d2b2d10c613882ed1b3a36b488c8dab0ac610c46d845658b7a086c6d291cf1b520bb413691bb08261374138800f0a9e36dc2b285631b62182c22e8aa48acb12dc10d8da5239e36a4209810704e214f46d5844907fa10f43ed90c9101e1fcc2e4867d09e9153e26982d52b8909c617681651b62153c2b28dab1b5e104c22882711b66182c2a18c6284e315946d782ed0a9e36ac6ce91191b5a55dc10d8da501ea09c22b2c54f1b56004400781590ef605946d8863d05da36740ab8db7014e36cc0d885f10a8615946d283cb07d60784a798767219248b22b2c63d02ae36dc8af94f28a9f05946d882ed1b3a01c421f8db3036210c4a7d8dae886336b426e821b1b4a09b48e78da9095e4a4c54f421b882656b417182ed1b3a041c26e8011001e086c6d583eb02ca01c40f08db30c161d8c25b8431087e05646d692bd200e0fc44a6443185da36741f581e10ec620340388db32b5a0b8c29e81550ae215a42e486fd0862205c02e894d1b420fc4132951c8863020403f894f1b46366c87583f08437086c22895a284370bb46ce83eb096a017c20995ad020e086c00690a688270bb46ce85f72b45086e1768d9d07d644646d68011043636a4030804920e2081c25a95ad001e10c486490e3087a14f40ac834d082609246d04431820e1d9c0f0421b82ca0bb46ce91191b5a12d402f95ad020e36c42fb83eb086207846d0876b0ec618cc393881705e636dc040869d043510de0c58d9a886311242094109835a151c084441385da36741f582e304ca0fe45474153a03210d40b28d9902a6369493e811a82a703d413390f11b3e0d343fa411b9b56566c3148db505da367488c8dad01161a8c1608061096a017c083800f2032046c39381651b3206b41f5874311724f84452411b85da046a08bcdab1b42045c6cf841322b1046e6ce83eb24ed045e15e805f020e12c405f8011001e18cc6db84d309b236b46d980830802054c08d8743102e432c31690990e5643246da843d2ac60d3408b901d19c1046e0d881bb1b3a3664176811b19c2453c8c64413857a0b8c2698dad09b236cc0a98083020e12c4aca8ce10076567c03781b11b390dfe1718db709a636b426c8db302a61004041820700be041c2588011001e091410782171b3e368c15d82992bb210c43a190cb08261a943c490c924fe10f432895630a9e15242a891491b320dfc9c7414f9b4a1a9426e863d0796135c2678db70d7e36b40a7820f042e367c9458da2829f133c6d6808309aa36cc26b8db70d4a12c41e5801104b2094c181814f19c20bb46ce930907d6) (ReplayFast.packedGroup 6 0x54ec35b8db4820302946d78023001a3384080845b08b236d40ab8db11b6e046c0d881bb1b3a058c6cc411b85820f2c0068ce100b2480c39592c3222a367a080c4bb010602946d7806500460f2c0068ce1023636d40ab8db705820404037803b2586367a080c00d19c206f46d381012285046e007953b01a61334ac640a580ca008c1e582e3001a338402c800f014a36d4a9d86a508da034c258814f1b5618a46db837f09b2134c12c8db31b5a0d341818083023636641b0949f1b4d046e2a882f7231a000c3ef873500b902960528dab00460b8c0068ce1001e4b0c6cf803b00ba1ccc393957f0236094c1bf8dde823702946d5802305c64b0c6cf800d19c200ec02e87330e4e55fc6db83cb21ce1a740d48da302363ff20d4c2bb0f15046e032802305c60034670800f24720eccacf8d9c814b008c1e5800d19c2016496180ad1b3e36cc01d84b7014a36dc10c82c104b20c0c9248dad010642da052c00f09ae0292011c0231b49041e24e8506816b003467084590a1618046d840a7859e54c202fc2cf1cd5017622a9590804701746da800d19c20044007805f1b4202d41348d9f0076029c6d586330c6a18c40118db702ae1acc8f38daf052e115425a827f023656446d9872b0e5a1f5c85887cf0ee24ae419d81a909a636b4200918d0a92558c3b0834d106a44fc08341a98c6636dc16a866b0d29029e02e8db5014e36bc35e84c929f64bdc28540a7801a338402e8db5016a09a46cf803b014e12c426784d71b5a36dc0a38da9080a47bc221414789ba118424a931707fe564433b872b0f9e11da053c00d19c201746da80b504d2367c01d805f1b42003c8098da908c2564439590b12942369c16980a48047017402f8da1016a0be40538daf06160f8c0068ce11b6a09a46cf803b08aa09fcac88db30e561cc48588769294245e40118da6820f490423c40b580be368402e8db5016a051c6db86331b56041c6d786bd254619c41894107816a041c167934a82ff11ac2f791bf2b21041e083805d1b6a02d40a38db700be36843198dab249236b40068ce11b46054c6d4901301a24d2a0a9c4bf08c20ffc8cc9556828f1acc16a8318816b017c6d0805d1b6a051c34e86b30d7a0bec1828db71b5e0b2c3198dab020e003c51f83e3001a338402c80a5249213546d68db301061d4c6d386ff037a02d43a287c70f960ec4343928906fa19341488da2828f01743258db48237082401d9591045a04263ba8732814b019c05280d2814f003c0ab8db70c6636ac2648849014b00ac220405f80ba36d4131805f1b5e1af4325405f80ba36d413192d31b46003c02f8db705a2377c0538dab001a338422a85c51b6609fc26886671b5a193c1318aa880bf098c1688ddf018a164403286b32372218c335869080bb0034670800f2a76017c6d080650d2e4b346cf80a71b5618a46db80a500b9029e168800d19c2051c2e3405faa76003c315862d1b6e36ac16a913680bb076c6d7402387de3672006c05d1b5600346da9585023636dc01182ed1b3a0b7ca6092d325662954aef8da3003a367c03c808100ba36ac02f800d1b6a035407a80f71b4a36bc15d8299096a267202ec11b1b6e008c02e80a71b3e04246d0935f256504260068db5023636dc4058da500ba03dc6d786a5014e367c1768d9d02121fdc39388571b4e1fcc87180bd0796135c00782bd04121e2c17982ef0492368c1f18297069a410c65183d7088a11041c593b8814f00346da811b1b6e202c6d2805d01ee36bc35280bd14aa368415e81090fee1c9c0534109801a36d408d8db71016369402e80f71b5e1a941e584d7021211020a2d5d11b310426202840d1b5236b422f84f080bb046c6db84d7001a36d4a9d8061001e034c1768d9d023636dc1708da7035e0b6c6d18081101636940068db505be368402e82b90796008c0848daf0d4a215c3cd879721c6205c89f84b3096e0d646d68db31b321034385411b804600346da862b0c5236846d5811b1b3e295405e87dc823700346da86291b5618ac6d08023023602f49af8252823700346da80230c5236ac31587dd1b41042607b8536804700346da80231b4a09846d081091b6e202c95a4109801a36d40118da504c2016a011c00d1b6a04246db802304ba016e3158da0804700346da81091b6e1a84a9d8061004636bc07b800f00b6132406982b907960b8c1768d9d1b3e046c6d0923905ba0fc46d182b707d610c4040829921b6231434190d8823700343158db482130bb46ce800d1b6a54ec03080231b5e03dc007805b0992034c1708da7035e0fa416f8da105b6368c10682b900220d4486282492062366c3be818d0f8e01c6344818a80b7008c6d78dab01ee00346da953b00c2003c31686291b4236dc16f90e880470f2c0068db52a760bb46ce80610046368412e8d9f07d601c46cc81ad00b636ac314900d021236dc6d385f300ee4d1202dc00d1b6a1a941e582ed1b3a016c0f087670ed642f439394cf10ae0bd46d18da7052e085c7fe926d29b2366a02dc2ed1b3a17cc02d410988a612d40f0876d2b1501c620982ed1b3a008c6d083eb04ba367c0068db50d4a0f2c0b28db108d201c46d5955d0fe61fdc3d8882d0e4e0dec323822705e901c60068db51b6211a426e82ed1b3a01c46d9860b096e06c4429897112da422c6db4023801a36d435282ed1b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369c1ae945c800b00346708023014a36ac02d8daf00de001426a84d71b6636dc0d881bb1b3a36640b18db108d617bcab44005814a36ac00a8da100de00146cc81b91b4e003c03387471b46045c39590b126590016080805b1b5e00840528dab00ce008c00a8da1057a00346708011001e05641a681170e5642c489f82491b460014044843f2312034c6d68da905b6051c6db41178202016c6d780a51b56003467080b526f504060808da700de016c6d780a51b5600346708023022e36640dd8db30aba36c480983ac822f016c6d78021014a36ac01183cb001a33842b1856d1b6236cc23585ef24920ebc6d687f309de0c34949410180de02946d581b9037a0512037c05b1b5e00840528dab00ce008c00a8da1057a003467083cb001e04046d181171b5200f423080b500de1cac041800b216236b412484cf0e8e0d446d34117804202946d58023002a368415e800d19c20f2c02c8405022e432c0528dab010636b42679012822f02946d5844121c602946d58443001a338402c80230796008400a8da1057a02946d584cf1b5a020c882875509aa36cc95e879700b636bc26b8db70d460bcc1f180d10202368c00781171b4e053c37e83df24460d341be838f049246cc6cd414f8a7a008c00a8da1057a0f2c0068ce100b200840528dab099e36b404187450f96204c02d8daf09ae36dc35190d9052e13546d980d10202368c89686871b6219342ad85612a2d045e01180151b420af41e5800d19c201640528dab099e36b426a8db3257a1e5c02d8daf09ae36dc35192ba8203016c6d78021014a36ac01180151b420af40068ce1079601640078081041a4b14865878910221cbc05a8da9080a49248e384411b5a36dc068864f0d46422c140868707c60e848c28da6816b00f4230959080b700840528dab00ce008c00a8da1057a003467083cb00b2003c264805b02ae54ec06982db1b46020405a90cb0e5e47e4a6340b580b602946d580670992003c0ab953b01a60b84080405b814a36ac0068ce100460f2c80a8da9007a016c85c87e880b702946d584c908820fec05a8dad1b6e003c033811702021d1c6d1864f00b636d4010847709161adc283411b835a367208bc023002a368415e83cb016a36b4041800d19c2016401080a51b5640546d4803d216d016e6db801500b504066d381b9037a36648d18db2816b02949248daa804302946d580211b6e12fcaf44021820236cc01180151b420af41e5800d19c202d42c48da7014a36ac0338021204d040601180151b420af41e5800d19c202d42c48da7014a36ac033800f096e131425e8daf1b6e36b417090c0816b02946d58067001a338401180151b420f2c008800f0b4205642b1856d1b6236cc25b84c5097a36bc6db8dad02ae0084860846f00e645f416d872b1b4e47046d140b3815636ba052c0a51b5e00546d080ab8c6636dc3168156814b10d401180151b420af40068ce10796003c319811708aa12d46db862d1b6a02946d1808905b6034c0318d99016621bc05540b3837202d46d340a5802a36840068ce1004612d422a862d1b6a18cc6db8435022e02946d382e1016602d46cc91c3010e022c6cd8dad036e10046d9871128620ebc32687e908f102d60dd85051b6502ce00a8da1010212d40068ce108aa008c15e83cb0157016484440a5802a3684106800d19c2115401180151b420af41e58777002a0d446d04015801a338401183cb002a0ae416f8db705ae368c16e8da7014a36bc0558dab08aa02d46cf82e32ade02cc6d4803d001a046c67040ab814a36bc00a82dd1b4e0b5c6d182df1b6e0ae406880230796003467080ab202636a4924803d08c236b408081528157005416f8db7004602946d782dd1b4e0b5c6d182b9079600346708db508da02d46cf92490155046e02e873307ca09c205ac08100b200ec14c820b00da1cac39990e50e4e49fc87d81a905d60e7c33d8816814b005416b8da305be36dc01183cb001a33840528db50d4202d46cf90db03521934327879b1b5a1cbc9ee91f91b5102d600a80a51b6a02ac16f8db7249202d2055c20f00460034670801505be36dc15c80d1018601940088dad015647e46d480550066101405ac6291b55029600a82d71b46020416e8da705be36dc15c8023001a33840528dab229a474c92484111b5a12fc32780b504be15341a686f106be36640dc871e816b368c1e58d9f07ca1e0a052c01505ae368c04082dd1b4e0b7c6db82b900460f2c0068ce100b2130c05280b51b5a4f74203849d0c9a10b4abc80550e86367c3c4927e816b005416e8da705ae368c16f8db700460f2c171864f016a097c1f294d6816b005416b8da305be36dc32780a509860b746d380d100460f2c171800d19c201640598d9f29ae0bc416283e90d3a02d46ce40b3841e0154a52854c814b005416f8db705ba369c15c8023079600346708da9007a113c0528dad01661cac036410187960034670825f00da367c39983e5053253b2052c00d19c236a4227803d002a0b7c6db84c305ae368c04082dd1b4e0ae401183cb001a3384abc806e802b019400780a51b5e43046d68101002a36aa080c0a51b5e019400784c901a600ac8e94015814a36bc032800f020236cc265923901a6368ca9d81571b6e193c08d953b02ae36dc6da84cb00460034670850b0fb20b1400a88aa8237) (ReplayFast.packedGroup 6 0x1c6cc81bb1b6606cc6cd800b0002368402d80151b4a0014947800f06b60d8c02e8dab0026367c03680231b4501b600280d524fe06a4326869d0d464a046db4013800a4a3c0038d99017a02e405b800d19c2004410780131b5211841fe9329087a36c4129853d2ade0e046db405d800a4a3c0038d99037636cc00680ad19c1003e002928f004201bc39a87f90e5643940038d990366366c00580011b42016c00a8da501aa02f40068ce10022003c0368da300ba367c842825f1b6a1a9423691452b1501b695881f724dd0176105910e8043002c0008da100b6001c6cc800501aa00346708059216e000c01d87251b3e0d34010405b810201fc6d18d9b0047085c1c7926d0cd64dda000c0071b32008c6cf820900021cac85883550491008e00580071b32001406a800d19c2008c1f180010e561cc402d87691b3a06b480495648003001406a800d19c201ac037800100b9016e8588749000e3664002801103ee4cb48ce827c8047008c6d2800b000e366400280bd001e016c02e81b30376366c6d9806f0e5642c40368dab0c6636dc8988711069a0f7489f836480db00140038d99035a367494781bb1b6606cc6cd800b017e02e405b800d19c200442d1806d00e236a427f839880e301542028033042a15ac8c4406d800a001c6cc81ad1b3a4a3c0dd8db3001a3384230846b00da36a2037c005000e36640d68d9d251e06ec6d980d5001a338494880731b52560c2358dab00db23cc6d8405d804636940038d99000a035405f800d19c2016440b8fcb0e5614f4039843913a1016e0038d99000a03540068ce1010201fc0548da31b3646a43bf4023800e366400280d5001a338407c8d9d035a45b200ac0071b32001407c8d9d035a03f46d780d5017e00346708059102e42dc3958003007a01cc39f8da908aa14f48c48daa8017001406a800d19c2001c6cc8da70372002c3618da08017002c0068ce1002a00ec6cf8021841e001405e8258802b001c6cc8da7037200346708059000a035485b8da7000e366400080090602001406a800d00d63382005cda70016368400a80211b5200440408da3042e020c6d68005017252b46cf8009069a001c6cc81b901aa0034670909b21464452010c015001200041a680071b3206e400280d5001a33840108da501fa36bc23092d100d9008600a807f1b3600241a680071b3206e4002800d19c200440078021251e36741f4909b21ee1d440c687c900e100861a680071b32242c0068ce10e5602d200ac0071b3206e40068ce1069a008438f8da48027083c941400b800e09141b440078016055400380231b41001e002800701f2002c006801500261f5c002800701f2367407e8daf001614f406a800d19c2004422a84b50c6646346db8dad0c5a36d4a838da30586154c0d8865e804700140068ce105fe001a00ac1770ac636aa009c72b000a001c07e8daf001603540068ce1232236c42b18662800f002c0038dab0ac636c40068ce1002611ac1668dae8027002c0038dab0ada36cc2b18db1001a33846d2800501aa0ebc3b387f3002636bc25b85ef09de13d418692930d464422009c00b000e36ac2b68db30ac636c46d2800501f636740d885f10bed001e00a8da1015601746d8800b0a7a008c39587d700b646346d68da5002a368415e800d19c2001406a86331b6e42c487280bd017200440078daf01fe12d498d843d1b5218d4318862d000e004c2018db5049217ec1a694ad042207f46d1834f06a21d846d388352262461c6d9893302fd017600a8da1001a0014055816301fd016e00a8da1001a338422a80b2804700346708015000a0354011807308aa116494783a51b61008e0068ce11b4a00546d0800b0a7a001406a834d004636cc2af8db108b201ca011c2bd001a338400284c1004606c46ce928f2b0601740a6800723aa1e02011c00501aa00346708059015636bc22a873b0002017200ac00b000a02f40aa80231b5615a42b880148047002c0aa800501aa02f40068ce100461cac88a8d9f041e094412f95d500e5008e0058155004636cc0068ce11b4a439400280d5017a003c02d8da71c764b0c7fe82590cba367a02dc4c1000a035405e800d19c206f408c40238016001405e85670ade005683c82588017001406a80b7001a3384008800f02b20d340118da5001636841b0836706be56cc6d3400b8046369400a8dab0022003c0ac85a1069a001406a80bf001a338402c8245057a18cc0558db71b5e03fc22a81ff03e201cc1d7872b2162172c12485e700161c4437790cb1b4e1e440da8436804700546d58011001e056400280d5001a338407e8daf08aa008c6d383611b4201cc39585cb000a02fc05e86331b6e1c44ae44023800a00546d58011001e05641a680d5001a33840108da1059247246cf86330c5a36dc6da86b304d2192a010c005001a0bfc6704015800a02fc0068ce1002a058c8c494fb01fe5704adb4015800a003400a928f02ed0056002800d002a00846d24015802a36dc0068ce11b6211ac26e8011001e05642d0834d000a035405f82e301fe07fc03987310e6a1ecc3fc80230bde36cc2f387112669008e1868da9087e2bca00acdb1004600546d24023801a0014010c0f902ed00560068ce108d61374008800f02b2001406a80bf05c603fc0ff956900e617bc3998db30e4e179c93b86ef07ca)) (q (ReplayFast.packedGroup 6 0x26fc7ec45d783fa0fe22e5d0550d9e41d22e4c13720aa171e36a85348b8b03442bd43af9da20ebc6bf45a181e605b4aa9853a8b2b3ed47d4864f1ec5164ea098a688b171e54a2d45898dfe3eb22bdc71307c115de22695468aeb099c21b83f88ae33f1c7ef84491fd915be03e80831b9115b603f90c28ad3030491e83dc8acf3f543518f888acb020403e80831bd1158e37893008abb151c2a28f8a8ab7156c2a885451f41156e7d185471f610db6193836c8aa70f9c1f58e5e8a9f1b5c2a4c5250a4600ca29cc4b5097212cc7e941c78c1a071c30145378e2e181c00386028a0b1bac83a4493903620c44d08493126514066688cc50b7e337a27fd2f31b2913d6a868d17035a33f2278c235069513be4758cd48113022447b438d83960e34aa544d3877a0e42267c3551ce10fde1fb8a6e898b16ec2db8a1c8987185c24386648983173c2d544bd8e2a523438b44bb81fa142a252c0df01ae3742250c5430a8a39a224ac6410c2253da238cb9117e110de07991a6886307140a6441388ca112c67d4403805e007c09f440181ae3a5a1ffc39d29b90fa69f68a3c87af401495743cbaa96411c0c543c9942a16e42d88a18876b2e645f54115822a49ea1d9d47b08e104d60938134800f03ec00343658cd20d92160c63f05810ec615e9284875f114caa443ad88fa54e21d2c0db29d5054e0308152833f03d4878418f85a642b2082c18f0209026e0cf809a873f01f46e04399866a50b2076c0ed2681013e0278407094a10b2083c4c7020d0e2e366936a80db01b4607845908a2112c6b6406d80da0e2c232845d1af10e2e7db846b1ad101b60368fb887030b7412b42e585ca19fc354437fa8f63fea1b3c59d1ed24dfa1b2c67101290d8e184947486c3177c8e642ffa042132c05d85e6833306645bf85b116da16d4a1389f883330d840cc89f905fe1bda1b0c6e906c22dda1afc08d27510c060fa8bc4833307d418085bd03322e2c1af8b770b26175c3068b8d170a1374a82435f86be4bec5c6435f96aa0c042de819906be2e2a1b0cb55060216f40cc8b8b0dce2e341afc64308720b045c2435b8b32419c1acd4e1235614d2186d26324550c1622482ee86071dcc39c4301860a06645c58303171a0c045b0830d06b22ddc2ca86030c0e13dc1008b470aee1b6c33e8b310a190d6618194a313ca2d1c5988b8d0dba0c34182819917160d2633e850c861b18f4932430589ba0c144fc860305ff166c17f430583ea1822181c59f26ea180c3038fe911ea23e49ed8007899a001a148c2910a6506660cc830116c106660cc93e303ea27e42dd866d16c10c062dd85b30b6e27e45bf929d16d90bfe2dc8b6c85ef07b417ac59b0c0d0bc62cd860c85df18443208636833319b43378b8516c22b7c0cc82ef16ee2d5420e82f10c1a1aec28086b724e2190421c8fbb1f1a4b2c8c98e0b297e0a7c78442f18b323152177c66d16c216ec4fc905b18a906662fe85cf0cda2d842db85bb16da27e49238517247e06642d68407056901b60368fd485db3fa4283860285bf13a47fb42db8c424ba413e405980fa01643a642d786aa4c143a7935c859b034c2ef868f0b56169c8ed86cd0da250549ce871b24de1992162c5df23790b0e2ee93d6858318449ca82bfa96a3fd215dc67d00b9048e02981228547145c919858d0b9a478c20393dd0c0a15d2148c603202e181a0a1c24502850a2e33e937d296a18e213fc28b044109f6190834084e309bc12ec2dd04b1094e0e583de84a32f541a24073878601ca0dac1b50e2d08b62da89e684370ef40da9414841f184410742198446487a10ac5db0a3a48a2107c86510ce206c414952c841b41ac8e2813322c107de113881b0f4a1b1431041db874243b20dec2e103a61c440d181db037907c61518c5f083a32220edc71109b24194a51800e839b211c38341bd830a0f820ddc1ad220506de32084391fc506d61fa83f3291a1c520d4cd6d092235aa0abc15715664b240ab841b154d05fe02991a482af4d8c964409f81da027a0a9c0f31301053e070935107d644420a6d1530e2d051e1ce83a7183505168fb918c823709eca10411182224e9a08cc6551b9e0e0a04dc0ed0096026a08bd1d70885044e5ca8b9e820354a45b940ff8c7e190c55340d58ba64f5a05ac0310cd20a4a059c02d003608f2058c3c90c4102be089836c815b109c29c40ab864e04cc1a440a980a2011c0b940a5864e1a32039c327238a41ac1f9836b00a24b3a038c08b09a24a9a037c22724bd01b660784611af5017631f8611103d016e33b86430d4d00461978010804709eca84402185fa0fe200ad04102dd004e36792588023489c7248ef1285d003e0e985e6801b03c404c400b8cee1854546400785c24aaa002c4a1013d00060038d99001a525c000800501f2369415f8da70576368c1608db7057a368405780071b32002c6d5800f0e56575c29e857b0aa236c41c08db2801f0014947800d19c203e46d2800b1b561154ae1400b80020afc6d382bb1b460af46d080af000a035405f80b7001a33840088ffd06b60d8ca2e853d267e575c3954001800e366400280d5001a338400080b1001e002c947400f800e36640069126801757340058dab001a338425b80ad1b65002e0038d99000a003425a928f224d00060038d990042046c010806f0e661c9c39587d721ca) (ReplayFast.packedGroup 6 0x21ca091c01703e64b641e393e081ab005c37383610ba24b943338717145e526c09181cb01aa486c26785ab0a464f0a260c5b518b108562dc85b71435048e00b86ef0e2e0f5451740738a96048c10a8c5b0cbe130462c86830ce22bec62f86e70cd23174309827b00e62d341138f1510665082039c0170ce22bec3348c5d04f6259c37380730ff606d45d4863d07360c941c187bd243e207432e465f842a316c091854b25f6316432f86838b6a287232fcc5f182219c457d82e70cd231743418b4d044e0dcc32f82948d0719c457d8c1118be0b9c3fd863d04320a5232fca2b1751197611192e689834b942604215a5f60854312c5b90b62287a10ad2fb05da048c97d8625042a16c463142158bb6085472d8a0529361a52312c54b02464bec2c586710a221fec31e85b115fe18945a88321044e194630886e114b518968379259243e19a45d6831d044631bc37286130c49181613d8118824750dc2cf812285db16c463841238ba2048c17686cd276d162e2d88c6c8983005c37385d129364dd471183c729f22144a1184c1212e476a2a5cbed25f616c45f744cf8dce4dd421893e287630bf434484f0852b0a5497340738dde01ca14ac58b1045083e00b951083c708d417e834b119e09da0eec0f10a0d06a600b8549296200ca0c9cf750cb63dca094c01722f5048e00b85d125ca14dc08140cb824a032600b8800818f005c118878f0c2e153a05cc3c325b10196212853280c7455c1d84061802e04e40944025835233aa00bc65d032616f42a58063002e032c06480c700ca00943028975069609441a2902b0d9e078c37a81dd07ea0fe4341857b0172197c46a8695024652f414a80610cd219441aa84cf041e23920eec60500c609440b4834a8173181403183450d9e1bd40c985bd01724f6c8dc81930b7a181403183450daa07742d346618c7e246a031c65d20ca018c4564423889e3cba107c4e91e5d018e32e854b041e018c2ce888480c719740c9854b204a17244c9801720ca40944da86fb0c7a1bdc366865d032616f411189af00c6246c9d643cf8c2a0f3a15ac8dd26d9019e1fe842280c7032c01282b50b4d0186033806300c24afc73b86611cf91a260b483f88d0f41740b494188b8f04ec2e392188d07005c06388ed238a40ac93383f483c7019c0318fe483bb032c012866b0ce21222051c1e30146077233dc44f1da9083e00b806300c207cc107466384f6163a330c4611a15197e91280168cbb167c00b806300c21956100817489a70ca4269463590324982300c6772885156e7da8f2b0c5a3e9a1eec55b1cdd083e097816e836f0ca446b41038ba21c4a00bc01712ea0f7200bc1030192031c0db860107be195400b8649041e0e8c45d420f8cba22a421c90651161005e32a81b70c7a040c03080170dbe18d44bb89730cfa3fc443487290d520b8c10788a88cbb019c03280630c8d18d606480c70c020f7c32a8103002e0e8c31a80cb00ce019434c865d13720d544d6845908723c942cb89b08cbb040c1d180650cb9005e32a80c9018e18041ef81b70c7a040c0658065004a005c4bc89cb13920dcc45d88fd0d32197c134902b127252f41ce842f134e26e420f83551e3d197e1b988fd1176019c032806300c209bc111823524c2236440c882310360b9c3dc879510860a84356827909d248442a589390b3e0e741ff8e63224a3c6232ec67d112e26e232ac601124a241c0db8025002e247432a842f121e107c32e81b70c92227232ec91d120e019c030891f0ca20aec26e806c8cab249431e859d1fae245437b889d0d9a1924299891f083218c630884390c3e49747fa4601836e409430086490c621946483891d019602e40338025002e165c2ce859f122a10bc487850b10fe4cc2318c1b70c02192481282950c62165c2ce88e48c6340940db86010c920a5406580b900ce019403186310b2e167c4d7854b0a16268a318d0250b3e40940db86010c920a5431e854b032613a42de93db0cea16c435388451052165c2ce898f0dca4eba14ac0cb019216742cf8963032616dc2de895f052a4f6a300d0250b3a40942cf8f4e899f261c4bd8962836f032406387fb07be040c033806500c618040db8631099e18d422d8647935a39a231ac06500c6018469e83551a0d18c6033806500c60184318835306a2340422d8e4e836f040c06480c70ff60f7c0db891c8c0325cc0dbc1b70df616742cf9332836f1bec37a86e90ff6032c03386410c020f9c3188925122a10e476c92c1036e167c2df854a8c03019c2678fa508722452081c1030c6a1814481893b0c02255c06580c9018e019c032806325f64bdc4ad83df0d32252433e8439135a221a31ac10307bb0324063806500c61bac1b4838b11664f3c1ee90250b3e019c03188ad288e064a302d0651159040e451860112ae18d411a88c71276032403180610c0a41740b7942b12564a7c323859f0a9613a42d98103127e09ec33489528c8f032c05c91748c0b04dc09786048c6b487ca5e86048c630194031835306a2395a267c06500c6133c7944605928616e443d46018192031c033806500c624ec30292f71292180437386eb07be240c21c861d935a39a41a88e4e8c0b3d5c300c6f50c92228a2fdc5511d2517de2ad8e6c8be3184431f861e84370ef4a0e821a8baf0c242eb45ef80aa47722eec3af1b16))) (q (q (ReplayFast.packedGroup 6 0x204a2d0c5b91525146e2cd853b0a3616843b4485d8832491a28dc59b0a6a05dc0b9851b03da0562056c0ad068d216e04a8bfa90b32e842d88b9c90ab321c2d98caa90a713a458348518c022c4a426caf5185e046c5f2484989d23972423cbe504f62bd22f2c4e91921123e499848f1cb912662f28498907f10e45df483d80e63182168c2d104b10c16221840f0a65016e33b830500b502b636a80ac81970ca40654719a0de1c62358c3bd0d6102a683080a8905b00ec9a8481f80e631e22b7c07f0add04561ae811482f701fc0bd439981be4382014c0290731207607295ba83bf03940ef481381c2539a408d41d283d0f3e37083ce8e9730f42d88c2c8e7f3efc7c286a31f91122639f8489019e494c3a5480f883e10745f947f58fea2f1a011cb1f19aa2f5c66c8023181520365eb85b1178d15a606185689017520c66b4809996a16c46694805895a069a400c2e715c905fe5e185b117a504ae19491a502fe08dc91d40ad865604ac056868e8e2f19e4421886527e21aa2218c4310e2d1fde34787f6802b07cc00a41e78176079a344c689157216cc55747f78d4a00b406447f5996e32ec588802317fd0c6e0c2924e85670acc18d40cb819641723f7c20111221fae32c81cf02e91e6611b92b68f171e2c3cc47e5840205da3a7c74f147616d4656474f8b6216e45234187830e1d3a3efce3b04e90b0e4de8c3a829b0b0c2ed814c8f8b1f143ef47478e561d1c64847dfa7aa28da349c30b04ee09d434982dd07e51f760e983f48fb750fc5ae47d9980216dc5de8c25073a2fe209cc7d9176e16dc5e04061827208dc11880608fb316cc2d88bb48f9f31042d88c3082730d141a581390d1d01863478061068d1f2e3e58a3d0b6e28ca3e5c5b90b76322a3e4d3cb0b72284a3c2c785178216d450147c78b6a16cc4eb47c58b724f4a129c32920561f14129903a8f8b0ca4815920d07211f0e3e18bb50b76280a3e1c5b90b6e2802392d5370e4a32a23c4c7892a9a2ae2148c5cd05211ed62da8a248f4b42bc67c8d6908be35e23d0cbbd0b76282a3ceca070b6a2f4a3cccc890b7628ea2e8c1830ba205323c7c5b716c51e2e2dc85b714611e262dc85b113b91e1e2dc85b114911e162dc93f68e3349640978719243d1e0665985b119a11dfe5e1877b8b72281a081c5d10206152490285a68eef02fc18b469b8d36069a39ac73527de27d23bac775195a16cc64447758b6232523b9c5b118bd1dc62de94de8edb18240b486028ed716e455f476982ee0f6c3064761840241f41fa8607099e18323adc0bb06291d6606884468eaf2b343a9c5b1157d0f061e081508ea316c45504205817e033c102474f8a9216ba3a6c031003e08f23a5d35909a21cfa3a3c5b71951079e0f3818312d50b0e28e82c28e8b05c40ba8045201d1d0e2cd90f28e7f145c9ab46898b6216dc55844278176514a1b0c16306dd05460a88368827b1ce4344412b827a04aa09ac3610a6a14cc212813486c314641b08135084e14ea39dc69b025a05ba39cd50b0a691cd62dc93e489b3264426c8e1c8e67076c5ff412b825600ca199c33329011cae2d985b11909031e37783cd018d02ae11b80aa8e4b54dc2dc8a428e3f2d342d88b50842b16c45d4420384060c241fc4089842a022238cc32d0e3114565a885b513e1130628a85b90981189618590a50d7d14563128a1c85231454148458d8b1a4742148d2330b1a0a4238dcba90b622eb238cc1f5034e19bc336924501d64f243044471826e4932186c2fd20f9048e0918c5a83f707ec971830d2a41051e2388b9b08e2051c5f1447188e20e745c88bb28e23475c220470f954a16d44ea4073a0ee01ca386c5b515491c2e2da8a208e0f0c2417c80d28e0b53fc38a46f1903220bc92040c7818e1c622f1c5b518e112f605e901e8933178c069448d87de12f2012c0251d02123424c8cee8d630f0caa186b08d0f1a1c5304695a8024b522e3c13b0b8e14ec29a80551b71131637393db293613140a64687844e294229bc6e70a6e4f6a269c26b002913160678694859b026425740a9877a507434380a90dda06d2054c3bd283a0ca410784d326d20d1493a951b2832417415480a904220b3c0f581fd024a00cc1478487059902262628c4a802f005c04446d1802e523a2a7c0170a9d152600b85488437005c10d4537802e14da2b1c0170ac512f600b84bc826b005c09a42cd802e0b32003c017000d0c3600b830c836b005c0da4071802e01c2088c01702211b1600b90c08d87005c94146b3802e5402358c01729151abe00b8a9c8d4b005c52246a1802e487234dc01721291a5e00b90508d1f005c9c1468d802e4cea1e8c01707a10cde00b83368d13005c8b34683802e260232fc01715ad197600b87468b57005c900454b802e47f2292c017204d133e00b91ac8797005c8b54233802e08ca069c01701a500ce00b803286c3005c8014193879a265a039c19325f63164341836100e5064e0c992fb0c49064e039819306c30d94a1b419380e60d842e8819286c308742e88f752846412a10ec67101ab19a410e40738796035450e80730cce0d8426043cb81aa01cc267862506c31b9c1b085d10e2e0f2c336854a8797072c0c585250795152e2e894c3209216aa267c66700e5048e2dc8a2081ab01cc37383610cde048c06a866d286d048e96c81230786) (ReplayFast.packedGroup 6 0x21ac2eb408f82be4b1c05383f9009a4b3437a86cd25fa0bec869830f07ea485481c805107c60ce448581cb011e1a7c21f80d7a4e2169a047c08701a612c435a83cb29f613e4362950f011e10ac1fd80d70362078c315954483c7217c68984ff06aa2f320d8cd491a8218a46a540d781ae06c422d81e30e6210043158e0c83630dec3d687b321621cc42008dbd265a37b206bc56501ae116c7278eb71e863ce478984a5035a113206bc5651bc63d5475d8f451e2e3d6406b81b1089b193c23c82c70e79023e479844d02ae2ad44ef8a59011e33aa479c91b02ae24ac22d8f6711e639d2495cfbb0c663f3248dc91b08b6119c796491b9e6a113c7a0490b814e0fe402692fd07ea48541a18051207623b435d869f90d61772026c0a7009a1a7c095c34b008a059c912812a809b029c324804c91fb351479884611e91078627a87ad0f621d243b381e111f10136053804d069624ac12848ed91ba2314222404d91a6013451c48bb9176350c2288d40917711642358f3a809b029c469804d0dee1b3c1a380510cde08f44358031258e110c358c6b700d917be4768d44816702cc1aa83511cd902ce7298f2480d7351479e84551e91013605388d307c60ce4379891b0166242c499905d068e4774a95945f0daa17bc00f8035009a110c49c83f907e607ac0fe94ab11761a8403986b10e26508c26584af00d6055c47e48bb917616a249cc6b9014d24ce053892b82d2521248dc66f014d243e483890f2a81108e211891a814f234c05343ef87de1faa492cacb0b622af248fc64b0df521ae435842e921741ac19394c502be0dba053c0a7147123b6798844f1e791a7e135857486eb0dd48a087ad1a06448c68d454fa47a0ca42a745d78bba0222154c2a9282d0ec68438ddc83831fac1fa412ba9a601e207ed1d720525172053c3e30256241c48f86f50d9e0d141a380510ff61a4437d88d302d223a41fc90d305a603f41d892c7014e20dc47681c110be242c2298d810d3e2b52053c5dd087e111405f80a710be242c22f88fc876301443488339258e175c81c83b091db101c21745d786720aa41d8c3b1106e10bc20388ed006e175a1d8c3b10ff103f6169850301fa19c418a49078aea241a48fc12b0c9524766998d35089234c23dbc5d7006e00ec3db491b9a8634fc2248d40822b0d1c08a816e922b19c421444238846118422a8f2c8847108c79d490399d633c42248cec91e70d548a048d5a0ce0c9c3758360918f355c2248d588f4b346446a427584ea09741f94181a9f6234c3cc81810a06231c37b80c5098e1b3436587f70952105a095c12b11a61302095c8d30255113642f88fd089a23ca2eec7a50bb923f66a68d750c9e35aa479cd771b02193c6a7406b86f61ecc398806b0802038c702844f1bf9175e1bd87b30e624d4420088fc83c303640f0427184e20fca1d8c73103c71ecc1bd412b82560f8c19c87990bae0dec3d787b10f661f9c3cd873107624bf437d86f503c621e436686cf0d9602643fb834702d205ac47483f905a623cc9c594fb0d8a105a479c7f911e610fc98e47f988021fe4230846d1c011fe670b84671bf90ec62eb8799121e0ec43fc90670dee094481288790d9a1b2c13482350d221fdc1f9809907f640e4481806d087e1114258891508ca11ac2008dfc922b0094485847508ba35aa487c26b120f09440b5834a8ff3175c3cc83e30762419c37b8251204a21e436686cb04d208d434887f701321fe4481c8c729f6131c20b47f9920637cc200806b007a37fa1d8c3b103021fe433941818bae4e2c4639021099a4f6c0c08269238a40ac1a5926711d106069c586f307f20fcc0b4905d20d606023fcc7990bae0ec404c84af011611f43fb47b7807a37621d2cce319ce4674672412b906e10a41f183390f32175c338837b013210bc3d787b70f621ecc01883fb0812101c3f387f90f361cc4483812b0afe0944812826904d61a441f9903909520e9422c846b080238121d2c90b08a233b46ac83a51a9d242e6c68d830c9e354a483d2fd0ff61bec37a86910d9e0d1c474825d0916241a476c8ed08da116c70248ed91da115470b49078b5a169c0e585e7096211d47a3485f9b0a35543278d96825704ac135826d20fe0942095c4290952175c21486710f320264245883707c604ac128902504d21a4448184011c323854703885f1be9240e6c38d5d24ee364a095c799085e101c204802f0de604aca6d48fd9baa11546e848f999fe348c8ce8d1691ef3b3c74748f58996181a479c673281a12ba476cfe71fa2193c7b8450d8cf21432212c531015b109405648e58da6105a46ed271254a4f6a46cc63f175d235e36e93f291ab1a0463f48d3a0fa528c2cf825104ce1fba463c4bb27320fe2462c0d121b922ee0e9800f01a20f8245cd4af197117160b392de8303408428581810b8922ce20f8511213922c666a85b1196d22b663d8c7c8eb70fe41fa926705a61d6a455cc03079e2fba454c849079e3232451c9fd0b722dc244ecab10b76277244bce2b0ee21e9a443c07316b10536a1a814c8b1b0f9435442a584460a92151c2a30b1922165e485b91415215657285b115d11bb642a85b70b62324a28dd2330a350536376814c90ff21fc60e85b3185121fe2d885b7184121ee2db8b0690df2b642d88ada90c716cc5f94813966e16c459d47698532)) (q (ReplayFast.packedGroup 6 0x60492192730351121e44b86ec88eb18ac3148f2088cf02f43ef440b8d9a1b2c20b439d8daa2392146c089141e19cc00f802f005600c408980890c2e121c233866b051a033406885230352105c2f3905f08510c3e4c280608227044c26b906508890b46045840d00c1044e089866d022609de33486908027004c84f4113822602243cc9259025e1b54369937f0852105ca0d86ae84a73034620839d17b1076605e80bf0d31061e075947e82470b5418b411381124964367909f0116018424386908223301408983a7172a2f9a044c0070f3209dc91e9493019602241688111080a048c3348253017a026425791e329f5048e13b8329247a032c08891d7081e0b440449493000e19a412980cd061e15ac2d3411185a202242458277247a032c01783290f32001c088866d23c6061c0ac85230b4e102c22685750cd2524c003844d013216f491e80cb0a4617a4815822307f6415c19c86fb0dee18f4135825f04d21b2c36c8175082e46c420c81230256076423a85390b06333433b8cca8a7332ec33b8cb888eb1a049c985830cfa33220ecc06b03b215dc29c86a301d213cc3f987f10f621f9c1bb847506aa3a1a2bbc6331fa9048e2bb85c50246210c432870118fa306c581860118fd048e40d8627024517162e2845108d636022e2cd8d08b23f6a2bbcfef1fc2364c70c853908aa00dc98c4575a262005c1c8444d80ee07fc0ba440b8b3e04420c3c00704ee0224a4980cd0ae90446168808904ee48f4065803129260ca43cc80070222061c187c5230b4e179c0688574830f3bc40c3411184ee48f43cc80cb0112524c00386e902210b460448277247a11f40654111a47a417401881110652102c18786d70c2e094c05e80990cda4084226408985a2022413b923d0196103c2cf92f7276e1112044c2d10afa0b4404492648ae315c4a0485c51f8611447dd408984ee415c21482d1205648f4065826b25ee167c37b86cd0d96105c044806d29c6131c84786588ae315c42bb8fbf08a63ee22e2c45d08963f62168c27720ae28d213bc27705a215f62cf94f485a309dc16887990b3e1bdc1d6953d0fed15ce24192e71032206c3dc882f10861fd4426947910a1120e45c8cb685a309dc238800705a215cc241822304a115ee600919507420e8c5c942d18b3e09de3cc857b075a45c43fb427384ee0b44139457b8b9628d22bac66904a515ce3e487d907461f0a28fc6110c3e125420f880f176a0e7460e44ff81a21dda27cc641076913d606680bb062d12966b2844f1f4106062229457030107be1f983f505f207bc06944838f8a1e2ca5787ca88f3130c8cf81a886931b6c1a4446f84f61a0408c44678c2e1992231c5df0b4d117e022834a843f0adc335821e889b147c97a86d7095e185c339442d98de31c4639842d17590e361c6841f178232ac657842d8dc651e2215c4e90bf110965d4883d18ba4bc45f643e197a6301c6678b1b25e2334a1e5c41d083e2c121d2ccb1083632621c6ccd1083e32b21bdc41d083e320a1baccd109de302c58f866319a9001e8328006861f15f40af857285f70c3c47e427581a202fc18a405580aa21aa08acedf08aa3b62047c115011e11bc23184691ad908d69fc8ecf1e9623da0c8c2350322113c2308f9e846b3e5c6af84551f25078e23084551f010456047811508ca11746c541159ae611ac7e1400783c60454003834b04ce42820f1c12f000d07864ca8425289504ee74490ff1a1d02b64ca813b015907666ae8f8f08aa3e22047c08f03b2117c2308d9083b3361c2338fec822b001c0f9812f022906c6336842c832335842248d62800f172c0034181887e0642095c7a51159001e487800681b335042258d3e800f04ac06c91c5068a0cac003830b04e1001e09580d9238a0d14195827101b252ec06c825101b20d2c0af81690256098c17e87990612026481583450656518c8e288790d1e1b4c36a800707c60ce40c083f5071a23b42618525047a105c0d8848300e6462a0d8c4230f6e0dec4818d2503620dd40f085f306aa343206cc0070cce04ac11881e301b24bf413a4191a54a199206cc8d30982001c469812b0f32078c97e88790fee0bec37d86f50d9e0d1c0af88e902d20fec365825b21a608d411883e3067208f432685dd087e1114952837b0cca12c43d787ad0f621ecc93687e70e921d9c39887f911f200941d284f501b211dc0ec81911a3d0bee334850283c704ac134907d04be08c43cc800703020fe446a88790fee078c11e802f05f649c40d4430f861e350c2328f2e861f11ac22e8d3e85f701b426041e3800e04ac3cc826907f2097c46a88790fee0fcc0b4834720ba1b5447681e3047b19a421441e3800e185c0e5c487082d04ae48380070cce04ac1a286cf1225042608492b8825704ac003905d00a219ac11e80310886192c00388d3258e19a421485030bb906c66b88d891af904ae32580070df61bd43fd92fd0d9e0d1c0b4866b0eb5029e0b3834a811f3f1c7df846d1add014e69b8f0b08aa3c12026c053085d001e053804d011e04ac13385750b8a41f41fc83f300ee41ac82e834703d621e436780070d7e0b8435083e0800f001c31280d1099615ea047c04d2976029c0269257011e06c49124115822a0fd2047c04d011e06c60b486fa811f013437d80a707f2023c02692150d760144336860924e6) (q (ReplayFast.packedGroup 6 0x295c2d88a52823b0dbc0af906a821f004c8c7409f813e4d943064103a8be0d2a06bc0132a65032609281330065031e37892e6815f16cc2d88b048157144c3e840a58f8e2272009d065002501860d483eb0565004e030906100c2004c05786eb205608dc11883292932417491e80a50156055481d828f021e078c2a4847d0d86031c2d340aba946004e030905d205608dc1188329293248f40528007002651843fd93d9204a1b9c46e80730c7a09ac0aa903b0e0a043c06486c3082a040c1b285230a9e169c307913120ae05a41e4874f2056088c39286211036210c0558677147102ae06b83eb0d510186055906f015604bc003801327b202940558669098a16f4338902503c215fc3fd80730dce506c1a5834700c2088c13586d5063a0cb408e81e508fa05642d6816f02f207540c09467103220843dc87ff104a20bc40a81cb06ea22dca9241cb839616c4202824d07fe0e247c190ee849b22ac60441cb839610ac5e383ff061d072e42d8b0b178241b465541818586072c2d88ccf1636301c0c08cd0839732c46598b0d03022ff208ec11d0ba20682055c1cb049a4bf405583fa849b41ac0e5c155014a004c3fd86e703960eb498681e3069604cc3fb41e3846208dc2a4861b0d1e1b5a0e5d2fb002506a66ad81e3118d031e2139469059902be8e2823724420ca437783cd280e02bc063418185ce002a0aac669014b093483080a5002641bc12640a5849a283c0aa8181014a0934097824d03020d1c1a5832b065a08dca0d85db03510296052801283030934507824d24b20cac3698799081210a40c0832b0da626140e586ae8813509c1264405981630fc7758bd687d313942f243e1887200e2126c3e1049a004c1f486eb28da0fee375832706de057c83343e1849a0f821f4c24d238a004a1f0d06b0025093697d9077146905569ec8672823b17f421840cb8e82090c38a40ab84be4712052c327000e48dc0528155015615a4127802f024a148408e80cb2755072e2a481ca8253058c1b440ab81560c9c0039237014a15a412681290ac50e96a5794b724bd040e9728102873b184431c40c7a05648f419380c6872f19f4a21438d8f0e0fa21bac84d18590d5e2de93c4868716c4603430f981616c45ff430397d216c45f242d18b6e2fea159cd251a8e118433d428f819a0a3c1cb4293883217c2146d20d04b30e441cb83de84a7034412c420b8b3a53d20c1c1c306b1044e0c181130949060e7c98d5f08b23e62095d3790cb1044e232844b1ac102d676483eb1ef5022623987ec8027022400987190169035e7698edb089e34b205ac089002602d496b8060816b02d4009808925ee148c06b811309e20d1c33986cf08fa1bdc2d3839d0bfa2012089c12f0111035e16880d6816b022492c801301121b4c9758061003e02d4507812f243e07d40898669034e0acc04e80eb08cd02d604486cf0daa02d40094113825e487c0fa84d2816b52248f185cd00c210349cd40ad81a24ed2009c08920c20224009830e8047325c34086ec8027022400980890046433c92c40398c2218dc92e862080470a3404481130cd219c405a800707b2008c09580ad06ea044c1468669011200c4338812b0812101420380ad0832008c31e80b5000e0f640a28fa70072487c111826b0c4e359c40d8843030610b42d8825283070a4c1ec883f0b5a169c93a81831ce6179c1aa80d104b23caa0a2c4110b6213bc475867d101500e600f800707b2101c37491a50a7a101433880b51eca3eac7d3820b04d209ac1a18f7f1ace38cc01c80e1028a106431e86690ce2001c1ec80b51eca082c11186271036210c1358d67080a3e9c1ab829388aa1a9c149420b8916063419c8ef9041612b42548dfb1f5e037401f8093053a0c0a1abc00707b219a433880b51eca007c37491a5063a106431e83a5071a088c12f84830ae64d84795884706ae20021c6cef9095a12a46fd8faf053a13a4585412b8112512c011828d022619a433880b5000e0f6409583758f020f842d88bfd196a32c49358b0c82570dd4207808905a2044c1468671004602d4245800707f60f640958f9d1ebe3e5432784bf08ee1fa439780d70dd2475c90f826904d60d0c7bc8d5f269238ba095c375081e022416880d7000e0f64011837502260a3433480890ce2512c05a86e923ae0e340958253084a0d0c2968e32884b487c044425384a6317a1c6c669289618f4338841f243e088c1c692e70905104629c868127250e9665b8cbb17fe2c44309846e86eb02241ba839d24b10e3640d884310321ee420f838d0fea2124241437588fa0a32129c42515f5008e31e8089051a19a40038023083202b420482528047001c044828d0cd2051c1da863d2896008c2bd840f083e094e2bd83b5138e2064802882f0b62094caa7889718790a4e2d883748047001c0448113051a19a41da8611028e18f4a25857b083e11f4338839d068a271c13588190f7220942d88253004619f47fa82bb08aa35d2146c28d080a10d4044944b000e0b442078031022610442438a0f07b20a4ca1b83a50c82190c3c043a59f363ed42ca83a518a64e4c29c4487800e051c27c848688231044146443581120a34202944b000e104431e840f086a121c64b87750dda18547fa94b526f9121e1da81470a3e2064802882f090e325a208c411003e00bc01580310cd6) (ReplayFast.packedGroup 6 0x2c0c1138b58815f20ac4148869108a0232008c0110ce2141400880af01621bac0098123083e01cc2d8863f18c62d4457f8c730a221b8411383a5063a4352091c505002202bc05880130c7e054462c8b691616327c21c82270dc2048c01c41518162004c31f815118ae309c5b38191161105460d98151169a041421a41b3982204143348c2c82a306cc03984e9020a05443348b0e820b041442441b38352089c9b68819103640144219449200213a463041a995f600d458940d58b7e0b02058c0b1083e0bb2058c013194a317c6178b6f195a2c440c086e10c2219042c282270072519c33a8819200a1ee43ff88250c760354122834d27b6413405885bd07362ffc2aa85592336201c1c240d5995a1d3c65d80d50e6506462748151844e0ad480040af8a0a0044057867120ca004c0a8863f0b6217c440c881b0ffe210c0c880730c2206cc0d483c9168630cc0c985110dc21c8c5f441a9a04a15fc0d441b38b6216e44378b1513d2144437081930e462bc20d4c5b12886180433a93db0b7a22dc3348cbe8323209480285b1032218440468ff5186610e460a41918b621e1c2188b831986035411385110dc2303419090d482a3004c2d88b1f18e233045c091af0c82144437089c7044e4354410833d0ffa14ba057c0110a0a02ba046c67d011902be33880ae821f435c2f840af802602bc31f810f16d230a4585822705ce4d84091c6770cd232aa087c63f20ca043c94b8b67169a17c421c84e90765043e2f8882110361f8c40a8843021e4094039857f09d21ab4353867527b616f421583eb1fee309a087c10f182211bc3e7410f8be22064802810f057617ac9ca410f98c24efc58940af985e2dbc8328c5f0c822c441b888210fc6206441287ff0f72184465686eb069a060465285850dc202bc7fb82ef0c7613ac26f8675048a0b2c389904d016216f41cd8bff0ab206cc81940af995a16d451d8b11044e32b465d80d517fe076c432881b253619a465b40118022141405781f1286e41941bd84e9083a107c31f8c810cd61bb472e8105a8820f3a057c505002202bc81280730ff6165c31e87750be219ac40c881b0dda20944178843046d02be2829437192e1dd433e82bb0c8a17c427484e51032206c6109005108602362c6937c802300448334061883e10741bd8c8b190200d627485bf2a09004628280110b2e00d40398503085223743fd826304ca097c0d4808d00e6140c214801300c201be3ed822700af02bc43d8b0a806b165c97e86eb048a004c31e826504be00d40f894370796107c20e8c8b00de2d6a01ac503085250dc01a832f022e015c030cefb1dfa115448e4035a86e00d402bcc970eea1f6c33e82bb044e18444fb8852802300443fd85970022141421488dd00c2015c51a40b18dde1022030c1510dde01d403b816506d20e2c3f0836f07a61a340699423082d015e46e863d00e6140c214805704d206a4030808d83e20f2c17383d480c301cc214850311ba088c0c9862710321ee4111842300261bbc1a687db0c2201841b081630daa0da408783d3075a508c231406180c20acc1bc83030f5e1eb419082db0eaa42c4082913f0711015e28180730852108c37e801304de093c171901b0566015c0f8832d0796107c1bd8b5b190213a411384391e05015e039842900261dd43ed89c71036210c35686a90bea13943198b07044e3bea008c505146a061c97e85050c7a004413782230de6165c02b81f124c2206c4219437192e0f2c1cb83d480af00d4197836f06c2057c7e040358c4e206c4218819104a4014a1b8c970eea0fec1a5828f183d004631e84f504d21bcc00886d50716481c1b0815f1f8243f2008c08d0a0a13d4242834d002243f41b4836b02be058c18e833128c600d434680570c22130ca1b83cb07aa107c20e880f0822322c64383a10c0902360ec812280af140c2148057062e048c15c84c3028a121a02bc1d9084e130c2d38473192e1dd449b86ec806b13d487e801305c60634214801f006a015c221808d01de048c0c88611286e1f6c1e58227016106462148190890f3c047e28d7521f23cda0c8c503286e325c3ba82b3032219f48e58d74890b49a4a2690fc8907059c1ed860c88fb0cbc1e6921288ef18f47fc446f89d20aea233c41f16a110d63348198845b16c41164431964216c4589442d826248fa212c81b03ee4ff41b8420d80260832210d47d170510563408198849b19ac126440fa1020dba1eac41f083a30720a8c3d502a1103661f85b1185d10261e6879085d70844137406780ce0bac39387d4880f177ca48440585fa4282149c12d0bb1080e149853283df080ca9a869703dd0f5e7d286331e510cd658f85b513d50b5693083d7103109fe19a827e849f0f4c127931105aa09ba1ffd3c123350fee3088a2c87b703dc283427f8c3209fa032c51900c90f46a0d869a875b006439d410f821e460a1bac68b07a106ce0d9856c8023064c008434b8cfa4c0a196c421083a20f2195c1f5034d0b362428306852323d4306428f991e414c5fa424daa3248fc9238407091108de24788a8830f05ac0c34231965a16c459441e583ca1d0c2cd82010e8a0f6c0ae853a83cb4e042cd8201052204aa0f1cb6f0b622e020f0c7e5039709b483e4147822210e40a3417782ee05cc0e181588303329421c8c5e82ab2c7c2d88b108267))))) (q (q (q (ReplayFast.packedGroup 6 0x305c1168611037e064c40c81430be1064e33e86df200a20940c9937c837f19f436f88392292219c1a8937c828714a40a1859d1821064e1a8839c8287143c20c85290a663042085c63d00220dcc0398baf17661b6c30881db02a202344e3833b0832213c287852927622ea2020c011167a238c4738b27110e0e8c36f8b53028618f433e8ff30c2252bc1a48151138e048c433886910da064c02088290e520d3c1aa8209048e08ac7fa86a910721dbc1fe84b507d60ba43eb88170e3a10f42e1810b037d050e0088b2714c2221c1d1926516a2050c2ce85b11699050e44393e9065a19f4308863f295e16fc0e681930446050a07fc01101fe004c53a42158022167410a40ff802603fc55282458b3e247a07fc01301fe2ab483b875082f7074c32e40ff8666004c1978ff310d21ca4433882910ca1eec40d867d07461b8c4538011154e091407f8611138e088c1a4839d0d520b947fa83fd008240ac90f84e101d20d3c1048a8713aa05eca35433380262a3a197c32f18e20ccc51194270ee50cce2f1832f98ee01cc63f832f1832001c0088b5717620c7c36f859f20ca4be437d832d0d9a18f4325830d1602089c86a92610a22208c62f87ab144e5252198c3950726196c710432f80222ec4197837316ad0cbe0098aaa85ab1a0416a432d865e0cb45a7432f98ca01cc635801117562a8c1b98c1302da31a4330822715fa0cbc3358c66865f18fc0398c6b0db61c5c2498671189905b6a7a8649244a05b4349432d80262a8a193c5430aa23a42029c0532a2a11ac2288d32863b03ccaa9431994ce0dcc53d43179af6151468543159e7a151472742ff857a44ca120c2110482004c9ad42ef84f6516c9179240821f043c9ca42ed993a2ee41d18c22856b157473285431cc10a9e06682a6856712841ee42a781760c62149ca7115050a3e6b084511ac50a2e00994c904b20b74908427d81a244aa13ac25905a64842122c073154e2aac53a8a8f155a0e8ca574237a992164415b420d846e2a6201cc0bd23690046a518039002226ec97085b1133500e601c801320d608348e242438b722a820d9c5bd10c104a62df812883271b6c1454039a94600e400885050e8d00e63388038831f278c2dc8ac08073528c01c41298dba1e9ca5a93f2822f11147ee41058c860412051c29d1eb500e601c8011159200e400885b10a0a2aea01cc01127be00e483b90650f0201cc00887fb0c7a40942bf80a316fa32f4654851108721b8439281930e8e301c19081290b7a4f6c33a8117229504a628886c9022f18543348cce814701cc39585b1194204143348cb080734194008803927be14140518cd31876334458d8cbd18da1b74392867d0c86048c1cd83a1132e301a051d3df002220242d88ca118b628a46594039a5fa00e4a438244807306cc107906725fa18f41f186eb00220d3483a80a306f21eb43d890b10ece090c171826304da0f04199870702520e6c0c78245022e05bc1c5836f025a53a4198868d08f212043a380390b4d045e00892fd0c7a419c10790650dd641d4094839b07c60d341bc87b10ece1eb4858835d02be045c0d387470cd211ec255869109b600e62de8809007205140e68cb2849f138c64d42458dd6004483a87248253419c09483f484870044375907521421c9205cc67d19b90046a519067002202e42ce86710d11083637586f702be0832116c07318350836193840f06d906ce3758912823b08b458585b913d102e605c86eb0dee0c9c375820d023902e605c81b30a0a090c008866d0d11090e00882430c961fea121c01120ca090c5528a971572295c5678acd0d12191420f82e726c219e43348aca84870c4c11d81330b621d5c5508ac1156e513c27485bf1dde0bfc77942379526107c54741db82a249820d4c5b5142d03be2da89e081731bac00892fd20ce18f42bf907503b607cc05c90a125b223c41df82370d720e6c17181f3000e08ec832827509760c5400780ef048609141e881a3023e05e4127841f15fe2d445f781a904f9093e313881910421ee43fe852f0d8e14441c28c02848b2fec6568b0b18b20a54655866908520deca898c82848707cc12185ed0bd63aba121ceb10bea3c3211bc00703671bac83a80110b2616c40d941f18cda28d20edc0110dd641d43c441b394ca089c52940c78cee031a0d4c7a90f461e4c3dc82a706be40ca0c8d3c726d900ae113802a811b210c432808c82c71844a8287710ca502de3708641135649749f9402b8c820f8200cc41d06fe1252008d4a3002202dc06293df0a16022c042802b0032141421784af12fd054640c881b200a210c0464011a9460042091c5792885028e19783b72a4e23c2008d3df20ca004201ac1f3052500460088505006a01be2028671146900d61a6801107c60de43d887670f5a42c4282806f006a00e61f1834d0b7216c405192fd02461c240f9866921424b641b28691048605141318ebd227e3b0201ad2fd0c7a004c091803916d22d345b78b67006a1082091d067078613644c885e10e0e0fc40fe816327d6034a01cc12318b232b45858c9f195e10e411386e10cfa00e2091c12302a22c246538181844e19820a8c1a9044e4db440c9005289220f408286691971048e652818116221b841138669082200e2037c06f017228d2037c0130eea325c037866080234f7c83280108163) (ReplayFast.packedGroup 6 0x10a403089f71f8a13a40a141498cd6004400980b10ce20534376877502721f6c18f86e30cee18543a3863f00e627dc0a185b1020a32020a1cc8311663232096c7470eea04e43ed8c970dbe0c7c308863f2a0a4e54432881b109e271c294849706e6307208ec66f022b19b402b4107963a16c458740ff86e6215206acaef0b622bc2058c789146a1c9405883c901aa0e34338811d0cda1d3c00981810e690356392878900261cd40f8874f146a1b9c3348a390ce2184c08e822701620f2478a821b1066046c50640b18f12004c39a801106e61e12055c583116d029e24e81070a06464c21494d525de4932049c013086e029a045c1ef051d00de1948274804b0acc2fb40158c8618fc5a9400383e6004400a826d000641940954003861207cc1fa814303a60c2c17c80ab00224bb4058801504da098c134800301fe009476a8edb1a4e3adc7568e4101c60b2c1aa91c8804b00540f983f501aa0c2c17c83090156050c0018263004a115477086331d71009600a826d03e60fd418481430006098c69686331a45005600a830b05f20c240f980d50156000c97680b11dba009401b845b08a634a201bced508da349a00ac30b05f20c240f980d50156000c97680b11db23b7c08a84511a563b8c130826702ca05ac00a8ebb1d66391471382d71d99000e01b8003007f09b437d403783e6000c012c3f5002b07cc13682fd002a00940c3816b1f82168c20392fd118900960f986fb02d6068200ad2d903a606f2001c00325da02c2001d2d903a60c2c17c830903e60354055801125da1c1c001801501fe416c24c85d500da499c1b2842880074b6400892ed0612149418582f903e60354055818d05fa0f8c0b781ab035a00940dd8003007600dc01e90f706aa00fc045846d012606fc8418f40812709a41318ee481173814a668fb6807f115422d803f210609a47a6403f88aa07341318ee6804b07cc06a830b05f20c2405592d900224bb4292816f026200946c68d79007e18cc6a182630bba4cac139403f9af2004484182691a8618b46c5402587c607cc04580d506160be418480ab25b20044976852502de06ac0d6950f031a039c84987670ec642f4012803f08a604b4049825b04c634e2096c35508720522049cd2f04d2352201fcd811aee34cc90182cb21063502012c3e3031a07cc04580d506160be418480ab25b24bb4292816f035606b4849876301ce04c4a8782fd004a36046bb920305960b1c6a08d4f04c640f411e85dc804b0f8c0c681f30116035418582f9061202ac96c92ed0a4a074c38384b102de06ac0d690930ece42f43b180e7026204b4a8782fd08a6067401f802525b500fe001803f213633d41aa8092833b114c22482fd061202740ce8083102e12b41d78d7504c60b2c211419d895a35aa049c26319cd00960c690930ec6039c0ce802519de33d467b826324060b2c6734025a1261d9439b80e70126372c2458491004a0a74a1c926d1aa106ae0d58d151a1a342c2298d1304c618cc68041ab831a037c101845503b600ec416910307321cb40d584e30e6e38f4049819d1b75080e7468e7d08b63a2c13186331ca107be23584591f3d01ae45d806a83b711542368e4704d23a0a0e6d10308b600ec78741bfa1261d9c397846d105a3c22055c4cb015648ac25d40ab83a6133c97180aa837b4bb438341438a4a02140de40b183e6135405840ff8abe00568d5801481ab0c2c033408b83e6022c26880b18fba1c1a055c087018a16ac284408d85c64282033c04100ce02ac197800700222c9c31e888716a619f40c988410d520b8c850907d0a29019e03390650659019e1978041015603fc18f80d500ce1b94055863d00820cbc2cf859d18b214440398c6d011a02c2033c0ff07c6019c2ce85b11079019e31e80670b62167462d410b8b3a2a8206ac0ab0216010419780ff0c7a0354a3b94270e15035681283e30c22019c06a881927ea144463094270f69035681285f1083216c49238c6080cf1844372831f0b7e512433e819301aa06fca8288671032210428884e709da20a42f8936d0d520e741138229048e019a085c041065e02ac07f853d0216010437b86cd204a02ac31e8011065e192c0a18c7318da064c40c82028287509c37b86cd040214cca4a87432702132c09580f70906041c97081ef2a31042e197804102863164550830d0215050e1978041015603fc18f86e5204a144405885b70c7a06fc308861518a219a463a40b18c7a001c5568c73061a207c05890d481ff18f40088905121207345d9814301fe2eba0e6d07725f61c6a0a1d395289216f44f28bac81ff19f430886e110ca219c434881b10521ca49b68ff50c721aa419d8225045210ec17f884f0e421de2055c041000e4e1c932871f0082001c9c392650dea1ba419687fb00220cbc07f810b0a2202ac5d9881f063e02c4328410b802220f462d863f17522bec0c982270c6903fe020938724ca0cbc07f8aa1080a130207fd2650ff603fc2d88c7281ff499437a86e9065a02ae2c58511002216c45d6863f063e023630881be80830cbc07f80410216499460a85b5142216c41b38c10808301040088373175e00440208373021649945d687fb17662424482821511b24fa436d861103b60544046832d0b620cec11282290be2213c2d980d5087602aa085c63d008200440858b9b063e)) (q (ReplayFast.packedGroup 6 0x10c81283d90652496482b818f008640941ec905d008205740e7815b24864d9a020d02507b2010c0448329010e0964170925920ae01bc020866b00950106021902507b2415c194808720ba096492c8ca32056469c044804105c200dc02880ad00de21ac04686690097026c02f804a8137273c04ac5b914f10236283815702760bec39f83551501022681283d900860ca492c808704b2415c651902b006e0df403791a702ea12f4337866d013e055c2148f6b1f0a39e47988dff06aa018a043c043204a0f648158ca3015a1a0c030d1a702e9017e33e8ad480973d4c1aa8e92806f017c01b4043a04a328c0258043008b490c03c801b008a011e93d81708087012c8128ca3015a054c0e283df05a601e40218047010d012e04482d905a60254046804b00c2006c0544061811a025404482d305b2033481283d900c208fc15b86710dee03b4367924e80c340941ec808905b20b4c04a808d194608e40308ddd013202740fa811c8097012c04d82390762018204dc23f056e19c404d408d81120334046404b80a2012c043c2b7010d02a69218176812b01bc04480cd204a41cc1ec8ca3015a0e6c04a86f70d9600a4111823b153219bca578a9a812b02541b9806f01120334812907307b2328c056839b0dee1bec365863d0052088c11d8a7f0cd619bca5782d517b902560378089019a409483983d9194602b41cd86f70d9600a41118a6b047652bc3378a6c811b490c32c4089a04a0f7c9a381c502e901be1c0854d04a215342c894c9204a41cc03793a500c253047d9866b0cfa19bc56a406fa04a0a4c0378254810f3774030406fa99250ca030ca4b149a0dcc5274057a6fa52cc3544035871e5142011c857103a1e5a005c5610e21000e02b866d016200d414b8087012a002c044800306e6204c0f1819920da1efc41a811a800702240588035052e021c04a800306061034030806f004609ec3fd863d0586089c06340898006004ca058013016200d414b8087012a002c04689250eae41b417387bf0f260864a2d402380160c940588035052e021c04a80030f9e01bc0448022810f19a402b400b8022002c118805b80264fea005c01102fe00d4113803501520044043880d05ce02c402b8297023a016c005866921dd02a6008800310b1021e336805680df000c3a54061800654ba02bc68900261f6c001887f00220dcc09c402384f601ba001c00301fe001c02b92fd261a083c31e866d0cd2008c00180350332078c210827b0cf201842d88b6b248220c436d871680c309ec5be8b6908ce163a02bc02306fa00d414b88730cda19a400180070332078c118832500ae008c01a827b07061efc41a942080af008c001839b074e0fd41f984210dce1232011c003016200d414b8023023a001c4094023816200d414b81e7025a1f6c0088095015206140db83290772035c9a94003816200d414b80230e8e047402b8321000602c401a82970e8e047402b866900c209ec3368781101201bc1d3801102fd01be33c838302321f04360886d24a1018666785b11961000e05880350e8e0a5c08e80570cda1e04030820f02fe1b9c37e81f30dea06d41fc863d07360f1c1e282e3103e01bc0bc94dd0f7e1ca435486ad0cea13a49ed8003159101bea3285aa80c3021c04281a4804702c401a829700c218f4a9d92fd00de079c09c831f0c7e1dd43338e55025a008c1cd83a7192e0dd482640238dda184c01a822704f6466c08c87bd1e2a1b9c011406f806a089c14b80b1023a19a433680cb06420354309827b00de0e6c8cd81190f7a3c54373814480df19b433494a700dd035631f88b0819718fc187408d951616c4544406f806a089c1778675209a0512030c035044e02c403086690cce1dd4037818506620e6c1de94af192d01be0588669006a089c14b801110e61a241b18661192e1b9c16286d080c300d411382970162025403086ed025a4b9c13d829510320b8c3dc83fe80c319b403080b1006a0a5c04a814880c300d411392611032184433680b1052e02541b180611162198440586e70ff64bfc10786d121de101c28793f480c300d4113926110321ee4030830f064209ec14a94b3070501860588035044e498440d88430cee0234354405b972616c45cb405786862ff201ac05701620184334836500de041c08a80d502aa413c309863f0cee04cc009886f064200d497e92ff041e10c436d87171036213c30f850f0a52058c58584e915f500d6058805700c20d9403780d50266004c437832106c6413c08a81550c7e215443986e3006a198486a84310a1e1b9c20386d0806b02c402b806106ca01bc439885501aa04cc009886f06420d8c827811502aa19a408382230452016c21886e701961fec3688407006a42842a482632641016e37186770c7e184c1d3871727ce1c0c286881b109e219c434861f10521ca402d814c826701bc099414d8a521f4a0a4c64b25fa1fec0f9875a80df19c402bc06100ae01bc34440ff800e1f6a030c01102920184009886f01fe2bda0a4c06102650476334809480c30474030414386e62992030c67100c21a22096c12d05a22fda096c5b110c5018633887750ce20184a1b4089874e0e8c18140618ce219ac0a48691028a004400986ed02721f6c64b85030dbe0c7c30a864300c214743a3812d02c616f427491ed06f60222030c6430e8e) (ReplayFast.packedGroup 6 0x9c02b81fb01c2080409191cf07e2555402340578cfa022c2f88819103640144218056811703b45e58a2917a501ae04d86fb0dee1b3403591cf20fa03fa035c6fb01b2026c046826320ce490c1f7802702ee038441b808b0d3a056c059813b00d50236921809b0df60384024867d083218f437b86d907e60e6c381886510360d242f880ed09d20fa465e8669011a333a06cc69d123d012637d809b01b2473c02486f70d9a03fe00188cf0a69036608990252486022c0f980ff01b216142da8a4081b3036404d8049204a03d418f9067159e334c0c8822704462c8417e8671232609c2045d24320ce0702035c06b00ce0d440454113a486419c08981c10226012406c809b204a07cc09c8acf0b6a278a09cc1eb204a490c833802702b204e437d826304be419c7fe9025248609c48c986690ce212b46ee8b0316422c640828b22827320dc20c869d027604e4035c06b00cd04ee254850282731a7403383551cfe343c21c863308aa01746634027804e5352089c0d9013603d437d8113063a059c0b082651c520d5470d41138df6026c8e783f8821b0d4c1aa8fa104ba3cf2070d24320ce1fba024c1fb01361a7419c86fb2486419c4f28201024604ac8b491cf009204fc023913881b3490c812906717a2026c20c86fb0c7a2f6c308861f10421f8c5d980d917b2161416f40d9a04a419c494876081371bdc366902520ce026c07080d917b207ec299888481c31a74033809b0dee419c0708a29021a1b345e981fb0a661dfa086c67d01361a7437b86d90df6419c085809d0056192c1cd841f2412491c57240e181361a7437d924320ce192c5e5810b073648240c08ae681371bdc366809b01b317a406a409b8dee1b3406a83390136080409b810881371a7403380f50df640949219067028a04e433f867d0cee026c2218445005e033c0ac8173027605d204dc0670272052404d80d906a218cc089927b021a38d42098e3881370f8c7fe864b04be098c070814d1a6635646a78cfb0f06056c04d414d8872330c3f29139021a49ea070c26304be05348fa8459089e03847b587831dfd053612f826323ea03840a684651ece1e0c77d414d9ede1e0c782414980ce0f8c0a480d91ffa058c0aa81531ede39fc1a981130702097c131814d1e09058e21c8655198505567fe806700da342c6a7835302260e0412f82631a66356414c81750402140c3388b2082a73ff423284591ece39d41a981130702097c1318efb029b1da48fa414986aa18cc73f8d0b08ca39d206cc5ef01b2119422c8f2c828b019c81292430d224a940ec806d099a052a09cc139028a3f847e4844f1b2505160a28fbd08b235d20a2c44b08ca360209cc44329f6111409c802f019e0bec0ac83551cf63a4c22e8e8c827707cc92384028273110c222803104a504de0e586fa82671bdc36680d48247048c37b86cd0a6608043a18175052204c625483da820f1bec3249243020d048e37b86cd292a490c83391ab03a2279207ac1230006047c10080f5021104b68e7831d07f1041e100810681eb078437d4045a486419c0f992d903820fe407a80448247047c91f411d965e0484503411b83fe13f417840d7a5f6035a08cc439179d009e0168027026a45a2085c64501ca4df2077c10b159a03bc08c810b159a04c43a94119a84a042c00141158a9a08da00cc641003103c60089072800b03c4002410b822a27840858a6d08e21daa085c01102164e4208ac1f50211042e1008109a0ca041e2cf94a30c1a181c095900f0e8a006c0e8815880e7041ca138072820f000c03981f520ca01cca5183010b3e041c92d859f2946068c88e812a820f419493a874481ff1a74033407393aa1c340398a8f294629d407f837314c103fe2cf80ff04a101ce4ea82430b3a001c5308073155a419c53a831f0dbe419437d832d0c7a019c076870f0402485434390d50a22079455040ff80ce03fc337823a81ff27542dc8aa102161722076c0ff01da2d4a07fc013154d03b60088baf00ce0dcc60b816d154d0396308867d10ca219c434881b10521ca42f88ff508921a9a06fc6e30cfa037a063cb5116fa031c5c0906516e6000c83b859d1706217404e40df8746048a063c0c714d1035e05490248197004453e945914d102c60658c0718162fbc05880a920ca1b343738c03181a027420c80d58a66000a065ca8b018f192405486fa81631bdc054c59d0005027e322867d07f65104353409d8c8a18c204dc09b1a4e03946ac409b81c2037c761409594ba29341138a7e81230fdc569408da6fa52d41e740899502004c59940878b762d8a020c12f008201bc812808705263c940468d6502ce057404480b31cda273c092809103160a9c337910081233a8c96e912505563d82046c04100de409404382931e4a02447be808d1d8a274c09b85a081230104037809102b602cc4e781370129024681280870526010419c806f1e4a3b2c04d8df908021cc43d9809101660dda048d025052601046fc91eb25ba02449218297220246aa04dd0d3281e3bdc14b81091059023607082bd02b6477c736916f1d450226020806f02ce057476280b314e5021e0209211205641740288087050e0aa2043c04120ba0ca40379025010e3b140ad94710166415c04d4087a0ba01049b4806f14e602cc0e492432355012e33e8a0880872f8433b8bde8083))) (q (q (ReplayFast.packedGroup 6 0xdcc4604001803e01f404080170002485c3c68795200a212c2da800320ee271433e8ff3288611dc48c4001802e014c009800100ae0114063405780a6005c035837300ad01ae2da801e80af27049ef8918802f014c02b806b00fa020490b87951096528c97d92650c7a510c33e801680d70dcca51857d1241015e00880530026237c009859f25f61beca7a88ff0c7a037c47d4053803e014c0ea81d7021222d2029c01f00fe01f402985b5032e22d42dc811f249a22ba029c07d01021d7c3c982a50102004444f875d0f723ffc45083732056226a00fc001003e000400c805710f900860008019004221f200bc373124d002606b8017001223fc00988bc801300040358008804316e44a240098012005c00c837300a5002600b800900424bec373807101622464a0183cd08fa0a0c337870480e316d400b8001112a4bec444806b8ce2022a010c001002e008406b889480af0dcc02b4021802e0df400085b50042035c4e285990ce20932010c021006b4bec0014021802e01aa00fc875002621c200bc66b000219c400b801f0116008400080830102195c33c883510d2511401a85bb111a184c4fb8880806b260ca51890c803f19c400f4021911e16ec4c5401f803e19bc4c6401f800219bc2dd8892802f19c4000801910fa16ec4a040018002509c00140098022249a000c01900fe020c04080010cde19c400482b1002e3a7c00f809e802f19bca9183008013005c1cf80090ac9005e00b801f8b32023a00bc0170ade020c03e866b0ce219bc03d8e0f003e384430386031fd214dc0f486b31c264a8470185430042378410b80351bee023c37f907b136d0086041807d23e5007e03e8083002e15bc15782ad1be20a5c2f4818d003e37dc0fa81df1ba5007e2d182d924de0e3c375821e802f19ac338807f00fa4ef400481a31b8e07a40fc802126ee36fc00f80170c66373200fc66b0ce2007c9e185230b5100860fc81e9050601c4362801fa7fe023a004c5a524b500060c68019011a004c04a801f0cd208742cf81030002129c255911d095a025c04d93070c1900060c6807d034e000404985650946002200fc59f012a02340c6807f0102171c0488429014203ac00f809b241e3a8474e84651a35007e075809f0336008430684fb003e474a050c0950655027e0cd860d05220772004c0a1001201f40408ce91bd614ac6f2409b8142002403f80831d56347c70f852b1d490256097808c812325942db8960811b10cc97b859f011a024404a88e1043a01f4040898912fa232c4b0898d083e1914a39409580fe01f424585b7085223344cc8965044e10740c28e9b04263712048c21d0d2902362cf94a306024a7492d85bd011a024475f87bd0f7e200c3c9809512220dcc4a24095810201f42db88e1012a02ac4a592171365025603e8081127a485c1974091810601f4498892d126a16dc2c1892f093e12ac707408d80fe020446488d111862304372838725f6236a00cc08d0b3e0062047c66b0cde19c40478965133e26644d2897d2416107432293b2811f020c04085b712c226244c6849b131502360548018811716d42d9888280d716e44d44057802221da029c95d25f6253a023c329051501162da8874805720ec41b808e80431ac411a40198df60114003802120ce0064597802b004240948338019166a490c5958047018e2c9c21c809f06ae0b02023c021204a419c59a9243165628a45934019804200ac37d863d0dee1b64367924320ce006433e804711de0cb402b8b3900a60e6c1c8839311220fd49c683f304f23ff41679275018e04040fe82e301a602cc355929710862104418900528421c040cc85bd0599015e9218047065a0064010802b074e014e0858b74808f0064033802b004228a406380e113ca048c2de939510ce200c09b80ab14c90066010902524862dec5ac802b1712011c0638019020a10d45b24047804240940fd8123114500ae0038021170e011c0cc9025171e00ac37d863d065e02dc09480c702462dba023c021008e172ca13812313f601262da80c6808f00840038b6f0cd21e3a015c0212486001c5bc4021808e00ac0778021026e0382010c021026500ae37b86cd0042041c06a402186721bec31e9025248600840158649025a20dc07681070cde08ec35b866700a6164c0488ac302522b42015c021008e0ce407a86fb0c7a4094921883701da331466f8439004e00ac71c804919a214040948fdd19b6109c8108669049e3f52024c1fb02465552015d243198a16142c18cd1024632ca010c419008e03d437d863d0dee1b64812924320ce0f8c308804900ae2f840108aeb03ee089c1b882db104e208c3d58341064618f41b888230f2a089c5e78611065e046401588d70c761a14124877921c643443cd828128e60a8406d82f28043490c023804920ce015c5e7902517c2184420c86fb0c7a01ac010832f0446188c40c882511ae19ac5ee406b808e03bc02bc66f24861bec41b90670c9204b402483390476025403986b700a5012637d8049008b192408380450df6192433680a480930c7c308841901ea1bec31e8049278e188a024c0470df603bc197831f0c2218f437b86d92486088c1138021162e22cc5888123284e0cd2010c67105fa008437b86cd20ce10a48c9827102ce14d2023c06b0092026c20c869d06721bec31e924320ce) (ReplayFast.packedGroup 6 0x55c7cc8d5f016202a47c994fb1f2d00de18b8d0b1a820d5453d400b8026002c07b80368017004c88e800b243e3d748d3400b8026002c01bd1a708be01e2005d06501e6035c009800b0212109a005c00b01e6172c3058002801703cc05d80bd2a82035c379816b0b3e109c00583470b3e05ac008801302ca172c88e800701ae00241ec86d523ca4c3c00f8dc3006e25bc32389db13b227744f185510b0100de0088013139d007e00480070022035c00982928017035c21386f3017e02ec21f945d0daa47942d7400980260ca4004801f00160d1482e8037234e172c0b580f701fe19c402a4037806e417400486fb02be499401e40378016007c00480370dea127c205926506520d1482e8051001648f4003801101ae1a9411982110cd20a3490880bd020a04fa01bc4a9001700246c7800b0012004482e8039006e00f40b586fa806f41740af8036807b172c00f8009000e0044023804100b6018401e8e83013e3a2a030cf4d013e3d0202dc009000e00440238d49007a344a020c5cb000e0044023804100b604e46a1803d1a19016e00f80070022011c6a0803d1a1501062e5801f000e0044023809b013a3cec73e803d86aa016a01cc00924c9002e004926506520d1482e8051000e004406b80390015007e0048d8f06520d1482e8051000e004406b844501a2002e00f82588013004c004800b0b96055c336864a801300240089065006f41740ae815b24ea01ca005c00920ba0ca41a28013001600dc97b803d0c9619bc35b876d0e9a4684036403d802601c201bc00b20ba172c008800700120104194834500a2011c06b8013006e403c80e80bb017e328c37b80070022035c00986e900b6179c222896f0c3a150c09b80df1f2d00de82e923d06520d1406b8011000e004c0049061006e096410880c9001605d408c820526e603ec03691d70dd2111201bc0bd097a0182005c5cb06520d14009807a80131bcc00492f90b3a016a004c329068a4174379817f000e004402380d70b2e4be42ce816b02be002c01e80091116027c01b835506a239d473380ad28b900de7268f2d06a651740568f1e8013001c008804706520d1482e86f302fe057c97c859d001605a42cb80d7001202847268eb51e5a0d4c78f8037001e3c6c79983eb028d0286003801101ae0d541a88e670d6e04fa01ecd0906aa34fa005d05d02d2057c0b581250b2e1bcc1948345000e004402380d70026002c01e835506a603f40978d231a7a00dc0508d3a81fb1bcc2cb905d024a05ac0af816901ae00440038329008e002c01e835306aa0d1400980fd015a00dca2e8f1d01423ada07ec61d00123c8a01ec329068a417402880070022011c0c0803d025e053c30e9211042203f20a7c329068a001c008804701ae02b401b945d1c82398473e8e4f057a053c34e813e8303001c008801319fe34041a88d07006e3414050c3eb0419002e3798067014206046858d0123ae002c1a880ad1a0d0606379835506a6350469e91d7015a002a02dc01100b505fe298929882f341ec001416f8106048c762416d819a41a20b1ce07013e33ca0aac15519da02a47024155826e02c4678414d829a3a9c0548d1c829b04dc0a6415394d629fc1b98a98829b02c469041498b9e180a0a3c55100f905160758c42827f328c056850a8277030407740678892019a09cc45300cd04de2288066825f113c033412d88d2019a094c45700cd048e2258066824310e4033411f8b0a019a08ec58700cd010600980408233035ca374037802600da037c01100dd011e06b804680bf1bf402f41138c7e064a085c011273d03b627480668147166c09a402181da00846f382991bdd008601080a2820f042c033410382a217c206fc0df158e0e8c53d408b8116041c081928c820f18a4193408b81164a342a28fe0820b035c0568f3e82070c542a2862b1fbd04060338111028e15ec99783b481ff15c4033402b8056019a07ac4b5096635da076cee91bb60a6c77640eb8c82019a072c41b00cd03862e9860681b7160c03340d989c6019a036c06d00cd01f64a38011173e2a540098b4101b630dc06f92fb24ca30e4033863d186a064ca5c867d02160364420822707560ea4353807d0d51037e61985b10046167428b90590351036e0298a9481b303949ca40c18c86019a05cc64500cd02de2728066816b117403340b188b2019a055c46500cd02a62358066814b04745e140a188c2019a04fc45500cd027623680668137116c033409783a60f7a04ac41f00cd024e0fa804d88060132048c0910d0219dc66f40918172336a039c7eb26d1019e039805300cd023e4ff812116490236413863a8117150c2fd4035806a156a041c0b507ca0f9c7614081818203142f3403588ea0f5a011c011182230ac0118c2f006a30c45498013167e2e74308867d297227dc1138c1d0ce22bd2011c0030afa2a4a000c001004501fe000915480fb00049cb400b8016111a007c0ad001d00de06b83d9194600da03dc91500a901c6049810880d7172c00140578b3e02a2029c20b0c920116932800280430a6c14f8ee8803f0abc12040178b3e000a004c4c9001653ea000c00100320084452800920ee2572004c0190002008410589590b3a007c92384190b7625042da8669129e24f41518951013a252a000c0010012005c45f80131131005e00480010022)) (q (ReplayFast.packedGroup 6 0x18ba05dc0110176490c00f8658817b03bc07680c720c6034200fc031017e007c9218446803f03cc07d801f017a41ec01540bda65601b204bc0ef01da032a00fc0fb01e601b400f8031003a06c4325404b809601f200fc09720ee025c83380f903fe41ec079906701760d6405f80bd222605cc37b86cf02b6007a07cc0f301f23ff4175409781f603cc05f80312656110403640198032025a0a9c01902a504fe00c813e828b00640a2410180320402047c019011d003e00c800e81970064065406f803201ba0b5c01904f905a600c829282cb0064176415f80320c420aec01923b102b600c80ac82230064088415b803209620abc0190409053e00c8ca2828f00649b94143803246c2097c01914e501f600c807c8047006401141258032255208dc0191521046600c83d8821700646214105803230ea07ec01907bd03c600c8b4881d700645a540df80322e8a06bc0191749035600c831281a3006454b40cd8032293a064c01915f102e600c8ba08163006461f40af80322e9a046c019189101c600c8c4680c3006427f405380320c6c1ec404b80220c6200bc019002e035c0468007009603c402d859d085a001c0298373002b00544e640538032004400389cf0b6a16ec0658a770cda0912025c0d7002e012c028808d000e509c030837301ae005c02580510b3a01cc83d805300222f6c5f08bd102423f5408f807b06024be43d086cd0a66106402e86690085012e029808d0022012c1d180af000641ec2ce807300e2145c82c80d50f3a106415d4071979e01c45eb40af80a6012c04683a3015e18f41f280170022167c18092f925ee183430181c70d9e1b2c0ff85bd24e2540c4918bcf141204847c385cf04c609a432f82210b762f1c09a8bba815f023402583a300a600446c79265000616741b3807301fe1064058404b80a602bc6c792650006167437c86cd0a6610641b3808d0022001c05883730096005406089fa81631e7407582bb1fda2f3c08f8bd6815f0064029801701ae0234008863d00960dcc1a48bc720f616740398bcf02423f547cf811f015a462c5eb8fdb06021a045048bdd0b7619a45dd404b802e001c1a48b6f20f616740398b7902423f5408f80c7060200544fd401781ae02340038527002e0dcc00185b924ca0c0431e89fd139a0e8c029834913f5011629380030b720c044f740178a4e005c0088527015e1a7406b80450c7a000c2dc830125f2180c442804b0db206ca022c527008902be0088527000616e49328301139e1924504405b8022016a046c05724860064057808d204a004403e80b102423f52058c019254a49c42228fef1fd602b42c440af803202348128c4520ca01f40908fd5106e01cc7df809500450236832808d0032048403e408d803201f406d802300e640940468011000e02ac9ff81c70b7a0d6473e80af174a2e9ca828ba2815f0064008835506a63cec7cf82dd012d02ae00c811f018e30fc61d807b174202e416086df0cfa0c7c308853f2295028600c8007048a032a046c0190022001c832807d00ae53d437d8a5f153229cc370863d0c22048418f80a1023e036c065802305e2146c039815b1cfa15041aa884f0119028600c807d02423f5441b8073041a3efa04fc0430d022f32048c091012a104204ec0310111018603089fc81130cdc14283908083033c05f80d109960102043c019000e03c203dc0070032042c0634073a0f620dc1824061a0ee0182038c121023e3f52030c0151712006400a8061120241ec5bd8b4b00e207540eb80c70032167414886070c1a528c83d80f125f2499409586cf0d960484a7d807707b64074132826d026a020c0bd822080e300643088061002a2e3c31f907b16f61b845a5859d0b6a031ca518b3525f21b3409085330832187c40c8823104a1f3431d863706a219dc1f681990cd62b8a030c019002a035c2ce94f501e10056030866d002901262cc85bd0c064eec1834015803201242cc907b20ce005403e8b7916ea2cac1d18106802b006402486db0b3201c45a48b45002a19f409086110c6e0b0441485bd108a4e82038c0490b32419c36d807301122e1c09080eb0c2201c4a028ff080e301c420a407380e60184024807b25f21b34a44859925f21b3429980150dba026c2de80868137166430180a7060d021e2cc813525f21b342998419292a046c380886110ca21a426e881b0e5218349ff81c728861aa40b385cf01a60b8c125826f044608bc3138adc80f7091402440738cf20664038c66900c301842dd8a6280c327cc2cc94a30afa499431e92f90d9a14cc20c806109ba4ffc2de85bb16be043c5b1406180c200640388b45170e0e8c1a440718576021a030cb2f05762cca009c0130005016e0a18a7880274bec028805b0026001c532405b8026004402d401380c20044009857d24ca18f4035c019004601ac1b98b6f16d604847f98611057d01ae00c8023178e2f0c0908611015e3fd2030c0550005016e00c802306e629e202ac0190046004400392f72089014600c800700220eea023c6e30cee1854090914a80831b14183403d9a160d4c6b0403984ae0954066802d02b1001e003806a803f05a48ef93cd0ded001e00f80068013002401c8d6101563e8201cc123025e3592004cf991abe02c47c94007a5ee002c003859f0022035c00483d90b96004c122866d0852) (q (ReplayFast.packedGroup 6 0x942a385430aa6390a012c0070115000ea7a8001002e0024303938b06b2000a010c03f001f000400b800929ea003c9c58658801f0024013400d801253d48128007001e008437d92f70c7a0244012806b001a3b1413680278256181a006c007204a53d401086fb0c7a4bdc048802500d64be4367800f0002005c004814f015a1fac283807504da45fc338860702f6074c029800d1bba2b841b98aea804b53d401092f90d9a4bdc000801700120bd42998291026204aa010c00729ea003c00080170012409409f938b0a06000c83d807306b2019404894690cb205c401280f700ea049c1f383e50a1640a471f80c5099a0184136819f011200d2007d02529ea001c0008017001e00840bc80b1271604fc04694fb012251a409085bf1f450086007800729ea051406b8001002e002481286fb25ee53ec04881210c0e04ac010806902323e84013806b03a20d6a010d4f5000e4bdc04881210002005ca7d86fb001e03c40858009099604ac1ed807700ea45fc1368671043a00340648021044e05ec77a400f800e53d4812808d0216184406b86df01e20c7c0a28001002e00241a8800f25ee4be404886cd024218ec413884f0a22008c3038291084a04ac1ed86710191003ea7a9025011a000400b8007271602c492194fb012251a408f80988003490c26e800900021834099400b815a003c08b4001802253d48128007000204e40334001800e53d426e80090c1a40940088419005a002c41b8ed701ce00040178fa1035e0f9c01e802b1af604ac13482631fba3c1479e84b700760b2403f403da39e3f7c0608144805f4094a7a801108321374004860d106e001c005802d1dae000405687eb2316473c0cf8fe11fbe18ac79e40019f120fac0008fe1005e3f742f98105016202e42f88113103100be0b6924a80033e2426e84b90ace02c409285f300023f740078fa0805b04b409b80bd0115007e055807c80130044004401b9f660f947c840098012007c001400b80f603b45c78be106e60232004c00b003e002421484f7029100260fa803d000e4094a7a86fb0c7a007c97b805500d6014400580ad00360254072800904da09940b080b3014a037c71683e51c610026812800b015a007c03c806d001213dc0b2401b83ea00f4003902529ea1bec31e801f25ee01540358051001602b40678f99008205840ac8079005a006c01788110201010671b800702e639e413683531f0a0f94047403d800e007c04981670dee1b3400594f503ea01e40369023098e169a013c61d04ca00f200fc00b003e010400b401f801610b426e814902ad002e37d94f5204a001c008805d001601cc013801f03ea07b497c844d0d9a1b2ca4a853302ce026c0a18017008a39fc0098d7b01c601342d2804f1d52245c0b1404d80e635eca4480d305725254093853329b63f3c1be804d014619c41258289268600a479e8f6f02c609a40318f88809b12cc299807323fe058c3cf849103722ee45de81071775011631e907b00cd007e005907b204a444c28b9359060e416409e801f028d009e83d81828017419402e80110df618f4a7a9025000e1114013800b2732408c0fa81ed25f21b3402a80510242004c3bd80951f72029c2d340139cfe0d4c1aa8fa11e7a0b7407e400b800e4094a7a86fb0c7a004402e8027088a005c00580671cfe0434003902529ea1bec31e8011002e019c02e8027088a000c0fa804d0026059c135804480cf019c090808a808b38e4782833f0089026609085bf1fb901360038173009a01b2013c44502c2070ca70927502b2009c03690230b51017600886fb0c7a53d4812800700ba070c04c801727324bdc1ad80b580d6015604580bb012a015204cc63d016a04dc05f853d01b602f41ad805080bb004437d863d29ea4094003805d002e02d40548137017e14f406d811f088a014405e81f503da4be422693ff0d9a1b3c36594950e7252240b380d31a160ae406380b7141216ec5dd8135040e092c6a08099049203443be80f5205a169485a814c813304dc05480dd01d205546ac94cb0131034615c84f317761fcc09a90e3040e092c1248d40816f034c06393ff0b7a18f405b80d117b602bc5de85f10ce2206c3348aed1086010ca2140d181a6031c0878bb90cfa09dc6c040c79a1600f41aa82dd1a8102f608f80c700f602f4055837302062f4a05fc0b50c7a419404540bd97ae0dcc058408b80fa024405d85f102a2022a02ec01129ea409400384dd2732408c84792f725f21b3405e8091017612a42998055012a017415d86770b4e11fc66540bd8df653d49cc92f90d9a423c008863d204a001c06d809f00a101ae06d805180d6014205dc07d17960dcc5ba409180fa02445e7400b80621104005409f895214ca045cbd106e62dea01ac119006901e69219067000e110c017840302ed002e995801f003a01b407f8079203a0994005827f023202f49218100801701b407f801704ca1924136800b0d22022c04f8fc91f7218cc798409f8d2204dc7c08fbd0d46104406d811d09de4bdc04f807d01230dcc5bc408b8d22019c05a80911fc1007e04586f70d9a007c299866d2325007e05d801f01ee183400140bd817a3e847d680671f3102f605e8f9f02463e5a05ec0b5026e3e4a045c0bb01ee002c00f860d00ee005c045817d0179022e05d80770c9500d601a81110116) (ReplayFast.packedGroup 5 0x2b8013248653ec00880030012000481280070096048400586fb25f21b3400a80050d7a0352002d25b001a012c00280db001e14d429982f706b20bd484382b5002e382414f823b1e0d005e0248f110b4d00160378f3d1f120af47ee85c10b86169c2d4800524ea381c02c829f006e45fc7824015802600042ff81088017012c09094fb0196047c2df806f00163e8479e8fdd06a205b4040812f02be152c7624013802e00040038011002a025c06580d90cda004a00ac0072486000402580110242000c0068009002e1bec18080190152036c00780731eda0bc400a831d0476054c1138d3280330c04090800d0c9608ec0a9866d002616dc0078073002a089c7824003802219bc00380010006490c0258019088a04ec090864b1fbd006600080072486006c0254003800e490c000804b0006002481280ad0cde05ac335869100be006400dc11f014100660008fb300363d4c1a8812e8027046c531837314ed000e337800100260044042924300124094003825507020074335809d007253040018381009601bc02f81691ce6151c7d340138022000408a400f80b6008a006c011019a292c1b98a4c8013000481280868007095412b80310eb1000600892430002005ca7a80092716000c03e94fb001a40940038121002619f400780f70a16133400f8fe0802740940048001002e53d49c59469000601f4a7d807b015e047c009927529c216a2004c00901c2000c03e802106b6008c06d8001002e1bec004936722fe46ac31e94fb001a40940038121003238e4782833f01d50086001807d02421bec31e800f04ca000400b80f7000601f4a7d800d001253d48128007003202bc075831f0042052c056861c80431a440388677008e3f842a08e848033540c2de8606801f002432c4003801e409400494f50006053c0008017015a04fc30392f700321694a9186f70d9a141c25485330d9e074c029817b0ce205742de86fb0c7a0e6c003917f004205048d58055016a01440ca8ddd0a22155c4f640218002005c8128003029e02b437d800929ea04fc30392f70dee1b3428384a90a66462c33481d30b7a53ec31e800d000e015405a81212a06004c0218fe0803353d48128003029e000400b80ad027e1bdc36681190a0e002497b84a90c0e006416e80c303a61b2ca7d86fb081616b40c4800f22fe00a403a8032801f0024a7a90250006000400b813f25ee1faa001d2430002005c00780f729ea000c81084cb25f2141c366809f0002005c00780f729ea000c81094fb001200840418ec50252409400380b48007000400b94f5001253ec01080831d8a04a40b790250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33497 : (runProg 6 (evenMask 217) (s33497,get4 s33497 0) p33497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h51 h64 h76 h94 h100 h109 h114 h124 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s33497 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),Z4955,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1672 1),Z5550,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z7014,Z2498,Z2498⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4075 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R Z5099 u20 20),Z1049,Z1049⟩,⟨(R u109 Z1908 109),Z5708,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u51 Z2836 51),Z7275,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨Z387,Z4312,Z387,Z387⟩,⟨Z1221,(R Z5255 u100 100),Z1221,Z1221⟩,⟨Z2076,Z6751,Z2076,Z2076⟩,⟨(R (R Z3232 u61 61) u64 64),Z7545,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4520,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1461,Z5400,Z1461,Z1461⟩,⟨Z2243,Z6868,Z2243,Z2243⟩,⟨Z3506,Z7705,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R Z4996 u100 100) u114 114),Z859,Z859⟩,⟨Z1729,Z5601,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z7064,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4135 u20 20),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5128 u20 20) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,(R Z5755 u114 114),Z1954,Z1954⟩,⟨Z2885,Z7339,Z2885,Z2885⟩⟩,⟨⟨Z459,Z4359,Z459,Z459⟩,⟨(R u57 Z1242 57),Z5297,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z7598,Z3319,Z3319⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4576,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1557,Z5436,Z1557,Z1557⟩,⟨(R u109 Z2332 109),Z6888,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3551,Z7778,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u114 114),Z5028,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5637,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u51 Z2669 51),Z7195,(R u51 Z2669 51),(R u51 Z2669 51)⟩⟩,⟨⟨(R u71 Z324 71),Z4195,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5156 u20 20),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7433,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,Z4427,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5343,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2193,Z6811,Z2193,Z2193⟩,⟨Z3386,Z7616,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4663,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,Z5466,Z1585,Z1585⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,⟨Z3596,Z7809,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R (R Z5076 u20 20) u100 100),Z1002,Z1002⟩,⟨Z1831,(R Z5671 u100 100),Z1831,Z1831⟩,⟨Z2761,Z7241,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5205,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2038,Z6713,Z2038,Z2038⟩,⟨(R u57 (R u51 Z3032 51) 57),Z7482,(R u57 (R u51 Z3032 51) 57),(R u57 (R u51 Z3032 51) 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4471 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,Z5369,Z1384,Z1384⟩,⟨Z2223,Z6849,Z2223,Z2223⟩,⟨Z3467,Z7656,Z3467,Z3467⟩⟩,⟨⟨(R Z783 u12 12),(R Z4918 u20 20),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1605,Z5507,Z1605,Z1605⟩,⟨(R u109 Z2443 109),Z6965,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3656,Z7829,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4963,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7019,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5105 u20 20),Z1060,Z1060⟩,⟨Z1920,Z5714,Z1920,Z1920⟩,⟨Z2853,Z7283,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z401 1),(R Z4323 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1225,Z5268,Z1225,Z1225⟩,⟨Z2080,Z6756,Z2080,Z2080⟩,⟨(R Z3237 u61 61),Z7550,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4531 u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5407 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),Z6875,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3524,Z7714,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,Z5003,Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),Z5610,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u51 Z2619 51),Z7103,(R u51 Z2619 51),(R u51 Z2619 51)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4142 u20 20) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R (R Z5134 u20 20) u100 100),Z1103,Z1103⟩,⟨(R u118 Z1962 118),(R Z5768 u114 114),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7379,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4368,Z472,Z472⟩,⟨(R u121 Z1268 121),Z5317,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2141 46),Z6788,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3335,Z7603,Z3335,Z3335⟩⟩,⟨⟨Z705,Z4587,Z705,Z705⟩,⟨Z1571,(R Z5444 u100 100),Z1571,Z1571⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6893,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3568,Z7785,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5041,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z5651,Z1819,Z1819⟩,⟨(R u124 Z2710 124),Z7214,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5172 u20 20) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5811,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7454,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z518 u12 12),Z4434,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5349,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2200,Z6816,Z2200,Z2200⟩,⟨Z3422,Z7623,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4690 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,Z5472,Z1590,Z1590⟩,⟨Z2426,Z6926,Z2426,Z2426⟩,⟨Z3611,Z7814,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1009,(R Z5081 u20 20),Z1009,Z1009⟩,⟨Z1835,(R Z5677 u100 100),Z1835,Z1835⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7258,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4271,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,Z5215,Z1202,Z1202⟩,⟨Z2047,Z6719,Z2047,Z2047⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7505,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4478 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1388 u92 92),Z5375,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2230,Z6856,Z2230,Z2230⟩,⟨Z3472,Z7662,Z3472,Z3472⟩⟩,⟨⟨Z788,Z4930,Z788,Z788⟩,⟨Z1614,Z5514,Z1614,Z1614⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,⟨Z3665,Z7842,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4979 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5588 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 (R u51 Z2509 51) 57),Z7024,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩⟩,⟨⟨Z268,Z4108,Z268,Z268⟩,⟨Z1073,(R Z5116 u20 20),Z1073,Z1073⟩,⟨Z1928,(R Z5732 u114 114),Z1928,Z1928⟩,⟨(R Z2872 u115 115),Z7288,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1229,Z5274,Z1229,Z1229⟩,⟨(R u57 Z2086 57),Z6761,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3257,Z7569,Z3257,Z3257⟩⟩,⟨⟨Z654,Z4556,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5419 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2272 76),Z6879,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3530,Z7729,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z5009,Z892,Z892⟩,⟨(R Z1763 u114 114),Z5616,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u51 Z2629 51),Z7141,(R u51 Z2629 51),(R u51 Z2629 51)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4154 u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u118 Z1112 118),(R Z5141 u20 20),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z1977,(R Z5775 u114 114),Z1977,Z1977⟩,⟨Z2910,Z7408,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z479 76),Z4383,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),Z5323,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨Z3355,Z7608,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4610,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1577,(R Z5451 u100 100),Z1577,Z1577⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6897,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3583,Z7791,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z964,(R (R Z5061 u20 20) u100 100),Z964,Z964⟩,⟨Z1823,(R (R Z5657 u100 100) u114 114),Z1823,Z1823⟩,⟨Z2738,Z7222,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),Z4219,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5179 u20 20) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5840 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7463,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4447 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1346 28),(R Z5356 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2207,Z6823,Z2207,Z2207⟩,⟨Z3428,Z7627,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R Z4907 u20 20),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1595,Z5480,Z1595,Z1595⟩,⟨(R u109 Z2430 109),Z6939,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3632,Z7821,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4051 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1018 u92 92),(R Z5088 u20 20),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1839,(R Z5690 u100 100),Z1839,Z1839⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7263,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4287,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,Z5228,Z1206,Z1206⟩,⟨Z2053,Z6726,Z2053,Z2053⟩,⟨(R u121 Z3060 121),Z7518,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4487 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5381,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2235,Z6860,Z2235,Z2235⟩,⟨Z3489,Z7671,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z795 76),(R Z4940 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5531 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2461,Z6986,Z2461,Z2461⟩,⟨Z3690,Z7847,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5595 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7033,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z294,(R Z4123 u20 20),Z294,Z294⟩,⟨Z1077,(R (R Z5121 u20 20) u114 114),Z1077,Z1077⟩,⟨Z1937,(R Z5739 u114 114),Z1937,Z1937⟩,⟨(R Z2876 u115 115),Z7303,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1233,Z5284,Z1233,Z1233⟩,⟨(R u121 Z2117 121),Z6766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7579,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z679,(R Z4567 u114 114),Z679,Z679⟩,⟨(R Z1499 u125 125),(R Z5425 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u124 Z2280 124),Z6884,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3546,Z7772,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z911,Z5017,Z911,Z911⟩,⟨(R u51 Z1773 51),Z5624,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 Z2635 51),Z7154,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4179 u20 20),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5150 u20 20),Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u118 Z2917 118),Z7418,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨Z483,Z4418,Z483,Z483⟩,⟨Z1288,Z5331,Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z6804,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4650 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R Z5458 u114 114),Z1581,Z1581⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6909,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3589,Z7799,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u115 115),(R Z5069 u20 20),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1827,(R Z5665 u100 100),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z7226,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4250,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5198,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z5851,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7472,Z3018,Z3018⟩⟩,⟨⟨Z545,Z4459,Z545,Z545⟩,⟨Z1358,(R Z5362 u100 100),Z1358,Z1358⟩,⟨Z2214,Z6832,Z2214,Z2214⟩,⟨Z3446,Z7632,Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),(R Z4911 u20 20),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1601,Z5493,Z1601,Z1601⟩,⟨(R u109 Z2438 109),Z6951,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3645,Z7825,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4068,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1023,(R Z5092 u20 20),Z1023,Z1023⟩,⟨(R Z1897 u45 45),(R (R Z5697 u100 100) u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2827,Z7268,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1213,Z5244,Z1213,Z1213⟩,⟨Z2059,Z6740,Z2059,Z2059⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7538,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z599,(R Z4510 u100 100),Z599,Z599⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60),Z5387,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60)⟩,⟨Z2239,Z6864,Z2239,Z2239⟩,⟨Z3500,Z7697,Z3500,Z3500⟩⟩,⟨⟨Z799,Z4948,Z799,Z799⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5541,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z7005,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z4956,Z804,Z804⟩,⟨(R u1 Z1674 1),Z5552,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7016,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5101 u20 20),Z1051,Z1051⟩,⟨Z1909,Z5710,Z1909,Z1909⟩,⟨(R u51 Z2837 51),Z7276,(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨(R u1 Z389 1),Z4318,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5257 u100 100),Z1222,Z1222⟩,⟨(R Z2077 u100 100),Z6752,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7547,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),Z4527,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5402,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2244,Z6869,Z2244,Z2244⟩,⟨Z3517,Z7707,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z4999 u100 100),Z864,Z864⟩,⟨Z1734,(R Z5602 u114 114),Z1734,Z1734⟩,⟨(R Z2584 u58 58),Z7073,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u20 20),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5129 u20 20) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u118 Z1956 118),Z5757,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2888,Z7366,Z2888,Z2888⟩⟩,⟨⟨(R Z462 u12 12),Z4360,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1244 57),Z5309,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6780,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3321,Z7600,Z3321,Z3321⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4578,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1560,(R Z5437 u114 114),Z1560,Z1560⟩,⟨(R u109 Z2334 109),Z6889,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3563,Z7779,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z916 u114 114),(R Z5036 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5640 u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u51 Z2672 51),Z7199,(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨(R u71 Z325 71),Z4199,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5159 u20 20) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5801,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7437,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4430,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5345,Z1322,Z1322⟩,⟨Z2194,Z6813,Z2194,Z2194⟩,⟨Z3388,Z7617,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1586,(R Z5467 u114 114),Z1586,Z1586⟩,⟨Z2420,Z6923,Z2420,Z2420⟩,⟨Z3606,Z7810,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z5077 u20 20),Z1003,Z1003⟩,⟨Z1832,(R Z5673 u100 100),Z1832,Z1832⟩,⟨Z2764,Z7244,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R Z4265 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨Z2041,Z6714,Z2041,Z2041⟩,⟨(R u57 (R u51 Z3033 51) 57),Z7484,(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4474 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,Z5370,Z1385,Z1385⟩,⟨Z2224,Z6851,Z2224,Z2224⟩,⟨Z3469,Z7658,Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R Z4920 u20 20),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1606,(R Z5509 u100 100),Z1606,Z1606⟩,⟨Z2444,Z6969,Z2444,Z2444⟩,⟨Z3658,Z7830,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4965,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5569,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),Z7020,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4096,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R Z5108 u20 20),Z1067,Z1067⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨Z2859,Z7285,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z405 1),Z4326,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1226,Z5270,Z1226,Z1226⟩,⟨(R Z2081 u100 100),Z6757,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3254,Z7557,Z3254,Z3254⟩⟩,⟨⟨Z646,Z4539,Z646,Z646⟩,⟨Z1484,Z5412,Z1484,Z1484⟩,⟨(R (R Z2267 u12 12) u60 60),Z6876,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3525,Z7715,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z5005,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5611 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u51 Z2620 51),Z7113,(R u51 Z2620 51),(R u51 Z2620 51)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4144 u20 20) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R (R Z5135 u20 20) u100 100),Z1105,Z1105⟩,⟨(R u118 Z1966 118),Z5770,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2903 u64 64),Z7384,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z476,Z4370,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6791,Z2151,Z2151⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),Z4588,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,(R Z5445 u100 100),Z1572,Z1572⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6894,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3570,Z7786,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,(R Z5057 u20 20),Z944,Z944⟩,⟨Z1820,(R Z5653 u100 100),Z1820,Z1820⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z7218,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z329 71),Z4211,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5174 u20 20),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z5813,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7457,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,Z4435,Z519,Z519⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5351,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2202,Z6817,Z2202,Z2202⟩,⟨Z3424,Z7624,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z4726,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z5475 u114 114),Z1591,Z1591⟩,⟨(R Z2427 u45 45),Z6928,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3613,Z7815,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3885,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1012,(R (R Z5082 u20 20) u114 114),Z1012,Z1012⟩,⟨Z1836,(R Z5679 u100 100),Z1836,Z1836⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7260,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4275,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5219,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,Z6723,Z2048,Z2048⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7508,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4480 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1389 u92 92),(R Z5376 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2232,Z6857,Z2232,Z2232⟩,⟨Z3473,Z7663,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z790 76),Z4934,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u28 Z1623 28),(R Z5515 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u46 Z2456 46),Z6978,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3670,Z7843,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4980,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5589 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z7026,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z4111,Z269,Z269⟩,⟨Z1074,(R Z5117 u20 20),Z1074,Z1074⟩,⟨(R u46 Z1929 46),Z5734,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2873 u115 115),Z7289,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1230,Z5276,Z1230,Z1230⟩,⟨(R u57 Z2099 57),Z6762,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7571,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4562,Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z5421,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u124 Z2274 124),Z6880,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,Z5011,Z895,Z895⟩,⟨(R (R Z1764 u100 100) u114 114),Z5618,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u51 Z2632 51),Z7144,(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u20 20),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5142 u20 20) u114 114),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5776 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,Z7409,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z480 76),Z4384,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),Z5324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6799,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3357,Z7609,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z4611,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R Z5453 u100 100),Z1578,Z1578⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6898,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3585,Z7793,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u115 115),(R Z5063 u20 20),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1824,(R Z5659 u100 100),Z1824,Z1824⟩,⟨(R (R Z2740 u54 54) u61 61),Z7223,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4220,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z5182 u20 20) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5842 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7467,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4454,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1347 28),(R (R Z5357 u100 100) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2209,Z6824,Z2209,Z2209⟩,⟨Z3430,Z7629,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R Z4908 u20 20),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1597,(R Z5488 u114 114),Z1597,Z1597⟩,⟨(R u109 Z2431 109),Z6940,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3635,Z7822,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4056,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1020 u92 92),(R Z5089 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1871,(R Z5692 u100 100),Z1871,Z1871⟩,⟨(R u118 (R Z2821 u114 114) 118),Z7264,(R u118 (R Z2821 u114 114) 118),(R u118 (R Z2821 u114 114) 118)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4291 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),(R Z5235 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z6727,Z2054,Z2054⟩,⟨(R u124 Z3105 124),Z7519,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4490 u100 100) u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1395 28),Z5383,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2236,Z6861,Z2236,Z2236⟩,⟨Z3491,Z7678,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z796 76),Z4941,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5532,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2463,Z6987,Z2463,Z2463⟩,⟨Z3691,Z7850,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4991 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5597 u100 100),Z1723,Z1723⟩,⟨(R (R Z2556 u114 114) u115 115),Z7049,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z295,(R Z4127 u20 20),Z295,Z295⟩,⟨Z1079,(R Z5124 u20 20),Z1079,Z1079⟩,⟨(R Z1947 u54 54),(R Z5740 u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2877 u115 115),Z7312,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1234,(R Z5292 u114 114),Z1234,Z1234⟩,⟨(R u121 Z2119 121),Z6767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3263 u125 125),Z7580,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z680,(R Z4568 u114 114),Z680,Z680⟩,⟨Z1553,(R Z5431 u100 100),Z1553,Z1553⟩,⟨(R u76 Z2281 76),Z6885,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3547,Z7774,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z912 u114 114),Z5018,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u51 Z1779 51),(R Z5632 u114 114),(R u51 Z1779 51),(R u51 Z1779 51)⟩,⟨(R u51 Z2637 51),Z7158,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4186 u20 20),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5151 u20 20) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u118 Z2920 118),Z7421,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨Z485,(R Z4422 u100 100),Z485,Z485⟩,⟨(R u28 Z1290 28),Z5333,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6807,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3382,Z7613,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4652 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z5461,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6910,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3591,Z7801,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,(R Z5072 u20 20),Z997,Z997⟩,⟨Z1828,(R (R Z5666 u100 100) u114 114),Z1828,Z1828⟩,⟨(R u118 Z2755 118),Z7229,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4251,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5201,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,(R Z5857 u114 114),Z2024,Z2024⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7473,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4466,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,Z5363,Z1378,Z1378⟩,⟨Z2217,Z6834,Z2217,Z2217⟩,⟨Z3449,Z7636,Z3449,Z3449⟩⟩,⟨⟨(R Z780 u12 12),(R Z4912 u20 20),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1602,(R Z5498 u114 114),Z1602,Z1602⟩,⟨(R u109 Z2439 109),Z6952,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3647,Z7826,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,⟨Z1032,(R Z5093 u20 20),Z1032,Z1032⟩,⟨(R u109 Z1899 109),(R Z5702 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2828,Z7271,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z369 71),Z4303,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1217,(R Z5248 u100 100),Z1217,Z1217⟩,⟨Z2070,Z6741,Z2070,Z2070⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7539,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z602,Z4514,Z602,Z602⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),Z5389,(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60)⟩,⟨Z2240,Z6865,Z2240,Z2240⟩,⟨Z3501,Z7698,Z3501,Z3501⟩⟩,⟨⟨Z800,Z4949,Z800,Z800⟩,⟨Z1659,Z5544,Z1659,Z1659⟩,⟨Z2485,Z7008,Z2485,Z2485⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,Z4959,Z808,Z808⟩,⟨(R u65 Z1689 65),Z5558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u110 110),Z7017,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5102 u20 20),Z1054,Z1054⟩,⟨(R u109 Z1911 109),(R Z5711 u114 114),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u51 Z2843 51),Z7277,(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4321 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z5258,Z1223,Z1223⟩,⟨(R Z2078 u100 100),Z6753,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7548,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z635 109),Z4528,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5404 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2247,Z6872,Z2247,Z2247⟩,⟨Z3519,Z7708,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R Z5001 u100 100),Z873,Z873⟩,⟨Z1743,Z5607,Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),Z7078,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4139 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5131 u20 20) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨Z2897,Z7371,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z469 76),Z4366,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1248 57),Z5314,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6785,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3322,Z7601,Z3322,Z3322⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4579,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1563,Z5440,Z1563,Z1563⟩,⟨(R u109 Z2336 109),Z6890,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3564,Z7780,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5038,Z917,Z917⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5642 u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2678,Z7200,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z326 71),Z4201,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5162 u20 20),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5804 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7440,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4431,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5346 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2196,Z6814,Z2196,Z2196⟩,⟨Z3390,Z7621,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),Z4671,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1588,Z5469,Z1588,Z1588⟩,⟨(R Z2423 u45 45),Z6924,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3609,Z7811,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1006,(R Z5078 u20 20),Z1006,Z1006⟩,⟨Z1833,(R (R Z5674 u100 100) u114 114),Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z7245,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4266 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5212,Z1191,Z1191⟩,⟨Z2042,Z6715,Z2042,Z2042⟩,⟨(R u57 Z3034 57),Z7494,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4475 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,Z5372,Z1386,Z1386⟩,⟨Z2226,Z6852,Z2226,Z2226⟩,⟨Z3470,Z7659,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),Z4926,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u28 Z1611 28),Z5511,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2446,Z6974,Z2446,Z2446⟩,⟨Z3661,Z7831,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4969,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5571,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7021,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z247,(R Z4099 u114 114),Z247,Z247⟩,⟨Z1070,(R Z5114 u20 20),Z1070,Z1070⟩,⟨Z1925,Z5718,Z1925,Z1925⟩,⟨Z2860,Z7286,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z415 65),Z4327,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1227,(R Z5271 u114 114),Z1227,Z1227⟩,⟨(R Z2082 u100 100),Z6759,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3255,Z7558,Z3255,Z3255⟩⟩,⟨⟨Z652,Z4543,Z652,Z652⟩,⟨Z1485,Z5414,Z1485,Z1485⟩,⟨Z2269,Z6877,Z2269,Z2269⟩,⟨Z3527,Z7716,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z5006 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5613,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u51 Z2623 51),Z7124,(R u51 Z2623 51),(R u51 Z2623 51)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4150 u20 20),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u118 Z1106 118),(R (R Z5137 u20 20) u100 100),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u118 Z1969 118),Z5771,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7404,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4375 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2154 46),Z6792,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3352,Z7605,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z4594,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R Z5447 u100 100),Z1574,Z1574⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6895,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3581,Z7787,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,(R Z5058 u20 20),Z945,Z945⟩,⟨Z1821,(R Z5654 u100 100),Z1821,Z1821⟩,⟨Z2719,Z7219,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z4215,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5175 u20 20),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z5815,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7459,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4441,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5353 u100 100),Z1341,Z1341⟩,⟨Z2204,Z6821,Z2204,Z2204⟩,⟨Z3425,Z7625,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4905 u20 20),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1592,Z5477,Z1592,Z1592⟩,⟨(R u109 Z2428 109),Z6931,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3619,Z7817,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3886,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1015,(R Z5085 u20 20),Z1015,Z1015⟩,⟨Z1837,(R (R Z5687 u100 100) u114 114),Z1837,Z1837⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7261,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4278,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1204 u20 20),Z5221,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2050,Z6724,Z2050,Z2050⟩,⟨(R u121 Z3056 121),Z7515,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4485 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1390 u92 92),Z5378,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2233,Z6858,Z2233,Z2233⟩,⟨Z3475,Z7668,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z791 76),Z4936,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5522 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u46 Z2458 46),Z6980,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3671,Z7844,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4981,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5591 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 (R u51 Z2518 51) 57),Z7027,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩⟩,⟨⟨Z288,Z4119,Z288,Z288⟩,⟨Z1075,(R Z5118 u20 20),Z1075,Z1075⟩,⟨Z1931,Z5735,Z1931,Z1931⟩,⟨(R Z2874 u115 115),Z7291,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u65 Z427 65),Z4334,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,Z5278,Z1231,Z1231⟩,⟨(R u121 Z2112 121),Z6763,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7573,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z4564,Z663,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),Z5422,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),Z6881,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3534,Z7770,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨Z901,Z5014,Z901,Z901⟩,⟨Z1765,(R Z5619 u114 114),Z1765,Z1765⟩,⟨(R u51 Z2633 51),Z7145,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4163 u20 20),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u118 Z1121 118),(R Z5144 u20 20),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u7 Z1984 7),(R Z5778 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z7415,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z481 76),Z4387,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),Z5326,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6801,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3359,Z7610,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4618,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5454,Z1579,Z1579⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6899,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3586,Z7796,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u115 115),(R Z5064 u20 20),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1825,(R Z5660 u100 100),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z7224,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4228,Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z5187 u20 20),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z5847,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7469,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4457,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1349 28),(R Z5359 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2210,Z6827,Z2210,Z2210⟩,⟨Z3443,Z7630,Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4909 u20 20) u100 100),Z758,Z758⟩,⟨Z1598,Z5490,Z1598,Z1598⟩,⟨Z2432,Z6941,Z2432,Z2432⟩,⟨Z3639,Z7823,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4059,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1021 u92 92),(R (R Z5090 u20 20) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1893 u45 45),(R (R Z5694 u100 100) u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2825,Z7265,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4298,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1208 u20 20),Z5237,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2055,Z6729,Z2055,Z2055⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7532,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4498 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5384 u114 114),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2237,Z6862,Z2237,Z2237⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z797 76),Z4942,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5533,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u46 Z2469 46),Z6988,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3692,Z7852,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4992 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5598,Z1724,Z1724⟩,⟨Z2576,Z7059,Z2576,Z2576⟩⟩,⟨⟨Z296,(R Z4130 u20 20),Z296,Z296⟩,⟨Z1082,(R Z5126 u20 20),Z1082,Z1082⟩,⟨Z1951,(R Z5742 u114 114),Z1951,Z1951⟩,⟨Z2878,Z7335,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4346 u114 114),Z436,Z436⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6772,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3317,Z7581,Z3317,Z3317⟩⟩,⟨⟨Z683,Z4574,Z683,Z683⟩,⟨Z1554,Z5433,Z1554,Z1554⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6886,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3548,Z7775,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u114 114),Z5020,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1787,Z5634,Z1787,Z1787⟩,⟨Z2666,Z7181,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R Z4187 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5153 u20 20),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5796 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2923,Z7422,Z2923,Z2923⟩⟩,⟨⟨Z486,(R Z4423 u100 100),Z486,Z486⟩,⟨(R u28 Z1291 28),(R Z5340 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨Z3384,Z7614,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4658,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1583,Z5463,Z1583,Z1583⟩,⟨Z2401,Z6915,Z2401,Z2401⟩,⟨Z3593,Z7802,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z5073 u20 20),Z999,Z999⟩,⟨Z1829,(R Z5668 u100 100),Z1829,Z1829⟩,⟨Z2757,Z7233,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),Z4252,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5202 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z5859 u114 114),Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z7479,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4467,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,Z5366,Z1379,Z1379⟩,⟨Z2220,Z6835,Z2220,Z2220⟩,⟨Z3451,Z7639,Z3451,Z3451⟩⟩,⟨⟨(R Z781 u12 12),(R Z4914 u20 20),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1603,Z5503,Z1603,Z1603⟩,⟨(R u109 Z2440 109),Z6955,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3649,Z7827,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5095 u20 20),Z1044,Z1044⟩,⟨(R u109 Z1902 109),(R Z5704 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u51 Z2830 51),Z7273,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z370 71),Z4310,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1219,(R Z5249 u100 100),Z1219,Z1219⟩,⟨Z2071,Z6748,Z2071,Z2071⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨Z605,Z4515,Z605,Z605⟩,⟨Z1447,(R Z5397 u114 114),Z1447,Z1447⟩,⟨Z2241,Z6866,Z2241,Z2241⟩,⟨Z3503,Z7701,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z801 76),Z4951,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1663 1),(R Z5545 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z7011,Z2487,Z2487⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4960 u114 114),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5566 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7018,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R (R Z5103 u20 20) u100 100),Z1058,Z1058⟩,⟨(R u109 Z1914 109),Z5713,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2849,Z7279,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5261,Z1224,Z1224⟩,⟨(R Z2079 u100 100),Z6755,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7549,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4530 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5405 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2253,Z6874,Z2253,Z2253⟩,⟨Z3521,Z7713,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5002,Z882,Z882⟩,⟨Z1756,Z5608,Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),Z7080,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4141 u20 20) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5132 u20 20) u100 100) u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u118 Z1960 118),Z5760,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7378,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4367,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1265 121),(R Z5315 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6786,Z2136,Z2136⟩,⟨Z3326,Z7602,Z3326,Z3326⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4586,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1566,Z5442,Z1566,Z1566⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6892,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3566,Z7781,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u51 Z935 51),Z5039,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨(R Z1817 u115 115),Z5649,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2692 u20 20) u60 60),Z7208,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨(R u71 Z327 71),Z4202,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5164 u20 20),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z5806 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7441,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4433,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5348,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2198,Z6815,Z2198,Z2198⟩,⟨Z3413,Z7622,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R Z4682 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1589,Z5470,Z1589,Z1589⟩,⟨(R Z2425 u45 45),Z6925,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3610,Z7813,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1008,(R Z5079 u20 20),Z1008,Z1008⟩,⟨Z1834,(R Z5676 u100 100),Z1834,Z1834⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7257,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4267 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5213,Z1197,Z1197⟩,⟨Z2044,Z6718,Z2044,Z2044⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7496,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4476 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1387,Z5373,Z1387,Z1387⟩,⟨Z2228,Z6855,Z2228,Z2228⟩,⟨Z3471,Z7660,Z3471,Z3471⟩⟩,⟨⟨Z787,Z4927,Z787,Z787⟩,⟨(R u28 Z1612 28),Z5512,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2452,Z6975,Z2452,Z2452⟩,⟨Z3663,Z7832,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4972,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5576 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z7023,Z2507,Z2507⟩⟩,⟨⟨Z267,Z4107,Z267,Z267⟩,⟨Z1072,(R (R Z5115 u20 20) u100 100),Z1072,Z1072⟩,⟨(R u46 Z1926 46),Z5724,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2865,Z7287,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,Z5273,Z1228,Z1228⟩,⟨Z2083,Z6760,Z2083,Z2083⟩,⟨Z3256,Z7559,Z3256,Z3256⟩⟩,⟨⟨Z653,Z4554,Z653,Z653⟩,⟨Z1487,Z5416,Z1487,Z1487⟩,⟨(R u124 Z2271 124),Z6878,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3528,Z7723,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z891,Z5008,Z891,Z891⟩,⟨(R (R Z1762 u100 100) u114 114),Z5614,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u51 Z2626 51),Z7137,(R u51 Z2626 51),(R u51 Z2626 51)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u20 20),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u118 Z1109 118),(R Z5138 u20 20),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R Z1972 u110 110),Z5773,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u118 Z2905 118),Z7406,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨(R u76 Z478 76),Z4379,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5321 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),Z6793,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,Z7607,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z4598 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1576,(R (R Z5448 u100 100) u114 114),Z1576,Z1576⟩,⟨(R (R u109 Z2347 109) u125 125),Z6896,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3582,Z7790,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,(R Z5060 u20 20),Z948,Z948⟩,⟨Z1822,(R Z5656 u100 100),Z1822,Z1822⟩,⟨Z2735,Z7220,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5177 u20 20),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5839 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7461,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4443,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1343 28),(R Z5354 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2206,Z6822,Z2206,Z2206⟩,⟨Z3427,Z7626,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R Z4906 u20 20),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1594,Z5478,Z1594,Z1594⟩,⟨(R u109 Z2429 109),Z6937,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3927 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1017 u92 92),(R Z5087 u20 20),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1838,(R Z5689 u100 100),Z1838,Z1838⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7262,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4280,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z5225,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,Z6725,Z2052,Z2052⟩,⟨(R u121 Z3057 121),Z7517,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4486 u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5379,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2234,Z6859,Z2234,Z2234⟩,⟨Z3488,Z7669,Z3488,Z3488⟩⟩,⟨⟨Z794,Z4937,Z794,Z794⟩,⟨Z1640,(R Z5525 u100 100),Z1640,Z1640⟩,⟨Z2459,Z6985,Z2459,Z2459⟩,⟨Z3689,Z7845,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R (R Z5592 u100 100) u114 114),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7029,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z4120,Z291,Z291⟩,⟨Z1076,(R Z5120 u20 20),Z1076,Z1076⟩,⟨(R u46 Z1935 46),Z5737,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2875,Z7298,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z5282,Z1232,Z1232⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6764,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7576,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4566 u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5424,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6883,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3545,Z7771,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,(R Z5015 u114 114),Z904,Z904⟩,⟨(R u51 Z1771 51),Z5622,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 Z2634 51),Z7148,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4166 u20 20) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z5148 u20 20),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z5783,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u118 Z2916 118),Z7416,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨(R u76 Z482 76),Z4396,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),Z5330,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),Z6802,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3373,Z7611,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4619,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z5457,Z1580,Z1580⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6900,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3587,Z7798,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨(R Z968 u115 115),(R Z5066 u20 20),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1826,(R Z5663 u100 100),Z1826,Z1826⟩,⟨(R (R Z2743 u54 54) u61 61),Z7225,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4240,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5191 u20 20),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z5849,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7470,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z535,Z4458,Z535,Z535⟩,⟨(R u28 Z1350 28),(R Z5360 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2212,Z6831,Z2212,Z2212⟩,⟨Z3445,Z7631,Z3445,Z3445⟩⟩,⟨⟨Z774,(R Z4910 u20 20),Z774,Z774⟩,⟨Z1600,Z5491,Z1600,Z1600⟩,⟨Z2433,Z6942,Z2433,Z2433⟩,⟨Z3642,Z7824,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4063,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1022 u92 92),(R Z5091 u20 20),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1894,(R (R Z5695 u100 100) u114 114),Z1894,Z1894⟩,⟨(R u51 Z2826 51),Z7267,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 Z367 71),Z4299,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,Z5240,Z1212,Z1212⟩,⟨Z2058,Z6730,Z2058,Z2058⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7535,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4502 u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),Z5386,(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨Z2238,Z6863,Z2238,Z2238⟩,⟨Z3498,Z7681,Z3498,Z3498⟩⟩,⟨⟨Z798,Z4945,Z798,Z798⟩,⟨(R (R Z1656 u94 94) u128 128),Z5535,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4995 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5599,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z7062,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z297,(R Z4131 u20 20),Z297,Z297⟩,⟨Z1088,(R (R Z5127 u20 20) u100 100),Z1088,Z1088⟩,⟨(R u118 Z1953 118),Z5754,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2884,Z7337,Z2884,Z2884⟩⟩,⟨⟨Z440,Z4358,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5295,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6773,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z7597,Z3318,Z3318⟩⟩,⟨⟨Z689,Z4575,Z689,Z689⟩,⟨Z1556,Z5434,Z1556,Z1556⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6887,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3550,Z7777,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u114 114),Z5022,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u100 100),Z5635,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u51 Z2667 51),Z7191,(R u51 Z2667 51),(R u51 Z2667 51)⟩⟩,⟨⟨(R u71 Z322 71),Z4191,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5154 u20 20),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5798,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2929 u128 128),Z7429,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨(R u28 Z1302 28),Z5342,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2190,Z6810,Z2190,Z2190⟩,⟨Z3385,Z7615,Z3385,Z3385⟩⟩,⟨⟨Z728,Z4662,Z728,Z728⟩,⟨Z1584,Z5464,Z1584,Z1584⟩,⟨Z2407,Z6919,Z2407,Z2407⟩,⟨Z3594,Z7808,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,(R Z5075 u20 20),Z1000,Z1000⟩,⟨Z1830,(R Z5669 u100 100),Z1830,Z1830⟩,⟨Z2758,Z7239,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),Z4255,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5204,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R Z5861 u114 114),Z2035,Z2035⟩,⟨(R u57 Z3031 57),Z7481,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4470 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,(R Z5367 u114 114),Z1381,Z1381⟩,⟨Z2222,Z6848,Z2222,Z2222⟩,⟨Z3455,Z7652,Z3455,Z3455⟩⟩,⟨⟨Z782,(R Z4917 u20 20),Z782,Z782⟩,⟨Z1604,Z5505,Z1604,Z1604⟩,⟨(R u109 Z2441 109),Z6963,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3651,Z7828,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4074 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5096 u20 20) u114 114),Z1046,Z1046⟩,⟨(R u109 Z1905 109),(R Z5706 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u51 Z2832 51),Z7274,(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨Z386,Z4311,Z386,Z386⟩,⟨Z1220,(R Z5251 u100 100),Z1220,Z1220⟩,⟨Z2072,Z6749,Z2072,Z2072⟩,⟨Z3231,Z7542,Z3231,Z3231⟩⟩,⟨⟨(R Z621 u45 45),Z4516,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1458,Z5399,Z1458,Z1458⟩,⟨Z2242,Z6867,Z2242,Z2242⟩,⟨Z3505,Z7704,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z802 76),Z4953,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1666 1),Z5548,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z7012,Z2489,Z2489⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33497 ok33497)
