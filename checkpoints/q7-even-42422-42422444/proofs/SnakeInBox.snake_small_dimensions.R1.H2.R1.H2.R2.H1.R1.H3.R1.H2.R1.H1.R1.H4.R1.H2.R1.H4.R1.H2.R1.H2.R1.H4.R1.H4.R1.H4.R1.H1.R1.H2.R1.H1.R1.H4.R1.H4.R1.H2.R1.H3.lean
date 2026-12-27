import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s33480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981896874993221643) (lf 90117) (lf 90117)) (node (lf 126456052433063) (lf 8043600165833586163756) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724033677) (lf 7010429355525432049672) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 7969885235038023893014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957193) (lf 7822230218754297856024) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 1026919677798449204) (lf 95119165653132) (lf 95119165653132)) (node (lf 118761551593620) (lf 7674755336560062316552) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293455) (lf 7231916398394055458848) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 6715425576528734748700) (lf 1677910025) (lf 1677910025)) (node (lf 100617327796375) (lf 954863184077553718) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054815) (lf 7969732107153134878732) (lf 6376054815) (lf 6376054815)) (node (lf 3162443) (lf 8191246172719034187814) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 8633895973994342301736) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512800755716) (lf 8634058123372137234508) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 8560009907512451268628) (lf 135805189808295) (lf 135805189808295)) (node (lf 3383707) (lf 8191246185913173721150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 1026940568519524363) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 8043699245025388494892) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 6125039683181291503624) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 6493974574551758274586) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 8486322012608304431128) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 8043744285419708792884) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 6124985642184786214924) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522845) (lf 7969876233336327274528) (lf 3522845) (lf 3522845))) (node (node (lf 119307817394327) (lf 1026906483658915868) (lf 119307817394327) (lf 119307817394327)) (node (lf 1405152774043533336) (lf 1026920778115612726) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1585320401457250336) (lf 7305703363693911605260) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408215) (lf 7674701312056231444522) (lf 3408215) (lf 3408215))) (node (node (lf 8191210140627843104918) (lf 7822338313941447966760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023109831) (lf 981901274516242516) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 7969930269934786052116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 981870486713761803) (lf 8781541999571487998020) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 352267) (lf 6346382606463792283672) (lf 352267) (lf 352267)) (node (lf 792726454291169416) (lf 8412697176895033917484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192777) (lf 7231871349203642138632) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 8560054946807259938842) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 954846690329395224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318457409680) (lf 1026919678603984948) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332425) (lf 7231799293808627335180) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309867) (lf 8781650066171335786528) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 6641602578033813061672) (lf 102815008792731) (lf 102815008792731)) (node (lf 516155) (lf 981896874993221704) (lf 516155) (lf 516155)) (node (lf 57731139018789) (lf 7453376395475658784780) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 7674701315354766327856) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 8412679160297501147176) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8486529212276024311894) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139978) (lf 8560009908611962896406) (lf 130857656139978) (lf 130857656139978)) (node (lf 918828887084204043) (lf 8191291226307494019142) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 647185) (lf 8486258962213521129496) (lf 647185) (lf 647185)) (node (lf 128655344107691) (lf 7896026217641687826484) (lf 128655344107691) (lf 128655344107691)) (node (lf 14698586323) (lf 7674701293364533772296) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 8781541976481743814682) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 1053925883205468184) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148162724) (lf 100062001168438) (lf 12148162724) (lf 12148162724)) (node (lf 122610245066907) (lf 7969687071156861091852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 8560262117887677497380) (lf 3522875) (lf 3522875))) (node (node (lf 1279038238836817932) (lf 7896017203845363302440) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926021586976) (lf 119854284357704) (lf 175926021586976) (lf 175926021586976)) (node (lf 61029808365607) (lf 7969669061156398088212) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309935) (lf 8191291214212866113584) (lf 3309935) (lf 3309935))) (node (node (lf 1368103) (lf 1053934679298490408) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 8634112179761805312100) (lf 15772262603) (lf 15772262603)) (node (lf 7584211051) (lf 7231979443291280621590) (lf 7584211051) (lf 7584211051)) (node (lf 1053942375476805643) (lf 8560262142076933308496) (lf 1053942375476805643) (lf 1053942375476805643))))) (node (node (node (node (lf 286731) (lf 1053954470104891403) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 819749697698054188) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 7231799291609604079624) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584161841) (lf 7674755344256643710998) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214731785) (lf 8412526029114077249560) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8043699249423435006004) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 8560226073697495678984) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 8191147090228696973344) (lf 3211543) (lf 3211543))) (node (node (lf 2214797333) (lf 810733701276532764) (lf 2214797333) (lf 2214797333)) (node (lf 855784546461073558) (lf 8486466144289054965814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610177982670) (lf 7453232280287582666764) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178833) (lf 8191327237512327004198) (lf 3178833) (lf 3178833))) (node (node (lf 6375596055) (lf 7896044225443127574568) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 112157703012428) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 6494019607249497178132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506559) (lf 7969930293024530235454) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79790579942186610048679940) (lf 125351037239307) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 8633995055385167888428) (lf 7046766601) (lf 7046766601)) (node (lf 16040730831) (lf 7674566185375712411656) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7453205266386399789082) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252833928) (lf 918817891968155672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 8634040095779488186420) (lf 12819226791) (lf 12819226791)) (node (lf 8191327264458147414166) (lf 7231790286609372577804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173))) (node (node (lf 119307280490633) (lf 954848889352650780) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371814629402) (lf 918836583665827898) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 8191147079233580695564) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 8781505956480817807402) (lf 3359067) (lf 3359067))) (node (node (lf 6509830173) (lf 8412634124301227360296) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 8486529211176512684116) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257893) (lf 8781650059574266019860) (lf 15638257893) (lf 15638257893)) (node (lf 1053928081825431563) (lf 7969930296323065118788) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 80999653353768227677749252) (lf 8412417942723020161048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915941000) (lf 1026915279752134700) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027440332) (lf 8191102041038283653128) (lf 14027440332) (lf 14027440332)) (node (lf 1908953) (lf 7674638252865355120666) (lf 1908953) (lf 1908953))) (node (node (lf 117110136348821) (lf 963853889584152600) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 837769591081353270) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 8191029985643268849676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326257) (lf 8191102056431446442020) (lf 3326257) (lf 3326257))) (node (node (lf 102265185861787) (lf 7822194198753371848744) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911309487) (lf 112157702848584) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474425509) (lf 7969903243938975268876) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457381) (lf 8781505959779352690736) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275619) (lf 981877084186689576) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 1053959968065929302) (lf 57729796874249) (lf 57729796874249)) (node (lf 925803) (lf 7453232285785140805654) (lf 925803) (lf 925803)) (node (lf 1035922479140667403) (lf 8560262136579375169606) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 385055) (lf 6862963498122637312024) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 8486322028001467220020) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 8781505937789120135176) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 8560226083593100328986) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 7527028272577902870556) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 6125039685380314759180) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 7231979452087373643814) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8486313014205142695976) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859781) (lf 1035953265466703944) (lf 1859781) (lf 1859781)) (node (lf 108203214782563847118798918) (lf 7231817312605183361044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506545) (lf 8560262124484747264048) (lf 3506545) (lf 3506545))) (node (node (lf 88859811084653856798556166) (lf 7822230229749414133804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 5460866824533992112136) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 7969849206241004863510) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 981886979388424203) (lf 8781695128555888640080) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 1409359877) (lf 1035944469373550603) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 963864884029227052) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 8191029983444245594120) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 8560226081394077073430) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 6863008534118911098904) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 918833287546896436) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 8781623031379431981064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 7305766425083811184672) (lf 3326231) (lf 3326231))) (node (node (lf 2214797321) (lf 8043600157037493141532) (lf 2214797321) (lf 2214797321)) (node (lf 1107989974220062870) (lf 8412697182392592056374) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609909481630) (lf 7010528436916257636364) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342673) (lf 8781650069469870669862) (lf 3342673) (lf 3342673))) (node (node (lf 12819112095) (lf 918826688061177896) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512367419398) (lf 1053954470507790412) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 62129454243941) (lf 7305703368091958116372) (lf 62129454243941) (lf 62129454243941)) (node (lf 819738698689216523) (lf 8560262132181328658494) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 79791760605869320014209030) (lf 1035953265466703883) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 8412670155297269645356) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 6125057697579801018376) (lf 14966972615) (lf 14966972615)) (node (lf 974935) (lf 7969741122048971030554) (lf 974935) (lf 974935))) (node (node (lf 82814444134824463330082835) (lf 1026904284635660312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703017) (lf 8486484157588052852788) (lf 3288703017) (lf 3288703017)) (node (lf 9076798001593970114710) (lf 7969660049559096819724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 7969930276531855818784) (lf 3227943) (lf 3227943))) (node (node (lf 972861642219094152) (lf 963856088607408156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 8412670162993851039802) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772459235) (lf 7453340366678639755276) (lf 15772459235) (lf 15772459235)) (node (lf 3539291) (lf 7969903260431649685546) (lf 3539291) (lf 3539291))) (node (node (lf 88521223381137) (lf 7896161319033439420456) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535120453641) (lf 1053958868554301524) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542568) (lf 6125039690877872898070) (lf 128108541542568) (lf 128108541542568)) (node (lf 819747494782369803) (lf 8191327254005001420868) (lf 819747494782369803) (lf 819747494782369803)))) (node (node (node (lf 112710479126669) (lf 6715371531134182948888) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 8634103141776224976940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027440272) (lf 7010555456314998652936) (lf 14027440272) (lf 14027440272)) (node (lf 210014640652382) (lf 7674701303260138422298) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 116560313417877) (lf 8412697165899917639704) (lf 116560313417877) (lf 116560313417877)) (node (lf 12550856883) (lf 837769592691966006) (lf 12550856883) (lf 12550856883)) (node (lf 14564368537) (lf 6125012663782550487052) (lf 14564368537) (lf 14564368537)) (node (lf 3522869) (lf 8191210142822503530532) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 8412490009113151242280) (lf 1286173) (lf 1286173)) (node (lf 105015844192414) (lf 1053958868151468104) (lf 105015844192414) (lf 105015844192414)) (node (lf 127558718603428) (lf 8191291194421656813580) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457383) (lf 7453376415266868084784) (lf 3457383) (lf 3457383))) (node (node (lf 99517413531813) (lf 1026913080728879144) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979623499) (lf 1026940569324912730) (lf 58829979623499) (lf 58829979623499)) (node (lf 925797) (lf 6494019608349008805910) (lf 925797) (lf 925797)) (node (lf 981883680853491723) (lf 8781695123058330501190) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 1302673) (lf 8043555118842196099096) (lf 1302673) (lf 1302673)) (node (lf 3288702989) (lf 837768493180338228) (lf 3288702989) (lf 3288702989)) (node (lf 1531272257522516036) (lf 7969876220142187741192) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 6125057710773940551712) (lf 3326217) (lf 3326217))) (node (node (lf 963870386419859607) (lf 756690505747988508) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309015) (lf 8412634131997808754742) (lf 4228309015) (lf 4228309015)) (node (lf 1826911) (lf 7231844329804901122060) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 8191210143922015158310) (lf 3162439) (lf 3162439))) (node (node (lf 87971467575436) (lf 819747495990444072) (lf 87971467575436) (lf 87971467575436)) (node (lf 1728715) (lf 128650377510984) (lf 1728715) (lf 1728715)) (node (lf 131407277777095) (lf 6125039689778361270292) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506547) (lf 7305793463174249873470) (lf 3506547) (lf 3506547))) (node (node (lf 100617059377319) (lf 8412526040109193527340) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 6272523563778688778248) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877742) (lf 7305793441184017317910) (lf 131407344877742) (lf 131407344877742)) (node (lf 102262098051083) (lf 8781695136252470034526) (lf 102262098051083) (lf 102262098051083))))) (node (node (node (node (lf 4630618117) (lf 1026938369496236043) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 1053936877918814252) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 7674539163777948139528) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 8781623039076013375510) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 7896026202248525037592) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8412670159695316156468) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 5534689831825006821388) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375389) (lf 8191210140623480274976) (lf 3375389) (lf 3375389))) (node (node (lf 88520954929301) (lf 837755297430192156) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691323417) (lf 1035927976699232310) (lf 3691323417) (lf 3691323417)) (node (lf 53332689952801) (lf 8191120057635816423436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 7674638261661448142890) (lf 3473749) (lf 3473749))) (node (node (lf 14966579355) (lf 92365419773992) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854511622) (lf 8634040113371674230868) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454227529) (lf 7305793440084505690132) (lf 62129454227529) (lf 62129454227529)) (node (lf 756690501989793803) (lf 7674737355146901635140) (lf 756690501989793803) (lf 756690501989793803)))) (node (node (node (lf 11275468937) (lf 126451354222603) (lf 11275468937) (lf 11275468937)) (node (lf 97318121808009) (lf 8043744281021662281772) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 7969732104954111623176) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 7453250302382673575962) (lf 2023639) (lf 2023639))) (node (node (lf 46731190542357) (lf 8412634115505134338072) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 1053941275965521972) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106603545) (lf 5903633720499123699724) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506473) (lf 8191327234213792120864) (lf 3506473) (lf 3506473))) (node (node (lf 50031738724379) (lf 1026906483659112476) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 8486529196882861523002) (lf 104466155389082) (lf 104466155389082)) (node (lf 1925347) (lf 8781505939988143390732) (lf 1925347) (lf 1925347)) (node (lf 3375457) (lf 8781623050071129653290) (lf 3375457) (lf 3375457))) (node (node (lf 88521290514576) (lf 8634031081983163662376) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852101) (lf 1026938369496318038) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035920280117379083) (lf 8781650085962545086532) (lf 1035920280117379083) (lf 1035920280117379083)))) (node (node (node (lf 112160656195725) (lf 7895963151853741735960) (lf 112160656195725) (lf 112160656195725)) (node (lf 129205167055019) (lf 1053936878321745964) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107603027) (lf 7969786148149640167432) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 8560172040397571784730) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 8486529178191163850776) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 918834384642572342) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 7231817308207136849932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 7969885242734605287460) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 6715425583125804515368) (lf 18143888187405) (lf 18143888187405)) (node (lf 516145) (lf 1026938369496236104) (lf 516145) (lf 516145)) (node (lf 1892455) (lf 8781650055176219508748) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 8560181059691454447664) (lf 3342697) (lf 3342697))) (node (node (lf 98967590600869) (lf 8634103139577201721384) (lf 98967590600869) (lf 98967590600869)) (node (lf 13893214411) (lf 125351842578528) (lf 13893214411) (lf 13893214411)) (node (lf 827437) (lf 7305703369191469744150) (lf 827437) (lf 827437)) (node (lf 963870381587218443) (lf 8191327257303536304202) (lf 963870381587218443) (lf 963870381587218443)))) (node (node (node (lf 1695903) (lf 6715425574329711493144) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 954862082686779444) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 7969885227341442498568) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 6494019613846566944800) (lf 3326221) (lf 3326221))) (node (node (lf 1677910037) (lf 6641602571436743295004) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 954863183003811894) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 7969714092754625363980) (lf 6510338127) (lf 6510338127)) (node (lf 3293511) (lf 7674728331454972461094) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 8043600163634562908200) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 963882476886474828) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567)) (node (lf 3187075) (lf 8781532989073698357310) (lf 3187075) (lf 3187075))) (node (node (lf 100067236446375) (lf 819749695013699628) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535388872717) (lf 8559919828922833928200) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 8191237156723686408214) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 126450682888203))))) (node (node (node (node (node (lf 155653) (lf 112156629106699) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 819749696624312364) (lf 1384489) (lf 1384489)) (node (lf 114362968260804) (lf 7969660047360073564168) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913457) (lf 8191246163922941165590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731789) (lf 7896017195049270280216) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 1053941275965325364) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 8560199052099731406856) (lf 1761367) (lf 1761367)) (node (lf 3522835) (lf 7305703374689027883040) (lf 3522835) (lf 3522835))) (node (node (lf 48929945346057) (lf 7527082315773431414812) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 8043744286519220420662) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 6272640659568023879692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 8560181054193896308774) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 819747498674798632) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 981896876469731404) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266394310) (lf 8781370836397368541204) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408255) (lf 8560181067388035842110) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 1035947767908483083) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 918828888426643500) (lf 3288670217) (lf 3288670217)) (node (lf 14027448523) (lf 7010483398720960593928) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 8633895965198249279512) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 963869282746941492) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 6272559594774731063308) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 8191237162221244547104) (lf 3178785) (lf 3178785))) (node (node (lf 119307280507017) (lf 85769423749148) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 8634112154473037873206) (lf 1531963) (lf 1531963)) (node (lf 12986944728738332016672) (lf 7453277316283856453644) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424599) (lf 7969849217236121141290) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 7896125290236420390952) (lf 1318945) (lf 1318945)) (node (lf 126458200178887) (lf 1026937269984690260) (lf 126458200178887) (lf 126458200178887)) (node (lf 13282128667113555558440) (lf 8191291198819703324692) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 85768349646859) (lf 7674755369545411149892) (lf 85768349646859) (lf 85768349646859)))) (node (node (node (lf 614411) (lf 6641530511643681980440) (lf 614411) (lf 614411)) (node (lf 1044931881915957412) (lf 8486484153190006341676) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553310987325458780586000) (lf 7305658325498614562824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023657) (lf 8781415875692177211418) (lf 2023657) (lf 2023657))) (node (node (lf 99516339658901) (lf 8412670144302153367576) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318457376912) (lf 8634112153373526245428) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332287332377) (lf 7305586270103599759372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 8781695102167609573408) (lf 3178801) (lf 3178801))) (node (node (lf 120407194837147) (lf 6715389554328785485864) (lf 120407194837147) (lf 120407194837147)) (node (lf 516151) (lf 112156629106760) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 7674737324360576057356) (lf 6778560549) (lf 6778560549)) (node (lf 3539297) (lf 7969849220534656024624) (lf 3539297) (lf 3539297))) (node (node (lf 6644080675) (lf 8486466136592473571368) (lf 6644080675) (lf 6644080675)) (node (lf 57729259970569) (lf 8634103164865969160278) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857656139946) (lf 8781370837496880168982) (lf 130857656139946) (lf 130857656139946)) (node (lf 963864884028997643) (lf 8560226107782356140102) (lf 963864884028997643) (lf 963864884028997643)))) (node (node (node (lf 253963) (lf 756688307798474776) (lf 253963) (lf 253963)) (node (lf 128655344124075) (lf 8043600170231632674868) (lf 128655344124075) (lf 128655344124075)) (node (lf 1745107) (lf 7969849198544423469064) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 7674755346455666966554) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 6346436651858344083484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148162708) (lf 1026920777310076982) (lf 12148162708) (lf 12148162708)) (node (lf 122610245001371) (lf 8191048000041778364428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 8781623046772594769956) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 8043591156435308150824) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630405) (lf 125351037239368) (lf 1630405) (lf 1630405)) (node (lf 56631493189671) (lf 6051225691885624573972) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342703) (lf 8560226095687728234544) (lf 3342703) (lf 3342703))) (node (node (lf 56628003282983) (lf 6715425585324827770924) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314784459) (lf 1035953266137808996) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211047) (lf 7305766419586253045782) (lf 7584211047) (lf 7584211047)) (node (lf 100063074762763) (lf 8781623070961850581072) (lf 100063074762763) (lf 100063074762763))))) (node (node (node (node (lf 286739) (lf 112157702848519) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 837764093523214380) (lf 3288670247) (lf 3288670247)) (node (lf 114362968211596) (lf 7305586267904576503816) (lf 114362968211596) (lf 114362968211596)) (node (lf 7583965233) (lf 8781559988681230073878) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 8486313005409049673752) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 8781587002582412951560) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 8560081971703559094304) (lf 3227927) (lf 3227927))) (node (node (lf 1677893641) (lf 8412526031313100505116) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 8634040096878999814198) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1004422578034032798) (lf 8191102043237306908684) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211601) (lf 8560262118987189125158) (lf 3211601) (lf 3211601))) (node (node (lf 6375858207) (lf 837761896110571560) (lf 6375858207) (lf 6375858207)) (node (lf 125358554316997) (lf 8634103159368411021388) (lf 125358554316997) (lf 125358554316997)) (node (lf 9076870068535266164902) (lf 8781415872393642328084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539327) (lf 8191291221909447508030) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760533807327459983364) (lf 126450683084811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347790445215167578120) (lf 918828889500385324) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 13893198023) (lf 7969714090555602108424) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 7674566195271317061658) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 954846689523990552) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 963869283820683316) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 7305577262904345001996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309861) (lf 7969885240535582031904) (lf 3309861) (lf 3309861))) (node (node (lf 119307817394313) (lf 8412670146501176623132) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414164371814563866) (lf 102262098165818) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913024035) (lf 8560081960708442816524) (lf 6913024035) (lf 6913024035)) (node (lf 3391835) (lf 7969876238833885413418) (lf 3391835) (lf 3391835))) (node (node (lf 6509830169) (lf 8486421100596199784488) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 1026937270790029396) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659625) (lf 5903651740395191353366) (lf 128108608659625) (lf 128108608659625)) (node (lf 85769423388683) (lf 8191291225207982391364) (lf 85769423388683) (lf 85769423388683)))) (node (node (node (lf 81000833945388945089052676) (lf 702645112269930520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1053936877919010860) (lf 1400875) (lf 1400875)) (node (lf 114912791199888) (lf 8560036922513145774088) (lf 114912791199888) (lf 114912791199888)) (node (lf 16510681304) (lf 7969786158045244817434) (lf 16510681304) (lf 16510681304))) (node (node (lf 98966516727957) (lf 8412679151501408124952) (lf 98966516727957) (lf 98966516727957)) (node (lf 3959873587) (lf 7822257256844736544822) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 8781325796003048243212) (lf 14564384981) (lf 14564384981)) (node (lf 3375413) (lf 7969759141945038684196) (lf 3375413) (lf 3375413))) (node (node (lf 119857371906203) (lf 7895981175048344272936) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015911309471) (lf 963886874261880904) (lf 105015911309471) (lf 105015911309471)) (node (lf 125909316706469) (lf 8191264172823892541452) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 7305793455477668479024) (lf 3506533) (lf 3506533))) (node (node (lf 55528894275589) (lf 8412697174696010661928) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 1026940568519573594) (lf 57730333745161) (lf 57730333745161)) (node (lf 876645) (lf 7969741119849947774998) (lf 876645) (lf 876645)) (node (lf 94565516541963) (lf 8781623065464292442182) (lf 94565516541963) (lf 94565516541963)))) (node (node (node (lf 647199) (lf 774702703623634968) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8633895980591412068404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 8781587012478017601562) (lf 3227913) (lf 3227913))) (node (node (lf 100066162573463) (lf 7822176177757792567324) (lf 100066162573463) (lf 100066162573463)) (node (lf 3691405351) (lf 7896125297933001785398) (lf 3691405351) (lf 3691405351)) (node (lf 122060489179290) (lf 6272613637970259607564) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178821) (lf 7305766428382346068006) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 8633886966795087544360) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663175) (lf 125351842578504) (lf 1663175) (lf 1663175)) (node (lf 108203214782563847118569510) (lf 7305604288900155785236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359091) (lf 8781623053369664536624) (lf 3359091) (lf 3359091))) (node (node (lf 88859811120682653817520134) (lf 7896017206044386557996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772377291) (lf 5682227753418909384712) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994831) (lf 8191210135125922136086) (lf 131407411994831) (lf 131407411994831)) (node (lf 1026922976333217803) (lf 8560289168072744091736) (lf 1026922976333217803) (lf 1026922976333217803))))) (node (node (node (node (lf 2483101701) (lf 116555749425163) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 94564443029548) (lf 7046766631) (lf 7046766631)) (node (lf 6376005711) (lf 8559964864919107715080) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 8781587010278994346006) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 819738699897421848) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 7896161325630509187124) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 8560289124092278980616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162395) (lf 7453340377673756033056) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 8412535038512355262492) (lf 48930482233353) (lf 48930482233353)) (node (lf 450613) (lf 8634058111277509328950) (lf 450613) (lf 450613)) (node (lf 1004422578034032798) (lf 7305676342096147333132) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375445) (lf 7010555475006696325162) (lf 3375445) (lf 3375445))) (node (node (lf 14966595743) (lf 954855485617012776) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 8043744303011894837332) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273498697) (lf 7674638249566820237332) (lf 57731273498697) (lf 57731273498697)) (node (lf 83569326358539) (lf 8781623061066245931070) (lf 83569326358539) (lf 83569326358539)))) (node (node (node (lf 92919001391241) (lf 1053967664244621323) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 8486457131592242069548) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 6493992579054663139336) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 6494019610548032061466) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 83570400493592) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 8634058110177997701172) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 8191020978444014092300) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 8191291205416773091360) (lf 3260711) (lf 3260711))) (node (node (lf 972865490711134344) (lf 8412679153700431380508) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816351084699) (lf 954865383100809274) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876195) (lf 7674701295563557027852) (lf 1876195) (lf 1876195)) (node (lf 3277151) (lf 7969930282029413957674) (lf 3277151) (lf 3277151))) (node (node (lf 725166411895472272) (lf 954855486422417448) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 57730333745223) (lf 8412697199984778100822) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 6493974572352735019030) (lf 1925227) (lf 1925227)) (node (lf 837761893560287243) (lf 8560262135479863541828) (lf 837761893560287243) (lf 837761893560287243)))) (node (node (node (lf 112711552868493) (lf 756688305114120216) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 1026915280557473836) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027423888) (lf 7231916385199915925512) (lf 14027423888) (lf 14027423888)) (node (lf 210014640652350) (lf 7969849208440028119066) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 954862087519273109) (lf 981868289167409176) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 102266796671155) (lf 8412553067204515938358) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311374647448) (lf 6272586616372495335436) (lf 119311374647448) (lf 119311374647448)) (node (lf 3424567) (lf 8781505953182282924068) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236565) (lf 8486276985408123666472) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 116555749425224) (lf 105015844126878) (lf 105015844126878)) (node (lf 1044961022799544484) (lf 8781587004781436207116) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178857) (lf 7674737344151785357360) (lf 3178857) (lf 3178857))) (node (node (lf 125905692598437) (lf 1035920280117837864) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175256455500821782538) (lf 1053962167089184858) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 925773) (lf 8781415873493153955862) (lf 925773) (lf 925773)) (node (lf 1035926877187244043) (lf 7969930299621600002122) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 1433745) (lf 774702705234247704) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8633913994989921583156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 8191237149027105013768) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 7010510433512864399392) (lf 3178765) (lf 3178765))) (node (node (lf 117659959279767) (lf 8412471988117571960860) (lf 117659959279767) (lf 117659959279767)) (node (lf 3691307031) (lf 918834387058524214) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034775) (lf 7305631306099873546252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 8560145025396877279270) (lf 3211591) (lf 3211591))) (node (node (lf 86321998758028) (lf 7527091329569755938856) (lf 86321998758028) (lf 86321998758028)) (node (lf 1859787) (lf 8634031101774372962380) (lf 1859787) (lf 1859787)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539315) (lf 7674728344649111994430) (lf 3539315) (lf 3539315))) (node (node (lf 127005338443943) (lf 8486313016404165951532) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448843) (lf 6493884492663606050824) (lf 5436448843) (lf 5436448843)) (node (lf 1076488969238724782) (lf 7453367393773962166294) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112155286896651)))) (node (node (node (node (lf 4630683653) (lf 1035945568885194763) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 94565516771372) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 7969687068957837836296) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 6051252716781923729434) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 8043600154838469885976) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8486457135990288580660) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 5682263784414951669772) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391773) (lf 8781505950983259668512) (lf 3391773) (lf 3391773))) (node (node (lf 84122774184073) (lf 918820090991411228) (lf 84122774184073) (lf 84122774184073)) (node (lf 434217) (lf 100063075106870) (lf 434217) (lf 434217)) (node (lf 53332287299617) (lf 8781415867995595816972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 7969786166841337839658) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 1026913080728682536) (lf 12819095703) (lf 12819095703)) (node (lf 14430101703) (lf 963886876006727764) (lf 14430101703) (lf 14430101703)) (node (lf 57731139051561) (lf 7969885233938512265236) (lf 57731139051561) (lf 57731139051561)) (node (lf 810733698323546123) (lf 7969885260326791331908) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11275534473) (lf 128650377510919) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 8412679162496524402732) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750395977) (lf 8191093033839028895752) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 7674611231267590848538) (lf 2023607) (lf 2023607))) (node (node (lf 46732801155093) (lf 918817894384107544) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390276241) (lf 98963563479092) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287348809) (lf 6272568601973985820684) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162411) (lf 8560262115688654241824) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 8486529180390187106332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 1026922977138868282) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 7231979457584931782704) (lf 3408225) (lf 3408225))) (node (node (lf 88521290481808) (lf 954855487496159272) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874309) (lf 1035945568885276758) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962027) (lf 7674566193072293806102) (lf 131407411962027) (lf 131407411962027)) (node (lf 810742494416699403) (lf 7674755370644922777670) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 112161729937549) (lf 8043537104443686584344) (lf 112161729937549) (lf 112161729937549)) (node (lf 102266259734699) (lf 819754093060210740) (lf 102266259734699) (lf 102266259734699)) (node (lf 5704933395) (lf 8560081958509419560968) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 8781532969282489057306) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 8634103130781108699160) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 954863182198407222) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 7305604284502109274124) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 8191246171619522560036) (lf 3391803) (lf 3391803))) (node (node (lf 10477894764999764770828) (lf 810740296735686696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516129) (lf 1053959967663112264) (lf 516129) (lf 516129)) (node (lf 61029942616135) (lf 5903633724897170210836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162479) (lf 8781541988576371720240) (lf 3162479) (lf 3162479))) (node (node (lf 125355869667493) (lf 1026913081534218280) (lf 125355869667493) (lf 125355869667493)) (node (lf 120410416455883) (lf 1053968763756265568) (lf 120410416455883) (lf 120410416455883)) (node (lf 630829) (lf 7674638250666331865110) (lf 630829) (lf 630829)) (node (lf 981884780365135883) (lf 8781623067663315697738) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 1695919) (lf 6862999526919656341528) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 963869282075738164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761551708356) (lf 8191246156226359771144) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162383) (lf 7010528447911373914144) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 774704902646890524) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 8412670160794827784246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338079) (lf 8191075021639542636556) (lf 6510338079) (lf 6510338079)) (node (lf 3342663) (lf 7969876236634862157862) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 819747497601056808) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 8412679180088710447180) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631)) (node (lf 3219847) (lf 7453376422963449479230) (lf 3219847) (lf 3219847))) (node (node (lf 126455515512999) (lf 7527091331768779194412) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912724082885) (lf 5534689829625983565832) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211049) (lf 8781532967083465801750) (lf 7584211049) (lf 7584211049)) (lf 7516782599))))) (node (node (node (node (node (lf 286725) (lf 1026932871938015243) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8486322023603420708908) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 5903633718300100444168) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 8560181045397803286550) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 8043591147639215128600) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 98963563282484) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 7969930263337716285448) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 7674638256163890004000) (lf 3195157) (lf 3195157))) (node (node (lf 5972893719) (lf 7896017197248293535772) (lf 5972893719) (lf 5972893719)) (node (lf 135802505322663) (lf 963870382258569270) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099727) (lf 6494001588452941152268) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244363) (lf 7969930279830390702118) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 837761894499958824) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 1026932871938179148) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 7010510426915794632724) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441023) (lf 8781541996272953114686) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122313) (lf 1053962166686400523) (lf 1122313) (lf 1122313)) (node (lf 7046832169) (lf 8412634126500250615852) (lf 7046832169) (lf 7046832169)) (node (lf 14027448519) (lf 7231844327605877866504) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 819738702581776408) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8412679166894570913844) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 6493920523659648335884) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 8560172043696106668064) (lf 3211553) (lf 3211553))) (node (node (lf 88520954912905) (lf 8633995046589074866204) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 1035927977370370102) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 7674638245168773726220) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490135) (lf 8191210146121038413866) (lf 3490135) (lf 3490135))) (node (node (lf 2214830105) (lf 8043699242826365239336) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453701) (lf 1053958868151566420) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960348811304) (lf 8781587009179482718228) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 1026906483658555403) (lf 7969903274725300846660) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1155085) (lf 6715317487938654404632) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 8634058105779951190060) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 101553901283135817486237712) (lf 7674593206973476683784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023641) (lf 7010555466210603302938) (lf 2023641) (lf 2023641))) (node (node (lf 117108525703317) (lf 954846691403137048) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318323159184) (lf 1035926877858742324) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972287513) (lf 7453160222693544607756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 6494001601647080685604) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 774711499716657192) (lf 120409073885339) (lf 120409073885339)) (node (lf 516127) (lf 1026932871938015304) (lf 516127) (lf 516127)) (node (lf 13134550210374361710628) (lf 8781541968785162420236) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309923) (lf 8191210149419573297200) (lf 3309923) (lf 3309923))) (node (node (lf 2886000675) (lf 8634040089182418419752) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 1026938370301657174) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857655943338) (lf 7010510428015306260502) (lf 130857655943338) (lf 130857655943338)) (node (lf 981879282806915083) (lf 8781587036667273412678) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 385035) (lf 6641602569237720039448) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 819754094670823476) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 8191210127429340741640) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 7969930273233320935450) (lf 3383707) (lf 3383707))) (node (node (lf 100615985504407) (lf 6715371533333206204444) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517749035156) (lf 1035927976699035702) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410684874907) (lf 8781343810401557757964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375425) (lf 7969786164642314584102) (lf 3375425) (lf 3375425))) (node (node (lf 88521223397525) (lf 810740298346299432) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663173) (lf 128649974775880) (lf 1663173) (lf 1663173)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375473) (lf 8781587024572645507120) (lf 3375473) (lf 3375473))) (node (node (lf 56628540203047) (lf 810742495758942252) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 1053967664647323748) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 7453340372176197894166) (lf 7584211023) (lf 7584211023)) (node (lf 918836583665713163) (lf 8560289163674697580624) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 9518673074317735018500) (lf 112157702848523) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 26940786663433) (lf 918828887084433452) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 7674521149379438624776) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 7969930271034297679894) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 8633886957998994522136) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 8191327221019652587528) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 8781442900588476366880) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 810733702350274588) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220161174) (lf 963870383332311094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610177982622) (lf 8560036924712169029644) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244369) (lf 8781623047872106397734) (lf 3244369) (lf 3244369))) (node (node (lf 10805829787) (lf 8412553059507934543912) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 1026932872743518284) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 7010555462912068419604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 756688302966505483) (lf 8560226103384309628990) (lf 756688302966505483) (lf 756688302966505483)))) (node (node (node (lf 79791760605864921497911300) (lf 128649974775819) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 7896161321232462676012) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 8191075019440519381000) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 963853888912949272) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 981883681256456244) (lf 16040583343) (lf 16040583343)) (node (lf 9076770979996205891734) (lf 7453151215494289850380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162407) (lf 8560181050895361425440) (lf 3162407) (lf 3162407))) (node (node (lf 720660063086346376) (lf 954848890426392604) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 918836586081779770) (lf 105015911276715) (lf 105015911276715)) (node (lf 13060772241828668530722) (lf 8781442889593360089100) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 3440987) (lf 7969885246033140170794) (lf 3440987) (lf 3440987))) (node (node (lf 87046200935750735069642768) (lf 8633995053186144632872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852103) (lf 8634112170965712289876) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257833) (lf 7010456384819777716246) (lf 15638257833) (lf 15638257833)) (node (lf 774711497837576203) (lf 8560226106682844512324) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 81000834017446539126980612) (lf 6346436649659320827928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 94565516967980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 8781397851398063046664) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986864191) (lf 8191147086930162090010) (lf 7986864191) (lf 7986864191))) (node (node (lf 116558702772373) (lf 963853890657894424) (lf 116558702772373) (lf 116558702772373)) (node (lf 12282405043) (lf 7896044233139708969014) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764505) (lf 5903651734897633214476) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391797) (lf 7969786163542802956324) (lf 3391797) (lf 3391797))) (node (node (lf 119859250954395) (lf 8043555127638289121320) (lf 119859250954395) (lf 119859250954395)) (node (lf 860289795624386718) (lf 116554675683400) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474179749) (lf 8560199054298754662412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359079) (lf 7674728336952530599984) (lf 3359079) (lf 3359079))) (node (node (lf 88253503491431971867082756) (lf 8634058103580927934504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877828) (lf 1035947767908532314) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876621) (lf 8560036930209727168534) (lf 876621) (lf 876621)) (node (lf 819754091852234763) (lf 8560289158177139441734) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 647215) (lf 7527046284777389129752) (lf 647215) (lf 647215)) (node (lf 3020251149) (lf 819754095744565300) (lf 3020251149) (lf 3020251149)) (node (lf 46734814781461) (lf 7453367386077380771848) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 8781623041275036631066) (lf 3260681) (lf 3260681))) (node (node (lf 117658348617879) (lf 7895963154052764991516) (lf 117658348617879) (lf 117658348617879)) (node (lf 3691405335) (lf 8043699250522946633782) (lf 3691405335) (lf 3691405335)) (node (lf 120410617757850) (lf 6493974566855176880140) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195205) (lf 7453340380972290916390) (lf 3195205) (lf 3195205))) (node (node (lf 720662262378037388) (lf 810740299420041256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728711) (lf 1053968763756265544) (lf 1728711) (lf 1728711)) (node (lf 128108608643271) (lf 7969687075554907602964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391859) (lf 8781650074967428808752) (lf 3391859) (lf 3391859))) (node (node (lf 88859811120685952419553286) (lf 8043591158634331406380) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173398221003) (lf 5903588682303826657288) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411994799) (lf 8560145016600784257046) (lf 131407411994799) (lf 131407411994799)) (node (lf 1035930175722176523) (lf 8781650096957661364312) (lf 1035930175722176523) (lf 1035930175722176523))))) (node (node (node (node (lf 4630585349) (lf 981902372551442443) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 1026915279751938092) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 7527091320773662916632) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8043735278220454035508) (lf 4228243495) (lf 4228243495)) (node (lf 122610110882003) (lf 8781650052977196253192) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244315) (lf 7674701306558673305632) (lf 3244315) (lf 3244315))) (node (node (lf 5972959257) (lf 8486322014807327686684) (lf 5972959257) (lf 5972959257)) (node (lf 450601) (lf 981884781841825846) (lf 450601) (lf 450601)) (node (lf 53332690018385) (lf 7453250294686092181516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 7231916403891613597738) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 963862685005971496) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504451858438) (lf 963886874932985940) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454243913) (lf 8781442893991406600212) (lf 62129454243913) (lf 62129454243913)) (node (lf 1035911484024225803) (lf 8781650082664010203198) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 92369178460297) (lf 125351842578443) (lf 92369178460297) (lf 92369178460297)) (node (lf 128104984289447) (lf 8634031084182186917932) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040845519) (lf 7305649318299359805448) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7010528444612839030810) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122323) (lf 7822338305145354944536) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703081) (lf 981883682330198068) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348821) (lf 8559955859918876213260) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 8560226086891635212320) (lf 3309863) (lf 3309863))) (node (node (lf 972865490711117960) (lf 963856089681149980) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454634) (lf 963872582355566650) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772475619) (lf 7969849200743446724620) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 8560226092389193351210) (lf 3318163) (lf 3318163))) (node (node (lf 725166411895472272) (lf 8412670153098246389800) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 48933166964745) (lf 8486484176279750525014) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181459499) (lf 7010483406417541988374) (lf 7181459499) (lf 7181459499)) (node (lf 981877083783626763) (lf 8781623064364780814404) (lf 981877083783626763) (lf 981877083783626763)))) (node (node (node (lf 112711552966797) (lf 7527028270378879615000) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 8634112148975479734316) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 7305703361494888349704) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 8191210137324945391642) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1237015) (lf 1026904284635856920) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8486340043499488362550) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 6493947545257412608012) (lf 1794139) (lf 1794139)) (node (lf 3178809) (lf 7969876235535350530084) (lf 3178809) (lf 3178809))) (node (node (lf 18143888236557) (lf 8633850937998068514856) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 981902372551442504) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909249589412) (lf 8191327223218675843084) (lf 125909249589412) (lf 125909249589412)) (node (lf 3228009) (lf 7969885249331675054128) (lf 3228009) (lf 3228009))) (node (node (lf 125906229469349) (lf 1053934678895755304) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328513094859710474) (lf 1035953265466703968) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 925741) (lf 7010555464011580047382) (lf 925741) (lf 925741)) (node (lf 98963563118603) (lf 8191291228506517274698) (lf 98963563118603) (lf 98963563118603)))) (node (node (node (lf 1695889) (lf 8412490000317058220056) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 837768494254080052) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 8560172030501967134728) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 7674593220167616217120) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 8633832917002489233436) (lf 1253401) (lf 1253401)) (node (lf 7986405415) (lf 7896161326730020814902) (lf 7986405415) (lf 7986405415)) (node (lf 6510338139) (lf 7453205258689818394636) (lf 6510338139) (lf 6510338139)) (node (lf 3227975) (lf 8781505954281794551846) (lf 3227975) (lf 3227975))) (node (node (lf 87971467526284) (lf 7822239234749645635624) (lf 87971467526284) (lf 87971467526284)) (node (lf 1017928978064261316) (lf 954875278705459276) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 135805324288199) (lf 7010483405318030360596) (lf 135805324288199) (lf 135805324288199)) (node (lf 3252619) (lf 7969876249829001691198) (lf 3252619) (lf 3252619))) (node (node (lf 127005875314855) (lf 8633886968994110799916) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 7453115184498247565320) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344681134) (lf 7674728322658879438870) (lf 131407344681134) (lf 131407344681134)) (lf 125351037042695)))) (node (node (node (node (lf 73735) (lf 117655261069323) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 7822338316140471222316) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 8559982879317617229832) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 6125039693076896153626) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715081) (lf 819738701508034584) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 8634031088580233429044) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 5903624713299868942348) (lf 119311441649815) (lf 119311441649815)) (node (lf 3440925) (lf 7305793446681575456800) (lf 3440925) (lf 3440925))) (node (node (lf 119307280507029) (lf 981870486714122268) (lf 119307280507029) (lf 119307280507029)) (node (lf 434201) (lf 8486529194683838267446) (lf 434201) (lf 434201)) (node (lf 1585320401457315920) (lf 7010555458514021908492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 7305766430581369323562) (lf 3539285) (lf 3539285))) (node (node (lf 14966579351) (lf 1035920280117641256) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 981901273442500692) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 8781541973183208931348) (lf 62129453998121) (lf 62129453998121)) (node (lf 819740897712504843) (lf 8191246189211708604484) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 106507) (lf 128650377510923) (lf 106507) (lf 106507)) (node (lf 128104447385737) (lf 8634040091381441675308) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418185) (lf 6494001586253917896712) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 7969759136447480545306) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 7896161310237346398232) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 8486529193584326639668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348761) (lf 6493929530858903093260) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195179) (lf 8781623044573571514400) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 1026906484464451612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1053944574903140410) (lf 1564735) (lf 1564735)) (node (lf 6778806341) (lf 7453367388276404027404) (lf 6778806341) (lf 6778806341)) (node (lf 3440993) (lf 7305766433879904206896) (lf 3440993) (lf 3440993))) (node (node (lf 88521156264080) (lf 8043744278822639026216) (lf 88521156264080) (lf 88521156264080)) (node (lf 44535120437257) (lf 1053959967663194198) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7969714098252183502870) (lf 131407411765419) (lf 131407411765419)) (node (lf 819749693805658123) (lf 8191264204709729747014) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 139275) (lf 756688306724732952) (lf 139275) (lf 139275)) (node (lf 128654538801323) (lf 7527091336166825705524) (lf 128654538801323) (lf 128654538801323)) (node (lf 6107619411) (lf 7231979435594699227144) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 7453376403172240179226) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 1026904285441196056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 963870381587365942) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 7453178237092054122508) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440955) (lf 7969930278730879074340) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305635348) (lf 7527082322370501181480) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228259873) (lf 117655261069384) (lf 4228259873) (lf 4228259873)) (node (lf 61029942616103) (lf 6493929535256949604372) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244399) (lf 7969903263730184568880) (lf 3244399) (lf 3244399))) (node (node (lf 125356406538405) (lf 8634112146776456478760) (lf 125356406538405) (lf 125356406538405)) (node (lf 129206509478091) (lf 126451354222688) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 7969786155846221561878) (lf 1957999) (lf 1957999)) (node (lf 100062001020939) (lf 8781650089261079969866) (lf 100062001020939) (lf 100062001020939)))) (node (node (node (lf 113261375897744) (lf 810731500642664472) (lf 113261375897744) (lf 113261375897744)) (node (lf 96768634470564) (lf 981883680853655604) (lf 96768634470564) (lf 96768634470564)) (node (lf 118761551708308) (lf 8560181037701221892104) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244303) (lf 8781415878990712094752) (lf 3244303) (lf 3244303))) (node (node (lf 2214797335) (lf 7822194192156302082076) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841255) (lf 8486457137089800208438) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 8781370831999322030092) (lf 6376087639) (lf 6376087639)) (node (lf 3375433) (lf 7674737338654227218470) (lf 3375433) (lf 3375433))) (node (node (lf 4228128799) (lf 8412535045109425029160) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 963882477960216652) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 7969714097152671875092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 7674737351848366751806) (lf 3416479) (lf 3416479))) (node (node (lf 126456052383911) (lf 7822239236948668891180) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912724082829) (lf 5682263782215928414216) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 7453376400973216923670) (lf 7584211025) (lf 7584211025)) (lf 7516782603))))) (node (node (node (node (node (lf 155659) (lf 1035940071326973963) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 8633895976193365557292) (lf 2751782949) (lf 2751782949)) (node (lf 114362968260748) (lf 7010438362724686807048) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584161873) (lf 8781541974282720559126) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 810731502253277208) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 7896125296833490157620) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 8191291192222633558024) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 7969786161343779700768) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 8043591149838238384156) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 8412679167994082541622) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099679) (lf 7010510422517748121612) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342667) (lf 8560226090190170095654) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 7822257249148155150376) (lf 4228112407) (lf 4228112407)) (node (lf 15369674949) (lf 1053954470105055308) (lf 15369674949) (lf 15369674949)) (node (lf 8781695141208057757862) (lf 7969741118750436147220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473791) (lf 8560199081786545356862) (lf 3473791) (lf 3473791)))) (node (node (node (lf 40133852209157) (lf 119854284357643) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128457) (lf 8486421102795223040044) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966989007) (lf 7305631303900850290696) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 837753101091291160) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 8486466143189543338036) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 7010429357724455305228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277089) (lf 8781532972581023940640) (lf 3277089) (lf 3277089))) (node (node (lf 119307817394325) (lf 918820093407363100) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371814629418) (lf 1053942375879884854) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 7969786150348663422988) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 8560145027595900534826) (lf 3277145) (lf 3277145))) (node (node (lf 53328528777241) (lf 918826689403387944) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964805) (lf 116555749523540) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 8191327227616722354196) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 1035913683047514123) (lf 8560199085085080240196) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 42334217805837) (lf 702645109585575960) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915957384) (lf 981879284283686956) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 101553901350691461298454544) (lf 7969741112153366380552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577798361) (lf 7305703371390492999706) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136316053) (lf 8043744270026546003992) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 1053941276368257076) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 7674521151578461880332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 7674593222366639472676) (lf 3309873) (lf 3309873))) (node (node (lf 120409073901723) (lf 7527046293573482151976) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 1053954470104891464) (lf 4228341815) (lf 4228341815)) (node (lf 128108474425541) (lf 7674755338759085572108) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391845) (lf 8560145030894435418160) (lf 3391845) (lf 3391845))) (node (node (lf 1351717) (lf 963862686750916648) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1035945569556414550) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207784521898) (lf 7305658333195195957270) (lf 129207784521898) (lf 129207784521898)) (node (lf 94564442800139) (lf 8191327255104513048646) (lf 94564442800139) (lf 94564442800139)))) (node (node (node (lf 647179) (lf 6715389545532692463640) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761491) (lf 8560145008904202862600) (lf 1761491) (lf 1761491)) (node (lf 3178761) (lf 8191291202118238208026) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 756690504137375772) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148048020) (lf 100063074910262) (lf 12148048020) (lf 12148048020)) (node (lf 122060489244874) (lf 6051252709085342334988) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408193) (lf 8560081975002093977638) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397517) (lf 8412526037910170271784) (lf 88521223397517) (lf 88521223397517)) (node (lf 1728709) (lf 7516979272) (lf 1728709) (lf 1728709)) (node (lf 65427854647335) (lf 7010456383720266088468) (lf 65427854647335) (lf 65427854647335)) (node (lf 3482023) (lf 8191327243009885143088) (lf 3482023) (lf 3482023))) (node (node (lf 88858040197222780681601030) (lf 7527082324569524437036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772278987) (lf 1053968764158951526) (lf 15772278987) (lf 15772278987)) (node (lf 7449960551) (lf 7674701301061115166742) (lf 7449960551) (lf 7449960551)) (node (lf 963872580610506763) (lf 8781650092559614853200) (lf 963872580610506763) (lf 963872580610506763))))) (node (node (node (node (lf 872488965) (lf 1026937269984591883) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 954857684640268332) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 7969669054559328321544) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488242360368) (lf 8191291199919214952470) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288604689) (lf 810731503327019032) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8633995059783214399540) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 8560262102494514708488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 7231979448788838760480) (lf 3293463) (lf 3293463))) (node (node (lf 5972893717) (lf 6863008536317934354460) (lf 5972893717) (lf 5972893717)) (node (lf 1107986125593821334) (lf 981884780768084022) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610177917086) (lf 6494019602851450667020) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260753) (lf 8560289140584953397286) (lf 3260753) (lf 3260753))) (node (node (lf 10805829783) (lf 837761897184313384) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1035940071998275660) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 7231916391796985692180) (lf 1908841) (lf 1908841)) (node (lf 774702701744422923) (lf 8191327250706466537534) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 79791760605869319544422404) (lf 7516979211) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 954857685445673004) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 8560009900915381501960) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 7010510430214329516058) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 83569326751768) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 7674512144379207122956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211559) (lf 8781541979780278698016) (lf 3211559) (lf 3211559))) (node (node (lf 972865490711134356) (lf 8043744272225569259548) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911276699) (lf 954865382027067450) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 7305766414088694906892) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 8781541985277836836906) (lf 3490139) (lf 3490139))) (node (node (lf 88521357631641) (lf 918826690477129768) (lf 88521357631641) (lf 88521357631641)) (node (lf 57729796874311) (lf 1035944470044786772) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 8191048005539336503318) (lf 15638241449) (lf 15638241449)) (node (lf 810740295393411083) (lf 8781587035567761784900) (lf 810740295393411083) (lf 810740295393411083)))) (node (node (node (lf 95118293082253) (lf 6641584554839210524696) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8486529189186280128556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912791199888) (lf 7969759126551875895304) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449862207) (lf 7231979445490303877146) (lf 7449862207) (lf 7449862207))) (node (node (lf 116560313385109) (lf 981868288093667352) (lf 116560313385109) (lf 116560313385109)) (node (lf 12550840499) (lf 8043618185729653817398) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 6051225687487578062860) (lf 14564384921) (lf 14564384921)) (node (lf 3506485) (lf 7969849213937586257956) (lf 3506485) (lf 3506485))) (node (node (lf 119859250970779) (lf 774711501327269928) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015844192430) (lf 1026937269984591944) (lf 105015844192430) (lf 105015844192430)) (node (lf 127558718603460) (lf 8781559983183671934988) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424615) (lf 7969876242132420296752) (lf 3424615) (lf 3424615))) (node (node (lf 88255274378863047984037892) (lf 981877085260431400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 119854284406874) (lf 1663051) (lf 1663051)) (node (lf 876589) (lf 8781397859094644441110) (lf 876589) (lf 876589)) (node (lf 837768490630152203) (lf 8781650087062056714310) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 81605370723245044590002182) (lf 7822194189957278826520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8043618184630142189620) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 7674728314962298044424) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 8781650062872800903194) (lf 3293449) (lf 3293449))) (node (node (lf 117659959230615) (lf 8043537106642709839900) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309031) (lf 918834385984782390) (lf 4228309031) (lf 4228309031)) (node (lf 999919527894007962) (lf 7010483400919983849484) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227973) (lf 7969849215037097885734) (lf 3227973) (lf 3227973))) (node (node (lf 87971467575444) (lf 6863008542915004121128) (lf 87971467575444) (lf 87971467575444)) (node (lf 1859783) (lf 126451354222664) (lf 1859783) (lf 1859783)) (node (lf 128108608643239) (lf 6051252713483388846100) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424627) (lf 8781695110963702595632) (lf 3424627) (lf 3424627))) (node (node (lf 88859811120685952352403462) (lf 810742497369554988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 6124949611188743929864) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 8781505945485701529622) (lf 131407344877774) (lf 131407344877774)) (node (lf 1053944574500093963) (lf 8781695132953935151192) (lf 1053944574500093963) (lf 1053944574500093963))))) (node (node (node (node (lf 1409392645) (lf 117654187327499) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 1035922479140896812) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 7231817306008113594376) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 8560262110191096102934) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 7822239225953552613400) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 954862083492184116) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 8781695088973470040072) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326235) (lf 7969849211738563002400) (lf 3326235) (lf 3326235))) (node (node (lf 5972893705) (lf 819740901605031964) (lf 5972893705) (lf 5972893705)) (node (lf 450585) (lf 1026920777310273590) (lf 450585) (lf 450585)) (node (lf 53332690018337) (lf 7969759128750899150860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 7305703380186586021930) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 981877083783888936) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 8412679184486756958292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 7969849205141493235732) (lf 62129454243881) (lf 62129454243881)) (node (lf 83570400100363) (lf 8781695118660283990078) (lf 83570400100363) (lf 83570400100363)))) (node (node (node (lf 10201727113) (lf 1053968763756265483) (lf 10201727113) (lf 10201727113)) (node (lf 128104447402121) (lf 954857686519414828) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 7674584199774221926408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023655) (lf 7305676349792728727578) (lf 2023655) (lf 2023655))) (node (node (lf 29139004497941) (lf 918817893310365720) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 1026919677798645812) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 8781316788803793485836) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326247) (lf 8781587015776552484896) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 981870487116922908) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 1026922976333529146) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892579) (lf 8191210129628363997196) (lf 1892579) (lf 1892579)) (node (lf 3342687) (lf 8191327239711350259754) (lf 3342687) (lf 3342687))) (node (node (lf 88521290514584) (lf 8486457129393218813992) (lf 88521290514584) (lf 88521290514584)) (node (lf 57729259986953) (lf 981902374027870294) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 7231844335302459260950) (lf 61030076801067) (lf 61030076801067)) (node (lf 92365419511819) (lf 8560289157077627813956) (lf 92365419511819) (lf 92365419511819)))) (node (node (node (lf 94568470151309) (lf 7822176175558769311768) (lf 94568470151309) (lf 94568470151309)) (node (lf 129205167038635) (lf 1035922479812231212) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 7674638242969750470664) (lf 5839167571) (lf 5839167571)) (node (lf 210014103650366) (lf 7674728324857902694426) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 30238650343447) (lf 83570400690200) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187621) (lf 837769593765707830) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 7010456379322219577356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 7674737337554715590692) (lf 3277113) (lf 3277113))) (node (node (lf 15944730714125) (lf 774711502401011752) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 117654187327560) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718357668) (lf 8781623033578455236620) (lf 127558718357668) (lf 127558718357668)) (node (lf 3309929) (lf 8191246178216592326704) (lf 3309929) (lf 3309929))) (node (node (lf 125906229502117) (lf 92366493712424) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328519692063694858) (lf 1053967664244621408) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 827469) (lf 7231916392896497319958) (lf 827469) (lf 827469)) (node (lf 837769590141796363) (lf 8560226109981379395658) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 1433759) (lf 774702706307989528) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 918833285130944564) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 7674737322161552801800) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 7969741125347505913888) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 756690506821730332) (lf 18143619768341) (lf 18143619768341)) (node (lf 7986405399) (lf 8043735279319965663286) (lf 7986405399) (lf 7986405399)) (node (lf 6510338135) (lf 7674566187574735667212) (lf 6510338135) (lf 6510338135)) (node (lf 3260743) (lf 7305793449980110340134) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 7896026211044618059816) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8043744298613848326220) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7231844334202947633172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3449251) (lf 8191237178713918963774) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 810742498443296812) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 7969624018563054534664) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 7969876227838769135638) (lf 131407076245678) (lf 131407076245678)) (lf 125351037042699)))) (node (node (node (node (lf 188423) (lf 119853210615819) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 7896125292435443646508) (lf 7046766629) (lf 7046766629)) (node (lf 7449731143) (lf 6051252706886319079432) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 6272613645666841002010) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 8412535036313332006936) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 954862084565925940) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415255) (lf 6051198665889813790732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490077) (lf 7674728328156437577760) (lf 3490077) (lf 3490077))) (node (node (lf 88520954929289) (lf 85768350007324) (lf 88520954929289) (lf 88520954929289)) (node (lf 335897) (lf 8634103147273783115830) (lf 335897) (lf 335897)) (node (lf 1585320401457315872) (lf 7231916387398939181068) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 7453340383171314171946) (lf 3359063) (lf 3359063))) (node (node (lf 14966841503) (lf 92366493515816) (lf 14966841503) (lf 14966841503)) (node (lf 15503909063) (lf 8412697198885266473044) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 7674755343157132083220) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 918820090991050763) (lf 8560181070686570725444) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 221195) (lf 6198808653873847435288) (lf 221195) (lf 221195)) (node (lf 128104984289417) (lf 963864885774172204) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192781) (lf 7010510420318724866056) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 8191120065332397817882) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 8043735262827291246616) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318457409704) (lf 8634103146174271488052) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106505241) (lf 7010438364923710062604) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244331) (lf 8560289137286418513952) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 1053928082228723740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 954875276826345544) (lf 4228341815) (lf 4228341815)) (node (lf 7047258181) (lf 7969876222341210996748) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 7453340386469849055280) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 963862685677174824) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 117655261151318) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207851638955) (lf 8191075027137100775446) (lf 129207851638955) (lf 129207851638955)) (node (lf 837764092583575563) (lf 7969930297422576746566) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 385041) (lf 8412471985918548705304) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 7822239241346715402292) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14430150867) (lf 7305766411889671651336) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 7674737332057157451802) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546404981246148614) (lf 1035911484695953432) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 981884780365283382) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 7674539165976971395084) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506491) (lf 8191327236412815376420) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305635340) (lf 7822230227550390878248) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 401441) (lf 119853210615880) (lf 401441) (lf 401441)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3285391) (lf 7969930285327948841008) (lf 3285391) (lf 3285391))) (node (node (lf 125356406571173) (lf 1035920280788975656) (lf 125356406571173) (lf 125356406571173)) (node (lf 14698520779) (lf 128650377511008) (lf 14698520779) (lf 14698520779)) (node (lf 62129856929895) (lf 8781442895090918227990) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026920777309929483) (lf 8191327260602071187536) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 1187857) (lf 7527082313574408159256) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 98962489540660) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112082825364) (lf 8781541966586139164680) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260687) (lf 7010555469509138186272) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 774704905331245084) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 8634031089679745056822) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054863) (lf 7453223273088327909388) (lf 6376054863) (lf 6376054863)) (node (lf 3408201) (lf 7969885243834116915238) (lf 3408201) (lf 3408201))) (node (node (lf 6375612447) (lf 8486322021404397453352) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 981896875395989580) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 8191075026037589147668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 7969885257028256448574) (lf 3359103) (lf 3359103))) (node (node (lf 1035927981531660455) (lf 7896026213243641315372) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 112713566560397) (lf 5903624711100845686792) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210993) (lf 7674737329858134196246) (lf 7584210993) (lf 7584210993)) (lf 963882476215304203))))))
set_option maxRecDepth 524288 in
private def p33480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf40254251808209421ebc04307ad1d663bb876e8e9f1ddc3a747238eee1c8a369c7770da51a6e3be869a8eab1dd43aa47418ef243aa32cc7790cb11c063bc875a8dd31de438040b18dd202c2370c6e90dc11b4637486d08d431ba4350473f8e821cfa397c7410e5d1c963a087248e371d0438d469f8e821a7a3a8c7670ea11d263b387488cc31e04330474d8f021d32371c6e30ec51cde37187588e6b1b8c39b47118dc61c42296c7350a591d5e39a87608e8b1cd43ab46ab8e6a1aaa399c75f0e651c9e3af87268daf1d7c36b46a78ebe1a9a32ec77b0cb91bb63bd86ec8d531dec354461d8ee61872341c7710c3919863b5861c8a5b1d1429640b18d0602c2006c6610019197632e800c8cb31964006507d804241f2847c0af003e423a89dc0a1200944e60529016a26f02848065135812a00da899c2ad217d44c60c7811901d51dfe045877ea25f14c42e3512d831e047c075512b823e446a874c20d21d144a62878511224f119427650e9811643a2892c18122470bcc35a4dc985de0bc46e44a3989ee28e2383c6e30e0d1a4e3bc8692a24302ac07b80daa23f063c03e511d8862163288dc09d006d44660539115884a01f2856c0a716ef109c03e490f891a2dda345d0ad009919f61a1890e8cf708fc01c406f803a01bc00e867b0cfa1de43ba86670d1600a488a80daa22f1814222511584060ba40fc51138de2199a848d09100dd41f6147907ca223029c88747038ef61c0a887c29b00f94436108910b803a01bc33d87790cce00b4002907ea12701bc84980dc8deb01bc33e87750dea0e42884c0992209441e4ef85e713c1441614e807ca203060c01f9100a2070be435a5101815e0be485b50ff80ea0b0a877c08b082e43ba87ec40f21f700741d88392a1ef43dc03750f98e12111287bc67d0cd600b287ac01d01f60372879c5b907ad402628c9008a1e319ac38650ef876e43b600e90a8a1d719ec037507fa0fe07a2874c1010d691db63be876d0c3925be1a0896ea1cf007410480130051426e07d8089041a0a2435a508b8a32111a35ac01d21361cd435a81e700160014845509b803a19bc347909aa12342440f650e584ca0af234ad0950d291b0639a86c0a1c701ec22850e1833a437e24d80ec8ddf1dd437746fb8dc61bea856d0ad00dd437613b81d8a01301bc22390090cf51a1634280c0a1b700740408049005643663358676a1af117427984daa1ab065c869c29f06a50936020824ca1a31e0c36dc77d0db5433e04f8038a19b026413c8056a19701c401a50c9853a07e2863c7830e571df439546818d0201ba38ac7250e821e22372c77d0e291b6637286d8a18b18c427b8654a187065c1ab50c185960d1c19446858d0a1dec33450bf885201f285ec4350a1d42ee04a8056a17301c402b46bb8ef21aea358c7750d6119ae3ba866a8eff0084106877ea16f007c037909301c542d63c086d8a16702940dd50b186ca102a857c07906ad1dfe00880288ceb1dec33a46c38d860ada332c6650efe195235ec77b0d79424684886b0a147008485150ad8cf61de433946638d6a198c37c8392a15719f403750a980de0e4c33e90a78eea1bd2852c6b50e6a1be2851c1c503d1428607a8036a13f12341cc509d820241ea32fc0af0cfd196e00f808b04460404037867b0cfa196c32f86670d16426e014800301b54266211807ca12f424c037467f8cfe01ba84ac7750d15424e34590918eea19f233fc67f0aea036a363c6630d8d1a1e3bc8686a10f007c009808901f641ee014806f20f6199a356d0870d59423e0c080daa11b1de435646f18ef21bc2346c68d0ebe1aca845c0db0052422634390878ef2199a842c77b0d09420e08f8036a103198c35a507f8d6a01bc3318680a0fb07140f346c380de1b0c83dc7790cf541e615481f886a30aa40fd434f86a201dc1a75077834e147a83ac0e9061d41ce028840aa0e304e40ae506f836205d2366c77d0d9941b60619068a0d718d41c7848ea0d30b341715067833e0d4c832c07b0a21418e18d89f0a0c3415c28f46e58cca1b9282fc6330ca94176061905b859e0b8a82cc51d20af1c543be873aa0ab117c2669053818a11f2828c2cf018e0b8a3b7c76f0c391c5e3bb8716a09f1cbc3a086dea09b1c4c394c7810e51412e05182bca093123c823c7130e3f1e0438f504584ba0ce2821c2a704b94106152825aa07f0a8c12e503d87c6100a229c77f0f021d92224c44900ea114a81dc4b72073115c2385037866e0cec81ac2a504b940ce04f8239006940c68188c85075e31e2818d02b19120ecc63b502f856e1ab43bc86c2a05b01c403a850ea0570f141d68c7ca05302740928036a04f1bdc2bac75f0d1915b62b685750c55409616782e0a04718e428441bd814a06f2810c43500f9407e31b864aa03b0d9c1b480d105be18aa80dc4f50a4106d604e818f023e06d280cc09d037b04ac01b41b7837a01c40db5017884e114280ac2c3202701dc0dc50118b6218dc315500f813e08e401c500d847a00e2805c0a3058140263bc8708895f0a842fb44a9895e18842545007884e1144038850e8a1b064c0d945098a1a01e42845005884a1142801c0a100714006213850e9fff028401b47478efa1d1a7fec6290c4206540cb830c9ff715fc7f94ff98f021dfa7fbc1d303ae25b27fac2cb067e0c9a7f9c2a30401) (ReplayFast.packedGroup 6 0x1c5c3c585c9218a20dc40d8531080212cc32484cb0a9e20441bb84748f73051441c84df007e010c01e87b923ca3372403c2a506a91f4e230847a8f93149c2e044df907200fc021803d0082175426f87c902e605d40a1814503461fb41a0832b0db61b9c2e48361106e0abc13f825506a60fac69844df8baa1f2402a84de8f7305a43e9803f008601043dc83e309da13ac71c86250b820a9c2abc4350bed137e2e9880688031fe42ab80b3080220ac41c844109be204426091dd23a2208c799873b0dca11cc23a85c908ae0df41bc8837103620c440385310c7215542a783e30c5616bc204912f05be4372799c82b09be20442ab80b30ff213048e88823107211048ee851d09e213dc273881b0c723cc61b584a689bf1fe441588390882100423d846108be137c411881b0e5613d425d91d888031ee42008811071247f44184d5580aa0a0a200c7b90aae02cc3fc882b09824744200882307c61f4e41b85c910711ee640385d31071155e2ab83650aae1fe46aa8811105613040218401100e10ec2248fd28aaf1fe46aa8811105648142608043008248241be83791062201c3e98f31081209dc13a85571eba20e42d782b50f711f4e3fc8d55102220ac26092052412480c1bc8807007a1f4c205842308a202940ba8cf903521e9a3e9c05507fa1e9c0208f331b4209dc05e87d2a4131fe46aa881110561304021803d1f4a34fc41c84411f52481e1fe8448a40b1f242ea88388803010c01e8d4908023f4c901c441107147fe04d805a9fb3189c2aa4d55a3fe208c021803d090211f422f84df10361cac27e873b240620ac284851d1fb2355421d83ff100d480e25d882aa40313d428f51ff88c211f23e9c2e70fa547f62e88838a3f705140b951f98c820c328fbc62506ce153a8fac45f08f947ce0a291f187c613b28f7c64101d20c328f6c257067547962e985c923c947ae38b86dca3d3014c20351e78a6217028f2c80707c620da8f1c341065547861f184e6a3bf0dcc31551dda3a2208c22a846508e6206c8edc6e509ee476639d851ca3af051427451d588c611ea8e9c4f509b9137e01f804308aa118426f8822a3a300fc02191bb239f1164396871708e547361528352a39707448bc51c9817a05828e3d0b50d31471612b85c2a38714c42a851c184ae0cd28dfc257237b0b3c19a4eed81920b9a6f2c03f007a06a40af4dc99bca37241798eeca377116426f50c3854a0cc486151b980421be48539081215600240f451b78086106c3a04e55812e01f26d7cdaf030246da6d7cdaf1b5a062472a4daf830e060c0c58daea36f06140c18deaa36b19d437951b3876e46c61c991afa22600b268ec28d05323472270c431031a1284270850aa35b064c0528b76a357007c2468773204e038a8d3c017003e020c8d3876723531a1c33951a782b201228d2c0150116089c1e1802c810b14d42e0404d810a0fdc00c804c8d1702141fb80190d15468e00a83ab07264686889802aa33f467c7aa83c11e95467e1d583b51e9d37966e48de4a33b14148cdc46509cd46660ca8148a32f0bc406d46a580921a940d65195859e052233dc09f0cf5464e0c382f901b5464607580f3093604d28c7c18d02ca05228c6c08700320fe4026518b878a1692192c6670059094614781c5064a0be41285189832206ea8c3c43306e93f5624380e29f7b3ef4209841d1f753ef67ea84111f79461614f82c0a3070dbc1b6862aa3031ab40f4517f842241f28bec4290bed1afe0c8835284a31afc128517b837e439c35681e6a14b42940f55179859a0b828bbc0a7058545d60cd807ca2e719c43888446a2e30674075516f8a62153a8b6c325030604ea8b5c35306aa45a6168833aa043067c81051678bee17d429a85c6a2cb027c01b5133833644ca8b1c1ad00961a9633a86a4a2c310d48a1515f85d207b28aec30705fe18aa8adc2890aba180c2f45021855a4082852d0a5072d456629a8588a1e343c42215157884e14428aac2f3211d454e2a4862aa2a30b24193514f87f2012a8a6c51b035900362ba800ca297109422551498df60e428a3c3c7006140be144855d0c0640bc0f45145891a038a87cc74121f1450e15685f6869b0ba41a650318cd600b235fd0310d7d45060cd80eaa27f0ab489ec43300f944861568352a2030bcc87dd07d0d1a423a87ac7250d0543ce04a8038a1df02bc0bc86770ce6425434980db02760ba4875c3230699436e0858028a13f0ba41aa509b812e06e2848c36906ce18aa845c0292112423a843c2ad06a941fe04e8125006940c6358907c862303ec84743098612188c188502b8cc607b2345c03d0d154056010907e8f030084848477d808643ba331c0230cc51dee0bd90868ef3104c8454777808643ca3bac29522011dce20c909e8ee300f486d476f8b1e40c23b5c0a320291d9e0bd91208ec705ec87a476182f6426a3afc41121f51d6e1e3902a805b00740164029803a00a2017c01d005d00ae00e802a80630074018413b807e04ea0f3c02103cd013601e804c849f0104127413d807e04f209fc03f027d0e5601183948727008c1c94049807a01221eac04307a90e4601183908733008c1cc439780460e5a0f5c02103d507be01081ee83d300840f441ed804207b2071c01f01c5037600f80dc81bf007c06f40e1803e038206dc01f01b50f4e02183d28097)) (q (ReplayFast.packedGroup 6 0x4c260df820703cd4c1e21a819f0a1d491e37284729717491c98385d30ba22e2a983d24717ca175c5c852478b9217342e58b8ca47f28d42ea8bb09c5b491c7294ce199c248fc7164d5b9ab6303c07c8c0297f7356c082810f821e2fea982d1830c8218fc41c5303813209e4160530187624b625b6c5e30bc22db295ec5330c551dbe95e876ea5ff027c16152fd867609cc81b475ba57a32243ad8c8ea58b2a045a780bd12414af696292bca5f70dfc1be89908093003c02452f98766157c0f586b30d6e15d437d80e100d60e5a97bc1bf052a079a97ac09500b14bce11d82730a9a076a978c46109d14bbe0cc8148a5db0fc41e940498102012401444e589ca053a975c111011200a2974c42d09c6143a973c53907c21702943c36524ea0b3494345f183360d522f7c5ef00f617c2972c25704f94b8e11a829d03f504fe34a813e9ac3300c0808d60a513159494452e188b211c296fc6e50e7614928b1c01722c54b7617490c299c305640a98ce0a5b7062406ec48d01b94b6696c83bd07863f0a96ccf9907923e7a96bc1870b154b560ac92d48cbb01040e2865ca5ab020c025516382b2458a969cc2518520e9461352d1874a303295cc3af25714b3e17c8760a59b14bc2a752cb8bc615a2964c5e306864862963c6290c4612c2849c08b041a0a243a090930cce000c01452c5876a0ec41db8fe0a587071480a50a3851e428a8bdc20922f54b063209230a46b48d42b452bf9d3a0ec474f52bda57a0f1c1e48fc8a57b3efc1e58fc2a5771bdc85385752156001c06e52b9875231ba95bc52f0aa14ad6312861f0959162e14a91028b0f162c30f8586a56705ec64c52b1801e41ea957c4e70295336e66d8e2702ae33ca66dc15902a6336a912c68701b530561f185c097ff0be414a883697fb01542054bed830248925f5cbeb17fe2fa40aa8bfc97d72fac5f6815718292fae0ac815317d54ab616d8544a557415c23a51b1800a46c2954c01500560e043768668a54f115c83552a587620ebc64952a3820a30126adc111021604046ad4f0f83de1a340714f01a5463c3c780855b1e214a8e9518fcd0aba3f3a951c55f0aca3fc2415c82b0e714a861a18d0aa53f1e2439f851ca53b09cc15e50478922411c2384fd983ae3f64170529b8a5e162287ac63521ea41aa94cc71f0e714a5e1198034a52b1bdc1d88390a52716f42df8582a5230a2480a51238202448a947c66303d14a361688336a51706fc944c29703d14a1e23d80cea06340c438646ef8dde1c12942c577245d4a0e2f585350b054a0603a80730bf149fe26b813ea4fb060405780e2a4f7007c0c48680a4f3025c0b38056a4ef061c05580f9232d49d623391dea4e7046407643db87b64672938c14f02e149be09b8328a4db49b49378849017624aa937c0b7017a230a936c889121602e454c526b8c8218aa934c46509ce0dac258526783224792932c05b02e1498e1f18408a4c30d942a7525f8a6209542e1525d8c82129a92dc3dd080d496627a84d8a4af015413f52558a7616c28c0d1810059373e6f782ef1b9d331e92a8cc707e2330292ac3f507ee37d2685cdeb05e63bc2664ccc905e6342a929c6830e3611c2928c5dd0ca5493e31382e0a49b35bc0aa8c9ea497130c924c45908e51b46368871ca483003c01451b3882e46ca6b3d2411acd491e6cb81571a6949069208d7502ae33ba6b3cd671c451a1604086850051491627a84daa487394c74b81551a691d663ac87849acf359c0ac8cd6a483054c0aa8ca6a47f055c67c523d854607ea91dd08901b548e614e822d03f548de4da89a106f6264a91ac6110c2e123a919c363095948c6074845f095a0d8c23d522f846207ea916c021037e1962915c41b245315941cc52278aca0e5a912c0af2125488e02184190e81488614a818b2155487e10481bf0399487690e85150a363a8a90ecfb10a323a8290dc1970662052290cc62f0ca5485e0519215832201f2909c0a32423064c03e520f88660e8a905c29b04e6096a773d1d108c6033262dd20b18b60844773520d813a00d2905c2250416088c625520987ea0fc465451a1a3420e42081ccb102063262902d0c709b5480e0528097195d47f67028e070aba371a8d7c411076246bc1cb50d98afe080209dc181015e04ea024d0d900914796152807ca3bb02ac0578c9aa127007c84951d18a6e18fc31550dd80ea01cc2fa5097850e0704133824ea0ef107c2ad83929fa701d401c4f33832a03ca71cc499107310c41d1483782f6425c07042c58662410215fc2c500e60afa418c05502e920ae7fc865090470bc46e5481b88ae12d423947a788ae1e9a408c4f70ff343143f6c51f0f731cfc3c447a7896a431423987958e2e1e1234ec34320bd137e06182e28803119427441a78fda2044200882b09be1e9c6f284b309be1e9c34e86a10e2e1c8c3a18823034e1e5426787f9103613dc22b903b0f721472411c6a10e8612cc29292030ff11fb626f87a7007e00f420084b309961344415881b0f2a13dc0d3907702be1b7634d873a89bf100426f86dd10451ee62598631091e0e943fc46dd905612cc01f804309ea474c396872b0e2e1c8c39d851f0a3a06ac3ca84d1099e20443fc881b08b240ec31883a5091d137e41c84df0ba220c226fc83909be02cc36e87b90fd91b76415803f00820d0419586dd0dc2) (ReplayFast.packedGroup 6 0x4dbe51485af26de0514a2948078676201c19b536fa6de16a4a04943128aa4fae09b93eaa8ab16bca29d3e103b25112a27c19128054fae91f8bd30b92173c92284f514ae1cbc9f553db828a513a9b7c5af26de4f6aa28c69d164e4e44591544f85a240da9b7c5d526dd51269f09448a89b0a6c19a5409a8265022a25c5af0b52192415f85ef1ed5512693091f709d94f4621c84f10a39196632c86eb0701496627a91d924b12dce1dd851c946b2dcc2ed85cd14692dce5b985cf1439279e4f393d0948b05bc0b9809700b5288652285cd0b9e2882922c45924892e1e5c385cd0b9e288a5c3cb870bb6292aa23d3e127e151161c28554a47f48fc2e485cf146d510e2168510a8833f8475d85191fd550fe0529072a87b1144201543b887e110453b5431870e50c286bd0d709e6476226ec51d26e61372a1cc5890b0607cc2fa5437859e03241715435a86a21f425e8a7aa86b131c25d8882a86713dc27a8aa0a863118c23d942f8c9250b6299854ea857118c23f5429a8523e2c28d8e98a853145c28a8e94a84f14647af54259d2e3e2428c8f8ea8470a548bd542182de05cc04b81baa83f1024a0ec09b08a128a651485cd0b9e1724515465f803e197aa05c43f08762d825e9d40b17a6173c523540b8b92502aa0dc5550b5e07625c0c5a90c95291652285db1701506631d84d10c95505e2148450a82b117c265847aa08b01dc0cf9044a827173c2e48a4ca8230c4c58d540f86260c7444e540789a2501aa06c4cf20c316b480f504d8b5e192a5c8c4592099296625a9060945329642e985d5145129665c885db14b1502e2ea8a44a8132f7c2ea8a4a94a350242ea85d114a150265f285d914b1501e0628480a77313d49dc540586864312a01c0390265500604c8056a7ff0f141df83b31f314ff627e8bb8a7f7189c19a53f988c24ef29fbc63d0c554fd6168834906694fce168863b0c554fc61c2854ea6ff0dc49bf84cf094d4fbe260837d08e14fae3c493eaa7db0d6c28f53eb8bce18bc32853d383ea4f4a9f4c09700ad4f2e168833b2796052a9f3c6390c55011e0238cc8a7cb1d1437c53e389ee1942461c31d11854dee39f87250e3618c422b84f726f540d60a2932709d218a481a8336a7c3189c81b53df85a24f7631f830ea7b70c6c4aa5399a7320b729ecc64101d212aa9ebc33d06694f560d481a5110d477e1b891de93cf173c2e689e6a7a718fc98e53d193ea176c54753cf855e0d82830c4f720c2206a9e6c2d123a12bde1a18af69767116422b8bb2a7970b441a58334a7930cec19a819702954f1e66b8ce50c9e338a9e2c42308a14f0e31b858ca78306a40d288d4a77f01e41aa53bd86ca11ea9ddc18d02954ee627b8bb2a76f00dc12353b58536098a9d9c07704c54ec615293af832e0d4a8ecc72b23b14eb603c814ea7570d945fe53a988722ff29d3c6330686194a9d2c1af00f94e8e82791baa7430a9c131539f8c4a187c253539d832a052a9cdc34314d54e6630d8472a72f02942285395885e17d29c9c5a90a5e4e2a966c5a925993f3e27e8fcea72318bc2f18650975b2eb45d8538f86960c329c6c24704e609129c5c6370b053f3e1c78fce975b178c5d6538986360c4c4c153878bc2179c5b75385852a448a9c1c5e10bce2f729c0c5e10bce2eba5c9c4f509ee2e4a9a1c4c326854dfe1b88639096249d416880eaa677178499d537d88b249629bdc471091e0e9428e476fa69612dc551475b8ede1d6a826d259209a11c25ddc4fd17754de61898b16a6ef0df47d85375812643e29b9c7290e714dc618d89daa6df0c6c4f0536d81e604ca9b5c07703754da61a08b348ff306a43fc536786fa40ea5b6cb6d16e14b7e25a80bd03524b7c40d536581aa12429b1c4c1096a2d6a9b0c5ab05854d7e1898b24a6bb0c4c590535b8bc648629acc18d00f920de00f8836a6af12cc3255355953e172454e5353863626d29a8c5d1176105760d4815ca69f2e5c25d8b4ea69b12ec5cc534b898212d453d53498356210a36ec1a90a4a1b740ae53478546098a9a2cd7306b235d29a1c4c1096a22b29a0c5c90b9624f299fc31316014cf61a390c121a2194a6d0cd7d1b4214646d3533b8bce2b126d1c2a70be935fe2598da30a2a146c90e846f1afd368e6d18fab0a2e3a7a6d1c46f1b46145c6bd5339a6722afc2e48ac0a67317442e58ac6a66f06340dc46a581061a928c8c19d232144961089124a2c7020c8b152cb8c5e4b2a891c211224548860109220a35f02348d752c1899a4b028d5c189235540be107902ea1d30a24874530188724c0286dc01121b51976010865ca5730edc95c527f830a49fa7eac1891fa9487e009921ea44f107c913514f810e453a99ac0a72295485e14f9216a667064c2885197830e465a3bcc0910ef11dde20b87768ee7008c3b94771801e1dc2998c22f03b14bb620792eca41b04ac90652e983324ba296ac01725a949ce0c79272a1b30aac86c532f833e421a3b3c01f0ecd410e2b792e28b7716ec821532d8546096a995c565251d4ca60a284eaa64f0514992c4e90c520cea991c43526430a9c03e531f887e147298ec2d1061507fe14e81fea6371bd400091a0a36346c40f553198c4e162298bc08b251d4c560f686ad00514c4e844802aa62318a4187530f859e0cda986c22d21914c2e21782a70b7a17ca947d1b1251d))) (q (q (ReplayFast.packedGroup 6 0x52ee1528262849f16e412754b98336119c07954b7819211fca5ac62905c552ce187830b033603b23b7c5310edd49ae233926aa96314cc2aa54af8c52189c1ba546d80e251b2a56c0e920ea0d448fc5443a88613b2a55c48d17d952a61ef8402a4d70b34935512582024492a53cc571e9a0eac7a94ac986822b224b7c34312dd52968c8812ca9473d0c76782671e455286039807106a5527e7e692a51fc9493e9278550a93b14cc2a8449f893e125c315476f8ede170aa4dc4270895526615581faa92f059c0b48134a12700848495495835643426bfcd7f2841434621d852486570d0432a90d10655524e1b291e6a697050c0d7816e93cf4d2c4f38a92a923117427e906aa91f0e1c2a7548d82ea05cc0d7814ea917119c9ec548988d2139aa43c055080d52160748308a907030c173547d8c520c2a566c34106862b329a1c35906b63a1a467c341064d231e46388cf09fa232238bd3430e2d26f627b84f513793a26744835906be3a62744cf4506b63a22a3dcba7177e12dc5b3531b80464c6aa31c2cd2121514e0a184eca74b0d0419390d10cad316e62d8229044a084c61e5361a57a256418b884ea64b01d403c81baa2d706c49d24d7f832605ba6adc171024e05ca546c193033205c253ec63b0c960c2408e812102dd29de22094568edf14c42e392610a62171c2178d5b0a9a4b3429885c7085e17dc29885c7085e1774039807705420aac15683eb24ae113c2a681d703a614c42e388bd06d6143c1b88d7f06120354324925d08f61dbc53b8a7d0ba60c6c4d289a3134213d422e84b528dd29f69f08a7d063626ba53ec31b139e26eca29899e94ef0c6c4d989c9137e266422c84fd096e51ba3b7ca7d22d61dbc2e9943b286629dc5438a8d071e3f02902c34126b52fee21d8bfa8edf2a5c53f8aa308b21dbc27e946ea2d72aec5428a9f15224f84a294d7f83ae0b4c321862a9ab70a042a8827d009e0a849b084ae917b14c412b85c3117a05149928339055a067c8b54a898882502c5a04a7d955a2a2455a8a7d152a50ec5fdc37909823ea245fc34328c522f629882570b86171c217948106e20d942a7947b0aaa075c0e9836b0bba51f431192cd0c9217dc257914308f61124039807704fe0ce401c850f026e059c0b484a7026a3ccc45f9205117a356c95e8882917b2fec45688c9098222f245fc135117e356c95e8884917f2fec4678d7f117d5206298825728ff0f842e3547d86760cd40a09086a8f7095c16891d122860cd28ebc46923ad3b8e7718a92a8f318f42c2547784ba46f2a3acdf518120ec46f85171895a45c4253547380e601c41aa4bb788b2115c5db5471853e0d5293ac46724ea0dd2a37c6310e2a1942902c63109fa11749028650a8db01d4289546b8686512aa34c38308fd1c5638a849089b7186c26d50758c8241d2a33c46727ef14dc9fb546588ce4742a31c4f5248a431c82f54618126181414686c2a8bf0dfc1be8b48a8bb0c6c4e854598872101aa2ac4cb0c95512e318845d09fa481432a4b7989fa2de2a23c23109a6192aa18cb1b06262aeaa0dc4cb23e91fb63f68654a827133c32543d187a22942461c8c315312346a0988d094a329442e485cf0b96294aa09c31d155d20ae415851ea7c313d427b8bb6947313d451c53db818a4cee268847c918f13d427b88c6a57b0c74189831b10a148fe18e88dca08b0c4c44c503586262bc27d2c8b1063e266a771c31315e934fe25584ad0862143a5e9c3791f523e941fa8d3e96970aac0fc43d187a250c491f49e7897629e238bd461169612f445543d197a60f444f3871689bb13745ab84b9115d0f465e983d113ce27d42ea8ac6944301d428843d187a205145e989e7206a511c2d486490b5e17bc51081d909824ceca258ee3042e173c4a0503593ce0f440a293e1286240d482293db100e18a431184ed085a14441b28a45019e133ca0d864a93cf0f440a289e69733131453f4b87814a06ec5b9c079089d2d1e0ea9024956710b41f64a3588ce18aa506c37708050f461e885a90b5e2f4ca188a0d0c921c5c91f82bf0bde28d453e8ab313da2ad4260933b05663daa51ac2bf0bde13d451a89f515062b1c56184c10566178c7b54a35857e17bc99d8a2109823dac7f690071fc611044fb82b112d928862e789e4941b0f441678a290c860b8417185490a9a40dc0b4862b06e210224f3c2cf206d0f461e8872d870a50b238bd41315710f465c39431146a28845e989e707a250c450682cf20ba4af481b850909a604dc26084f5248a3fac396872b0e2e1cec5b992e0941b28342e78b4687a30f441f78b8689bb12dc26288c887a350c45e99455257a0b3c81b813720ba5164a2e945f0876518426e90d707a22e6295ec2cf25791376a308b9309b9518625d84c71179517e5a885c916a55176a2c945b0b9a176c50c52bd88ce4af2a2dc4f528a551661f78a20a57b18e495e54578982476c81d545587de279a5e9c2d517a5514e1bc843b0982514682c92e0a89313dc9c853f1887e10ec5a9536f856a25325e9d36f17a60514a24535786ee4b825e9d36f26ae2f4a9f5c31316292f4e5148bd326de5024a1893eb288d2f4e9b7940917a64d5e514852f27e12f4e9ab8a292862511c09b923f17a613d492290c728a14d5e1689037026e18eca18923f17a6491439685330e2e153c1bb935725c1) (ReplayFast.packedGroup 6 0x445aaf7ccb52bdb19ecaf5c35f194957a624d9156abcf0d7c64e55e58c9e329aaf1c4a52bc3193c65955df882a0234111860522e600c2aeec04f02e9576eaed8c7107623ea2aedc3a507563212aecc0cd20d1236655e831d11b1261e1a08986abaf0d0459855d586860d045694ad586860d0456a52a3a54630ac0808dbca547045c95148fd81ce04c247cd5d52bae23f405d88f8abaf02dc05c89e8abab21bc42080bd10c9574e2bf920e9b3f04440808db687ef574c6cf83f7195d574e1fc83f1195940c614590f697e702348188bf2aba303ec070554582f612240704d0d8822146c1d684469a0b02ac33f4bf987e22fcc2dc870b0e060f525f9c3f12a892fbe19d8197066920fe41f8bf917e6083c5f74bf9842a089c682483f9a5634345fc41a5834a20faae7c62b065a171aae6c34106862b420d2c1ab034a23c241fc85d035220fa564c34315911e563ca92e0ab970ec41d28c74ab930eec7df55c7899e1422ae2d2610715406e64383b71f8135b63dc901a99c333846b655c38c46189c2c152d983ea091a926c1df048938862c783b725b1386e31d864a9adf33b40ab8e209ac749346b14ce799ce386c0ab8d6e9ad7157c63f4ce982ae33a266dccdb1ad54c663119318ab83327c2a08ca8ab7f05540d655bd83ea1624313830aab770744a4155b98502443c14155b788d24bbaadac0c5106156ce1c183df081156c614095af81320162ad6c1d104f956aeac99024ab5316341b585c0ab4f43cc09655a5885e450aad1caab088229eaad0c1bf041207aaacfc66700515676889802e8dd71bc43754b7b8ba2174c5bd559b8296201aaccc0bd1269565e04c8174ab2b14d42e1559384ae076aac8c2bb0505563e2c6907905fa18aaac6c46125df13b497784e6ab170e348244ed7986e0ed476b558983a61542ac3c3bd1e9d56161c4847aa42710d4909532987c64ca2137c19904dd560e4a482b5146d560604680891d0955fe32080e909591c5631887150ca955f622b8631218a13dc25a87148ddf0f543778380a09340e422b9048aaf703a4098557985de51f2aa0c2a72a0533460ac815319a151f614a81eca6571884a3e51598abe0a548154e41808200fc7204e258c7a55026bec22f060641e26bcc41f265533c621283a299b333640ab815319e1336666c81591c4935ae6b58caa9acb35946504d718bea45642fb4d6d996235b40aa8d7c9ad335a40aa8d769ad735e40aa8d6a9acb35940aa8d709a1b0834686556b802655aaabbc227006155d6009802aaae70ab42fa557181fa044408a8c0eaadf13540a5556d82fa36b2ab5c219005128562ea85d1142955a61c381deaacf010401f8cd2aacb105420f8d4284a3329c64c8c9b19420944651556385a64242a8cc2f32a3155862a781dc923f221c27b8882923b247c27a891ca0030674800514d81224532a12d4292849557e29785a90aa10a8e15181f8aabb432c075555b813e0a741615421a842063c0b75559813a06eaaabc0f12aab01c401b55538aba4a2c35b87370b4155468dc8392a1ff0a8487f84aea087410c91c8554aa9f17542e785e88b5714bc2d5554da26a09022f2c5e509f21942aa5c0e90265552606382e6aa8f13cc28f5545881e1112aa1c6270aa1550629b839f0b1154fe16694acaa7b0324834553b8c4a0dcc27647598eb21952a9cc6290c4612aa3c3c7510f0d16ae2d58550aa6f0fac27355359fe6090a98bc289262d26b62e989acaa6746b421284a684b3096412983d0aa6306340529098aa5f06340a451178126445aa96c169029543de00e90f6aa57076482d9040a2ff0bcc8bf55298142067c5bb52d5882e0e428a2c189228946a696a91a90ecd526e050949aaa4f16f46d155258a62170a37fc6e50dfd548e045802caa4314d48e24663883e06fc331551f85920ca2a8ec5b30be5546e22b848eaa330bc4775522d87563eb2192c013245a0c92a8bc6e5207154568e2825727f5544e2bf9498aa2341a40ee50e985e643a27dec4f11f79543e02a8408aa1b16f49d0528786e24a1a97cc48925f12ffe0108bfe8cff007c33f5231899a48c2a85c2a105814aee00f92baaa130bbc97b46638aca198c9445295877a005401551a181f64a541d885750ec6000c8d04bed807e2fb2a83c51d0f721952a82c1d105c1540e05290beaa03074481252138542484aa7fc1a90a3d53f627a905ea9f701dc03c85f4a9f3075492751f981d24f6431491f8a9ef0e242a754f583a65272a79c09500b5523e299948ea6874d0ca78cf4306be3a5aa77c3630a9d49c603881b124e153b62be862a91230d0444854eb833e0d4aa74d32502e9539e27384ed233a066403e54e58c7e1622a71c0a1048d53868e68191032e05c2a6fc1fb061153761c28408a6d701cc9b554db831a053aa6cc2d11469535e2338374a9ab0b4483a4a358c8228d2a69c16529a34c3ca67c191100d533616691d0a98f13c432a506f81923b2e1c3942a8c2b185432a4d17a98e3dd2680c0c320dd09be0cf833684d709bc78d8d2704d63b32137cd0104ce09bc68b4d019a0209a476554cb86820ca2a64d12722ae13aaa63cfb10c9e3ed215ec07b0579531614d82a10b85530e14d825a96e701c45b954c1832a03b2a13d4271d0d0af603a82bca29f00648a74d619ac2042c07c8c0ea97f065407554bd832e053a7dec4191f79)) (q (ReplayFast.packedGroup 6 0x28c64e9649194201040399575195607ec10082030ef60a44653964d85fa0c148c155758146327404f8be901f605ec020801d014e32bc03f83b123421234aba8cb30cce19ac3a096390526329cb25d161196d59260bd828f2245591e07a80fb21d703ac64c424d850e099c875824cac3b120c246961cac8b1bc4343964505d20c0c64c810101c159167fd8ff3195615642b983972c870edc65a5641894a32ca804c413201158fe8918ca0ac7b0ec48d896038ab217da976c09f00f9488e9768cb3244612146588121193a05fc846830705d203d400e807f06b6329c1818ca1042200c433887112c061d0400481e6ac0701fc03a8071222232bc28c87790ba6110a976ccb32446121465881212c79488e6598307003a01fc97683b1195e480c0538c9d2c0632940bf8cad0086488cb1d82892c4e329ab1ecc9d076258fab01d2ed0756580a976c0e9060e1bc49768c9d2c7a58fe65780a72bd558f628c8b56a5db480c09083b1196212141c8450b814e32bc0518c9d00fe01d40388ca924124a541de86670ce21ba438892ed0886135428c850b196558ee0be828b0e814a46652822303460094054813501ea01fc03992eb2ad6001464f95e90a9a4a4465082312a2207e2889c3b704520e4c8898030ac73010414890aa860f58dc1838be900c201b420680e901ca03d498a8cab083a54a62888cb2a62b0ba41b18cf11952156431f9183002a0c04650821126294446144828f194a44446514307823e58c465382ff060e460c655841f2a520ab465b5637995e58d62089633881e1b8ab18c35b1939438609090e0ac5f00a400a9091195158b607a811721c232c294bc3930abe4a5c650562b8256064caac50df82ee05ec64c812321bd58a6658812321c1589e1818ca0ac4b10d42fa562386625282896d611193a0ebcaf74205840a06fc1448093086a10bc6598cad225a579a8a2cc99024632c2896c0430822008cb0891450df2429c84090ab03ce0624174912d193140c6b088023194a024c10c8013005a199c378908d2062328414481bf2c0e079c65b82e9086a10bc6598cad24464b540c48185090632647998c9aa063584465280930432004c016866f0d8e199c378840d0ebe1564b108cb7086a10bc6598cad00864b54241848d090a3264658812101d653041818c9b194e060c8185621994a0864049828d2be2181491e82b704ce328ab0fc013236558760798c98ac3757ac64e5619845e07eaa94c41d2a5232ca90bc4c9195d1c9e393912b193219ec6529217194208dcb0ac09d0071485e146841f2c1a159417981ed0d6e484e37d8398a107420c64c5145a5aa1c9e2418727091249fa2cfc08d0059132693f821fac22132465b875d0ab641dc3008ca50df21d148c582030426087c2cf8ca1193e14ec852d51126191326b08841109920e4424184890e4f32640c7811f01d9132604e961108221bdc37c90a70aea420438684c90e4e3294b0a96168e4f02741509213242e01f488f8cb3194e063464c91dd05e24512264d0a70e1a1be484086f70e4e0274b08841100f610d465984850a2a585c65284c901ea041481980351932327c10182331942157ca8481bf214a329c17485f0ac2f024c3068446ac2b1454659819300fa0a1415382ab194632840e2855f041e07a2b08c3b1075a2fa493fd01919611436114802e82774d1c19183311936477493f908f027632cc07a80fd02a2143464e42bda586328cb088be906be329414f809f2c2a326c01f8781202a0bcc0df8c99193e45d411c82730579585614f92c319460cc49d752c380824b0ab08c02102225844acf8041007e0ba46519613a186326aaf4c17702fe05ec65995e9193158463a090150cce0014975559f83da1e0484680012b3d44deb0682970aca107c2ee81e1071a44dc0508cb50b0e069cb0883b3006e32c480c8123193a3264047817b05e61e02b08d137196a180cb0685652c1f107c2d287530de20e4ab06c20f040a083465a8c9f17d2582489b8caeac17429c1c956098eba32d4b038be9201a0274af3560781260a5c1069605876235e2b01c3651951097e047817f04bd54a62089529195d51861fd8ca88eaf16e4afd46c58c06157410782890042002400281c519460a9412e826304ca0cc415b8c9b0d8a429c3359077005a32ac5f49461196610840c28756a8c30a94218819f2a524794657809d082a51840bc8c9ca2b7456c817c41f08361b8eafd8caa84bf180c2ae820f05121d5c020803f0012328c64d902f03d20cc415282650d6e097c37185b30bd11d5e1448021202a1a0436181c50eae099465185e9058a41042d9832d206d580627d8446abff0dac6555181800200248c055fd8ab2064c218857f0ae2328465a8289041e57cc8d6807d195e02745f483c92bf257ee1b58cacabf3010c207910aabef43a464c55f3855a553e1ac8ca6a207326408191028ebb0894302828d012657cc15b855b082257dc3ae954eabef181414680932be60adc2ad83af0eaa17642d055f5845e076aaf9c3af0d8a429c83b55f1994a0a34302820301260ec4af88cb52be657dc36382b704ca0d641af8ca7193a0644afa55f78df241daafacd7919420aa42ad87450b4214ec1a9905b03bd57ce65295f1004a0922af8c28d0126080c1d88d79194218142088231193e004c016866f0ce21b1c38882b70bb6) (q (ReplayFast.packedGroup 6 0x2240bb807100ee0edc246841d26360a2c1488ca5194608b494e5217994e154c9ba8cab083e485a9bacca70aa6485c97cc41b2bf54a5e653930d24ff0d746525217815e00fc0bb82f10cfd154e03c807100ee163c5f4805f05260a641468ca3194e3294933819b032e067c64e8c991936477465980fb241a327c00982210052422c33382e90d0e080496d8cab025a15ec1b18ca90aa657041e188b0a41b4c341a5920a80df00fc037918b802a49ea8adc297042a10342188425085632cc6578cad07920234b0095f8a2b3156c1db959d072d086e1498cb7050e329410d9574a27f066c0795137a26e329c89f8ca300da017c14280a7220a44642148423195632dc656855b2ab62fa488982a3261a080cb0f8c9ea2270c0c64c8101222544de1458299226d44fe1438293226f329465b80a708524412899c3b7042a157c8d85101993a420e181904b86b6329a7eac21d193d0fce20880130792167c33887110cce1bc404683f3196e18042ad8447235e43f4656842d09ee32ca1f9c41100260f242cf86710e2202342178cad0c0e0fcc22245b3840608dc11a82310ae62fa46528c9f0b6632ac7ea80792062579a7eac2ab0bed17ce18090908b67004c2b9843906c617cc65485b3077a167c33386bb0dd2425c651930b195a0fdc20783d49fa718043028755996a08d465245f3855610cc2f945f98bf21d4e0de95e6857b06f464e82bd0abe57ba15ec1bf037a327404880fd02f607ac359857501c20af41af848d052e32946598cb7013e4082346c2332bd517e6aad8ca48b4f06f4af68c9c8b4b001c06d4251837a58c2112c2f1193106f61098225037a169c65541bd842606f4653809d04a232cc0c98431220a44da128c213037a329c12884c98c9e32da128c2132a26084c112c1bd194e087e1199136842749fc2648213040632841128cb5013a169465483bf043e32bc2148753195609446519267054e329c8d6911f1966326420e82f922b10946264821f195e10a41098203013a094415087551949094665081c5051e092c2149503235a447c128421f8992084c1018ca1044a32d404e821f195610cc7ea8ca3051e07147e9807d223e064c128c191031a32646598ca71936094424382f90d1a16cc2ac85f89fa7132415682a1226e329a3a9c09d0ea6420a3abc2a104851d4e04e8037194213247ea8ca30866084c10180f50eaa329488082a11936063497645a5844a32d42d28caf043e1b122d2c4c9013a505a264c225196a132480c8cb10b4a0ecc36245a5844a32d426490191962446c650811f19320bcc10980f50406169464f81bf25f21b161b18caa8b4b089465a8ca1196e157414b8213040608e465286030b4913261128cb5194232dc2ae82970426080c65484c9203232c41df8757047232942d2c5a50ea64234380957903d244cc65386c50b66456a264cca9044a32d4650855d0426080c04e86010c0632bc6528239193e570494586b70df61cdc2648cb1025658ac659913b084232ac1d4929689930efc2d14213994202742648cb7006a089465a855d052e04ac08f8cb11932084c17981ed0d6e1cdc8019375195d1d5e64f95c12aa513262648ca50b4e32ac2198755813a412c393d5f300f9169e1128cb5241a32c410f9003195d1326150809d058508962d38cab044a13222d3c09d0b4e328411b80388b4f3f4c264cca7227e5852112c727196e06f46509615047a08fc64f8ca50eae10a41028cae837b027401c82a9032202741018233046e329465a822500fa32ac0de8429242d06f665b84c90ab6180c65791ad037a108c6598cb1195a0ecc24292d527ca1692112c09d03220aa403e8425195e10cc65b8601086232cc206955b194a0894049927f078a1454223870d0eaa169c8c585592c325922aadc2332ab53f4e7e98756a6eb18048c55309878649ee1b18ca8a0970644aa74fd58866027493382a7194e01f488f82950326063464c8cb305f247747ea868f21024c2464f9137047209cc8254fd59faa49fa89fc23f226f0d646524757813a06443ab8cab0e4e32dc156807c8eaf02749338ca3201a327cb0a823f194a0a3c0df820303c2064489b81e70d5e1af484b913f0eae32da7e9d27b194208dc7e9527b88561094218840d013a064489f8cb724f619ec652527b852e02748068cad008632cc657820b0126327c0df81e1013a00dc08f91371932079c840927aa4fb157c2ae8cab227e32da89bc09d19420bcc8415133811e32741058093195e017c03f90a303da07a465181bf193e0bbc1798ca71932499c8998425196e44dc65550b786ba3272787c187003e0be478790ab216e1ac400581ee9e1f001c0048f0e8d1b07bc346927c8d9318149ba46c38c7a0e7c256426799320c0c653421b808215fc65580230ae632d403f807500e201ccb278be9014202749768caf193a3294208860d050e099c10d86c3056e05fc3648cb30e22437c6868cb0ac9f07040e3857f195615cc65a855900fe004c1db8221005a46cc3338669195a593c3548ca504ce073c1b295c0ac9f029c65786f10ab2593cb29c75f1955594618180f2ac9f029c65780130aee32d41e4859f0ab2071c333866f211a1d14b1b8ca10afe15dc65b8cb504420f2430085a12c930d8cae0563783820a3c10481e8ac6b029cb1b46ad8d5a00b2abac0a7195e58d403f809f17d2) (ReplayFast.packedGroup 6 0x104c0f18be9037a327406e8115195601bc65080790426065c653829505f209442ac83a306d6120c6568043106d084e0378ca103c62fa41098289194a403c64f81bf19363f5465781bd193a14642098115195605dc03c82f322aa081c347869121021cd40f5855907460dac2418cad09ae140a109cc9b007e47747ea8caf082603740378ca102ee0bcc33f41e383c63f546578115195607961de927a83c73f5465781e3082632cc0cf8ca7032658c20f1cfd5195e03740f181e5193a084c5f48311194e066c64c80fd032e326c0378ca105e64554347835f210232948078c9f037e081c0f5431183ca58c2128c06f19423f5465780dd04a205dc14a82f927ca1e02128c1151956010cafd421383ca32747ea8caf01ba01bc6508213007e00040038c9b032a065c64c8ca701f64c4c8c942139faa32bc06e81e300de32840bb8213196a08548858295194e066c0cb85531932326c01886670d0e4552109c1e5193a3f5465780dd022a32ac0378ca1042632dc2b883631952094414a828f194e328c0cf8553261632cc94a83f70a3243c2128cfd5195e03740f1806f194205dc88642139faa32bc06e8115195601bc650802102ee578414b90ab0cd64a5493d41e59faa32bc06e806f194205dc109818f03222fa464c9385194d0376046809101b9078e2ac81e317d206f464e811519563f54657806f194201e403883a306d60d8c1b68483195a101401b8043241203d40738c9917fe329c0cb819f193613bc65984d71681078e08a8cab00de32840bb81e306d60d8c6568ca90086005410890f683c701bc650829503ca078c65385530d1a0c4208ac06f1942094464c819b194e0a547ea8caf031e3274048811517d20ec42088bed0aca1dd465b4bed84224a3a3bac07900ee580a08ac251193204540919554857b0e941c841159faa32bc1288c99031e32740ce8cb30a3232c408a83ad090a22bc0738b56822b32c41288115193109467ea8caf082201bc65081770eea32740488251091a32cc0cf8199194e326c8ee829505f200fc33f80f501f655545f442519faa32bc3ba8c9d012210441288ca7032e326c15e80fd17d90af60378ca1051232941288ca71faa32bc3ba8c9d082202448d08be900de32848078c9f040e0bcc15e42519faa32bc3ba8c9d082202448d082508eeb3f54657841100de3284109818d032606445f48c9b1966329c046848d0ee909461288be8a1131d4c5f446e3883257ea346d0890061154e0c8819b193a03ec64c42918a6a16f42c242259966107420c86e280df01bc1128c9d037a063cae98be8844b0a442a9811100df1a34343806f194e0894b184fd580f201c42284225831e0894af9408f811e022c06ecc9d037a2fa2037c68d0d0e4a5c148819b01ba3264655806f21b232da264c4c9196503760bb819b032e067c64c91dd01ba32ca346c2910cce3f543468be89fab0a447ea8cb5046a08c46528c9f2bdb022cab54fd585223f54af68ca5045a327c0099648abdb022cb00529785224a5c5f495ef045a08c46528cb5011657b43339601a34a58acabb55eda52e0a44af78be9045a329417495ecabdf4a5c5f4829105d23f5464f80132bde329411a8cb52c92199c34383112c01592601783c32c570edcb0fc6c51951580665382e90d0e58c4af9c18f031a32648478c9aabdf4a5c5f4801305d23f5404580290cce57b6343954f062306440cd8197193a0c4464c55c1837a586aacec3a319554a5e148868d837a1a3464e42918522063c64e92178336412a148d297052148362bb81fa852332645f495e1241a32740c88ca7032632cc7ea8291099148365f48fd501f648341488cb6a41b2fa407d808902ee40bcae0959d0002000c009867f193e0a341499217194a4834651559d81f63f54ae0808902ee5674014800724755676af0801d1faa05dc04495c1211641ec64d8299032e329aa89c6910df60e5a7eac20300e23f5407a80352bc22fa27eac20300e200e47ea53e584064a5e03880389fab01dc5f49513196a4a5c9178fd4a52f544c65a8573196e4a5c64c819b033a4f9294bd513196a15cc65b85771956107cace95ed1966067c0c99297193957b6655848d0ab205dc174921381c2484c348551384522fa2148c07703f615cc65a9513195601c4148803517d20edc42955eba04e0382148ccb500ee07e40728c992bda1234659819f03263274148955b2bd557b603b81f901ca326465a82e903f615640bb80e10d221bec2fc8be9076e0e5208ac18f022a3272af0c111193a063cae9c101193157460888c9c843f12341cb406f843e064464e806f01f6154e3468be8843f329c10f8552a4ff49fc64e47558cce1a1c8cb455397d204046538553193a064caf04553994e0a4465a823524fd01be346819f196610840cb8c9b007e47740bb807717d202242a994ab00de32aa2a9c28d0aa61d52ae0c2e92b3b01dc0fc537585e2329a94bc20317d23f5490bc291196a2fa40448077252e4a149178cab0ab215cc65b841f234632a42a6951085232fa41148ca705e2485c65b8be9011205dc1488c9f0026422c0148c9b0cce06643438cb32ba2120c24695d319550a4690b8cb717d20224653937519560edc14880311966199c0cc868706230c4464d555386ba329a90bcbe90112485c64d819927cb57846535375994e15fc91c927e8523))))) (q (q (q (ReplayFast.packedGroup 6 0x103c84b8203247a52646518cb70c0a2fe284bc363195200541b58cad1c7232c41e3843101ba00b45f98605196e0aac84b50f180de0c448824fd38452087465a8c9f0ae648e2188c0a3193a044491c8c9f0026028c64e80a7195e009403f831103fe3fcc101823521e2328c0148cb5196e55d433883c91fa632643888779222f4644659431180e6445c1888cb4a22f028c64e91172106326288bc07f014e32bc1e49239193e088401886670d0e028c64e82e92aea423c6518c9b06b648f465382bb05891a36009807f0d1a00b464e821901463292081c20d0512023c037866b0d6200c45ff80f50206444e17480eaa21732d42b88cb6a20732a400a83c7041a53b49f250a59932061c88150978ce21c4433386e9081e0d8c904911707aa547465b507786de170239bc3b50782587a393c5310aa90226044872708721cd6901961a8e4f3294214806f0e4d168eafb8be8811301bc1ab40618606579202fc089193a00940478ca501ba32bc030805f00fe01bc2a98735223242b43808cb7195632cc37c855b076e42043a28693045245642d18005002614ec0f48c9f194208b4852469380de120c24280ed024232c2286c08f194a0374657806f004a154c28690ad19651436ae98c99011e329406e8caf00de00942a9911919561c041db86f70df615d433892db000614322a9cbe9011e3294150829d053632dc6508ca30aba085485186b70df61a4c5f4808f194a0a746508215054232dc2ae829b1946428c84686670d6e1cdc35986d7053e329c0448c9d0aa61ddc07a812119620bbc26483cb0642168c01782d50a76072c0ee8c9e8eef01bcaf180ec8aa732640478ca5053a328410a82a1196e157414d8ca32146423433386b30aea0a7c6538101232e000c984802e89932fa40448c9d0b1e13241228ca105de023c65280dd195e01fc101806f0e6a32dc2ae95790d661adc36b86fb0e6e1c0415c85531962045c1e583210b460b5429d81de8e0301bc03f80dd195e023c6528735196e4464349c763195513260478ca501ba32bc03f806f053a1cd485684c88bd30a740fc8303193204042f48cab03f615640378693196e442c8d180dd22ee32ba349c55900de15cc65a869306ae32ba349c0dd0822444a2f4c29d03f20bf40fd863f230504ee35d82a90276328c2dc85e9195615dc9428c9f212e0c44652413b8d261a1c20d85dd079e1ddc6528235054648f41748303010a1c0464c807f02751dde1548043055e023c380922f1fe60c0c8d08c990e82060464d828305891c0615486f1008601bc2ac85771956008c1cc87410726120cb288c990ee605ec6598c9d2c2246b465745e985520cf401186e90de21aec20d80430eee16e42f4808f212e1d0464f922f046241e42ac8303073232640c0944a8bd3106c37485b907aa1c0465290770ab2174c2f45077846a0d423b1c3b720ed0d5e0538734827f01bc09f82a1215904fe64e8ca52aa632745f493071942103409f92e9195a105c655857f228504fe037840d0a22120c96780fb00c2477464d813f06461d8c1ab857505fa0c1433682232c5d589e1b884aca60f0184035806d224504fe035840d0a224c1c24184d5027e1d8a967c2ab055a32849678ca6ac1b04040185601886a4ccaaf9c559073157be2b2960d237346e41cc55e1884a32baaaac2111941548e65391e5194553b6302964aa93700549f2cbf32bf54e161988ca2a6270bcc65052bba57600b25ffc20d17fe4aee00281e6a30308548c08780a52f462c87b528984222fa2107c06f041e085465292ed17d1160690180a72c3515ee2bd85810c55409e1988c9a81c7038c81392d4a25b0ec48968be8a35746ac64c52298af253b290bc297196e01bc2149110a01305fc804515b8aba0a5c10a81e90d6e1c448ad51a1803e0084b138c98a217105420f8caf223232aa878c2ab0026080c06e8235196a0f24885802d0cce1bc487885f6a32732740bd919701b6329c1749472a28b061c335801f01ba58e465186670de201bc0038741052a0a2c6508ca52ab62fa4878923d2472080c11a8c9f196a442c882910d86b6028c64e510b88660fcc65550f18ab215fcb2950e1830e007c06e80010006004c06d8c9f0d22425491c86fb0ab21d7c655857f196e42fe20a829921554286010804101ba0844177907d0d624884b1c8cb302fa061c64e8c9921c258b48a38cb097ff0834a914b4381ba10e465683f7081e110a3bac43300de169615092ec842732840df8cab25121adc37d8775042632cc242848d2289084e6508cab037e4a2435985750d62107c14b80f5004206f464e8213195e03745a08cb10246437c64c90ab05e616925a0c0dd194232ac0df92890d6e1c440de8c9d1a1a18143008ca50cf632d23bac41f24511cd615090be8d1b0224089802a8aa70484859424f8526093a128c55904a24b8c6504311846a07ea128c06f0aca32dc21a82a100f9084e21380a108a1078e95d8390822b04542d38cb4822b0dac6568363195210c40de8c9d00de0454657840507ee037420783bb03c638e486f85590426027c88292ed221e00e465082851946080c9614213995e32943068b4883c732bc1dd81bd193a32c428d8b42822b0d8c1b58409293501be0f18be9037a32740378cb3033e412a037c1e317d201c485081e317d206f464e806f242e3262037cfd5195e) (ReplayFast.packedGroup 6 0xa3c5f6425185364a720e7c02117d20a5c108802117d20374b0241bf80424a2202fccab016200b402f807b0585017e03d8cb500422fa40378203047608d464f8ca10026017c65b928b0d6e423437d866725d632740c28caf215a108c6598cad0ee648ac3498c98830b0ec42cf405f80422fa4009806f011210d46578cb301ba46bc1d8961d05d2017a058c02d196a00845f481851942073c101823b193e004c2868cab0aca159c2b18cb70112542c657826501ba0ec42088251037e167c65986670cd21bc437486a9243e0b5c2d2842f195a010c96a83250916123430e83d7016116962b28cb70542580a286c50d195e4cd42a9c36306d61022286c02117d200b465a81cf0476327c00982030a1a10342158433195a32dc93d83f788720ef41fb8bf30b3e177c33386e907a914360108be9005a32d40e7823b193e004c0c28ca1040601bc1b18ca9077a167c333908d2a12329c14f807c87af172c26b83d6899303d41f9d12d1931073e0c28ca1046632dc2b28cab06d6073c657933506c610220e7c1cf04430a6c161420fac8e3272104c3c70a2a45cc2cf41cf805a32d41198cb7030a32842b28cab0ab20dac656802117d2328c93d85b90872106c00a83bd07ee495437741bf841206fc009859f039e07ae355866e830b156401692e3196900b60108be900de00b42ac8221030a32848789239193e07ac655855b196e0d5c10741eb853a00845f48e392bc10616016806f0aba157c65b8cab054244f202fd5a100261ab2016c02117d208a40f58cb70b1e00845f4806f005a017c6508587052e0614887807d1946154c14f90a3194e423433383f3006203d43bb8c99030e0be4817918087e700849848be880bf00b40f58cb70b1e00845f4806f220a10341ce8cab2b860edc02f8caf0846109c89b8cad19661d8c37d867109924c3464f801307e600bc286850381ea03aa264c02117d2010c1db826721da0184286405f80422fa41db80dd07e6327c986863f212232a481880150df619c42cf402d80422fa4037802d194243c414e9239193e017c1f98cab223238e4657405f80422fa4037850d00be03d40758303194e13240fd43f380422fa400991b3195a108c107c3f3195d00b60f58cb700422fa40378297030a443c03e8ca30aa6428c8468667005a32ac20f825e805b00845f4930900422fa48c5802c830b0a5c0108be900de01ec206820f04be32ac88c8431085632bc6598cad0c020f24afc915b030a062c0e28c9b194e328c198920b037e327a12fc3b7251d083e0108be900de1434380805f0df203d4840915f01d507ae0108be900de0d5c1508caf00fa03742068433085e10d46558cad196643f402186f9214e420410782212366004c64f923903d63282110c02117d208541108ca12472327a107c06f06ae32bc0108be9085e32b42198cab21fa1bec33886f92102429c0218435196610341e480dd054207ac650857d041e3f4c016420f80422fa40018015002632a464f930d21220ba418091aa83d700845f4806f244244cc84f8ca6837b59446534021804232ac2d38cb5037a32742fc8ca10abe07ac039807500fe027c050820f194a32bc889828908220ebc84492b32aa108ce15082c28427590464c4021804232dc3ba95c0822b01cc0fd4021822a32bc0109002822b045465585a7196a1d74652809f03d5045608a807503d7008401c411580de04546508753194a027c8824115822a32ccaf284210b4e32d40de8c9d00de097c652829f25d900863a98ca5013e008406e8caf200a1d4c652806f037a32740f592ed053e412a0f5ccab04061d4c6528239193e08cc650806f0b4e32d401080dd195e0d5c65b855d25161adc37d8423084e32b4659922b0ee6120c64c821301d900863a98ca50472327c1198ca1037e027c10185a7196a06f464e806f241a4bb4206802100d2485c14b8295051e32bc65b8ca719461dd42d2843524fa32ac6568cb3075e14641c986f70df21ccc84081eb05d2587428184d72c2500862d38cb500de1d4c652920d25da10341198ca1040606f464e8021196e0d5c3ba8435195e32ac65983af0abe05fcaa840218b4e32d40378753194a4834976840d046632840108239193e080c0de8c9d0aba4a2c35892bb215605fc659842721be10c46578b4119614aee65a8ca10aba177402181a7195a10ac2c3520d8ea632941198ca10406169c65a81bd193a0a14150829f053632dc6538ca30aba05f481792c2a25b1274076511388220ebc2af96172c161c320f1c41101fe0eb40f145a5885e1692844c1bd193a146428d96291965078e0bd848903c540c620883a5072508166558ca12062327c1028cb72c0e4222818c28900460374206807500de582465b842f086a32b46598043225a40c4aa886810e8242ac2af90810cce429c65a83912c3a0ba495d900d17d140c6037817f0312327464c81bd0d262fa496a86f90df642043388031257603d4889420585120abc2178cad086a32cc896804301ba1034037820517d2004c81890f7235b05fc64e51a1994a10ac6568431196610cc65b820104ce42248acc3c922b1099e0c4818b04cd456600e8043051a1034364909786c6482271cd239193e004c8788433085632dc6568e39196a0f24110860117e649ea71cc23524192fe621890f1194a38e465883c701ba0d8c1b58ca9195a)) (q (ReplayFast.packedGroup 6 0x1bc1128ca304ce32a400a83bd01ae43dc33380430012423465681e7085647941778ca684cf01843624225811232bc0588061195600b402f8ca1051200845f4820d011e007402090ab0cd6071693d80d7802a0ef42cf408981120184655842500422fa4016805f19420834047806f04ce08948f28ca306c632a400a81c50e0a19ac358802901ae41f20e2c061195610940e28cad196e01bc133822523ca328c2dc80b107aa0fbc8a5432582f63272133c1c5195a010c0308cab084a02c4016805f19420a240108be9041a023c03783252586099ca914325805a017c6508289011e0714656804300422fa400e80b100c232ac106929700de15641b18cf10e6e32a46588015093a41ec64c80f501f642cc64e4267816200b402f8ca1051200845f4820d011e007403790150f02001417482f920f6140c64c4225994e109403781870316326465984a50a210826010811717d1071603095fe8163018465580b125f232da058c209196600b402f8ca10512023c0108be9041a02c40e290a52042329a104c02d00be3284144808f00422fa410680b1038a4294653806f0826108420c8caf196e32b41569098838b018465581c50dc632ca0e2d02f196e02c464c806b00c232ac016808f004212640e28caf027e57f490741c580c258ca06ec40f2bf502c60308cab00de037405880ec81bb0184655806f060e03cc058c4a504490186037806100d602c406e848301da0c1c079406180be32840308caf027600b4144802117d20834047806f251e0ed465881c504120ba41338c9901e603ac24d8121235a32ca133c20900be4c4a06bc2e900de03d406b90ea84330d94656420980be32840308caf027600845f4802d041a0a240f686b70df60714047928f076a32c403795e90732327424182051932062465984272665081609080ec838b017c6508061195e04ec016828900422fa4106808f00de02c406e848301e603b417480f52b3d04ee2b280d881bb04ec20b841d195a0374659413b80c232bc016805f19420a2404795ef01b103760308caf084e00845f480dd0756518422540dd80c232bc016805f19420a240108be9041a023c6bc80d9811232da058c02d00be328401085a280c30e34016805f194200845f4820d00de581c1028cb700c24c84651406180be32840108be9005a08341448411011e0ec494785592c0e32dc1c6820500c2329c15680b101b245d464c40d98312458465940b180be32840e28041082200845f483b1005a0a24106808f003a01bc3a090ab0dea199c35884830062079c07a80d90161018602f8ca1038a0104208802117d20ec40168289041a023c00e806f00c21d0485586f50cce1ac4241803103ce03d417c80b181da3262030c41100422fa41d8802d00be3284144820d011e01bc0c38c9900c2079c35b908d0cce00c407a80ed09064522030c05f05de328202fc05f0552329c1ac802c80bf00b40108be900de017c6579099195a02c4655822300c102c602f8caf00de4452030c05f195e01bc0308b771965018602f8caf005a00845f4806f01620edc1da8cb5011232c465b806104ce05fc0c48c9d193204840754061851a105c021808f00422fa400e806f2156429c06e877307323264030961c81bb0a34047802117d200748db866700de15649178c9f2ad603d485995d08163105c021805f195e00b4047802117d202c465a8089196e0a3406e90ed21ee1564009922f193d03760108be900de099c0c58189194e326409d80eb0cce03d401840b1805a01bc03e8429196e156c301960e80bf00b4157802117d201bc02f8cb5044e0f2403e80b1234232ac3ae8cb7086a10bc1008cb3195a0ba413380dd1932038e181954e81bb123407192d500061bec3388184816300845f48cb5079200b4306822700de02c4655857f086210ac1d08cb7196632b44cf81f501e603748ac40b18ab200845f483c9005a1834047806f0eba32dc21a842f196632b487e90a70df61c3433887792aee327407a81ba80bf00b4157802117d2017c65580b10ab215cc65b95f1051a18141048223011e00845f48185002a004c3af8ca9193e1be42a686c703b6099415b420980422fa433386f10ebd02c60fd805f195600b4157922f193e00845f482190026061433786c72c4216cc65b405f805a023c0108be9003a01bc2bb928517f2327c65980130432104c02f8cb7051a1814100820905d2099c658836b195a010c32d84c920f5017e037913c805b00845f48ca5005a32d402f8325195e02c4650829d0aee38e206ec189193102c60108be904220c946578ca5016200845f4806f01ba327c1f98ca321461abc84686bd0cce0f5c03e82a1053e32dc653841521410f5e0e283d7194a017c03d842b086632b465b90e5049d0fce1eb8251194903761928caf194a017c058802117d201bc06e43d7864a32bc652805f016200b465a802117d201bc101823b046a327c65080dd81ba199c84696372516328c65b8433221d03760108be900260374037859f21ce0f1c07a810107e632c2192cca5200a017a0e7c3fb0899017e0e7805f08a1073e02f81cf064a328a0e7c1cf195a32ac657805f00de0f5c8828ca087af02c40108be921fa1be484082112145073e0e78cae864b01bc88741cf80be01bc8828ca1195602c40e78cb7064a549c6514325882200845f483b101ba) (ReplayFast.packedGroup 6 0x35e016807300422fa4101820d03f23282030c02d00fe00845f4806f01ae00a4901820e8057329c030802b1952010c10c402b80c2001c00082e900be32640c3802d00fe00845f480e3194a029c0518caf193a0ef407d923b0055038e030800700be32640c3802d01c6480c85b40e385d2017c64c802117d2038c343810101b5038e0108be90cce088c06b40b1805a32bc90180a724fd018602f8c99030e00845f482e900c2196c652408981121d0433f866700064a54015808f99520ec43624089805a029c657805f193201fc0108be90082001c65180db25e615d4654866d2529017e016802117d202240518c9d022204ec058908d005a02240538caf00be01fc03a807300422fa407182e90c82040c650808f04060aec83e811319460b440b68297196e16ec315963d094632aa0b6c103194202c484680e305d2023c101907d194600b4044811300be190409d80a3193a01fc0108be9003a079c0048741263a05e4813408f820632840108be90422023a09dc02d2c6a0222047c1031942017c07180e905d202c4846802d0112028c64e80a7195e01fc0108be9003a023c3c6907d0cd6328c089813b194e05f4a3e8295217e15643a08cb72502103c2de8cac8277017c074802d0112028c64e833102da0692089c103194202c484680e305d241f4651802d0112482c64f92f72942329a081c0e3005a0224051910081c7038c0818ca081c701bc075802d0112028c02f802101c602c4378802d0112028c64e80a7195e017c241807f00422fa41d88411244e4b541cb8cb7195a15649858ca3051e4c6c0bf9116820701bc075802d011201cc0108be9261a327c00981f9005a00845f48089062215640538caf0146017c2418203235e038e09a849d195502c60168089014632740538caf00be01fc0108be900de199c0588ca101c632c424e8cab0762040c8649647040600c2081c02d0112028c64e80b121063282071c05f005a00845f4808901623284188863d0cce028c64e80a7195e01fc1e381130d1a4a5464f8ca90be64c32058c66700422fa4108808f805a02240518c9d014e32bc02f807f00422fa40478cb1093a32ac1d881110061023e1e381130061022602f808f19561274658802117d202241e380b1195d022602f808f19561294659849d196200845f48ca501123284016807f02061c340588caf082614542218363241257ea058cca5005a0294af3408f8112328402f8483011e199c37880b101c604ec1ca40e380be120c04786670de202c46578411072102c604786670112328402f848300422fa41d883b5195e32c409d849b016232ca047c02117d232940448ca1041a00b403f806f011e03ac07a803107621cd2047c02117d232940448ca1041a017c241802d00fe0ba40478cb3093632c41da82090061023e144802117d20834016841d011e05fc64e92032c222ffc8a486b6811f00b403f802117d200748dc813b195e0ec437a800103090226652808900de038c075408980be00b403980e9011232ac1cf82008113017c07480f5194a00b403f807300422fa404486672ad6327c0fc82030462590c01840898de2017c07484830112023c65940b1883a1bc41cc408f883a1bc401680732be60802044c05f090600b403980212322480cb088201082215641cb405f80de03cc0448ca500be038c650405f8112329402f8cab00de03cc07680f5005a01fc03a802117d20834047813b195e0ec401886670a22488a047c089194a0a240108be9041a017c655806f01e603b418380f505d200b403f91a3251e07b4acf825f19520ec48468063196a480c33392911939022602f8cab00de03cc076830701ea0ba4016807f00422fa40538caf076201846538303194208440188667211a46c4016807500e61594b018cb680c34434016405f80de03cc076830701ea00b40108be900be08141b180610152142cafd406180de03b407a80f3005a01fc03a802117d2029c98a8ca522220a2c0de8ca080bf01bc076802d0042017c901813480bf01bc076802d0042017c0308ca480bf00845f48cb1078e01bc07680f5005a01fc03a8223006219c4388805f06c632a41b58b4280c3028c09a405f8a2a54a2016c02117d201bc016806119560224657822500be10c42198cb3196e05fc0c48c9d1932023c058820519620f1c28a95de816308940308cab00be10c4659818904ce3262047c22500c232ac02f84311966062464c802117d201bc07a811701da1274658405f80422fa402f8ca1044a023c64c8187194e01bc8f28ca3038a199c846917e811f023c0448caf01620184655802d00be3284144802117d2083403780f305d20714333908d20fa079c0f68ca3000a0dac1b1807d195a32a415383f7196d07160448caf00c232ac0108be9005a017c650820d0389023e0448caf00c232ac0108be9005a017c650820d011e01bc1098ca723ca328c1d085592146423433383d7093a32c408b914687af018465583a1044a32640c48cb30942126436143a18426329c1128089195e0184655802117d200b402f8ca104ce32640c48cb3093232c41b1910284cf022465780b100c232ac02f8ca1005a023c0108be9093a12946588cb3078e14541b58103195a1c3484b8442842708940308cab030e062c1094225811232bc0588061195600b402f8ca1051200845f4820d011e))) (q (q (ReplayFast.packedGroup 6 0xc1e0fa82d324510c16a2f8b5306f62dd2181c6350e3e1d3491a42b78f061b6c39584db06510a3e6638df284cf099c4d4923704ce0de44cd4267a5f648da12fc257117a4f22126c09700b108b627a882a844b147c9b984d884372a24a058b828433568c551421586ca171a109c33f1fea1b641b0420f84b6098415392e6841304a47ff40bb84ae0a0205cc0e505a24e3a05bc0b7017202ec48640b7925a02dc54f4205885a48420f4c6031ec1079e27a8bbe83cb17f430586071edd07165da84f7179906fe9f08bce837b0b440a74185830a36fc0808c2c830b044407e8c1082fb1884314830c82db0e3c2b5413f80ee07ea09ed5db077a31e209dc0a7202d044eab892a2821f117cac2410387b612ba07dc19f0a21038e12b85c681bb0f8c2e340d988c651a206bd43f014a02c61b284068153100c04dc4090136015a047c6270c3e0c2a044c1d30b5501be6b08105022e043a035c2ad2429017e1a188908063104c1fa84d7027a1a5c38383d2805b135c487402b87fa47fa014c5ef0bee10bc2e3402787ba0212010c3ff00b5001602f8c9900de4dd403782e900623284013805f193200845f4802b193a03ec002802d00fe02249868c9f0026086c0148ca30cce1a1c03591dd23250226010802b000a0224016406f804200ac002802d00de022665280a9051a0362037c0311942001402f8c99005a00845f4831100de329c0478ca304360a4c64f8cb7261a08b42be82fd0111023e0378ca700623284013805f193200845f4802b193a03ec016807f00d6326c8458013193e08b4139952a80df00b40538caf00623284013805f193200845f4802b193a03ec002806d00d201fc14c90e1196e00a43339145244901ae90d95dd058900c60158005052a0a3c6538ca30062326c0ba921a8063017c64c82f3000a0a3c651802d242e32bc1448ca5004e00845f4802b193a03ec03f9155211615d400a80130cda32a464f803125e60f2465a402780422fa4aaa800500422fa40138ca705160a646528fd3196d00ae002802d01463294144828b1942329c0158027804e01ba015c005005a028c652828b194e0a1c651828d196e0a24650806d00d2017c64c802117d200ac655806b0cce5914241848d2c0232ca035c02d240600845f480a3194a00ac65583b100be326403f960c805700141458ca7050e328c1468cb705123284b268ffa800b017c64c802d00fe00845f4800500d600ac0479202805732740588ca5005600b41ae9473194d02c6002806b00be3264016807f00422fa40538caf011f023cb1f402b800a00ac65582e90162328406e805f193200b40108be9195e480c0538c9d0ec23292058c02d011e1604657408f805632ac0108be9082610546598cb70afe2fe2015c05f193200b40108411083e10746579203196e04fc6594027805a01cc10181fb0c7e00845f482fd011d00160108be9004e0014650802b040601bc17e8305011f088c6528089a12217a4654406f840600b4030c07303f100ae02f8c9900422fa4080805f193202241928089011e199c378805f193206246598027000a3284030802b00de0bf418280b1195600b4901807300422fa48488ca9077a40c42ac839103f6120caf89601196d02c6016920300be32640c48cb30302326c0108be917f213842bd406f805a480c044808f0cde1d1436386670d76017c64c81811936009c0028ca100c200ac652807f00e600845f4806f2186328c0588c9f20f208041188559196a18341e485a10bb20ada058c1c1049902260138005194201840158ca500be3264016807f00422fa400e907b00060054009867f1952327c174811280c3017c64c802d00fe01cc0108be900de010401f80630002001c6518c9b00520cc43338687069a036a002c02117d2017c64c810100c232940df802700be3264016807300422fa40378089000a06040c4817b193632cc64e9203011e199c84680b11956581c65b932f05d20d4c83e9384816300b402f8c9902f632749018189196606fc013802117d202c41b18ca929361834302910b29d902c6016805f193205ec64e9203004207945f4408f805a017c64c817b193a480c03f802117d24a540188ca92c221b12002c061194a06fc02f8c99005a01fc03a802117d200743a090ab20f6424c33386b1000a120c01881e9071e1564ace408980be3264016807f00422fa4020803f00c6328c64d92dd0d69018602f8c99005a01fc0108be9014632740bd91228057017c64c802d014632740bd80a7195e01fc0108be9003a1d0483d8667002a023c018402780be3264016807f00422fa400e8ca7030e009c65280a7014632bc64e80fb0056328417c858b042a45ec65a8089193d00ae02f8c9900422fa40168027194a028c64e80fb0056329c03f930d193e004c030877b0052001c3aa406184064322013c02b01ae00b403f802117d2007402f8c99194e061c07190ab0d621d04333802b00c232a40818ca105f2162c5ff80b1004e061436241038056017c64c8ca7030e00845f4801d005a01fc07187410cce018465481030026327c089c02d00e600845f4820103f215641b28363195a08c4655877d1969040e02f8c99194e061c0108be9003a00b403f80e3213901860108be9002a0182071c02b194e017c64c802117d2010c0008007195a0d9465480d700c2199c3438101232d) (ReplayFast.packedGroup 6 0x3a0a345c68b1f3100b67aa8f4f1ece3d747af8e4b07e200b2345c01f1ea6350c7dd8ea9051a106c0bd868a979f190425692b5179b18a451a46ed8d121bb41c041e99fca07a47f34b4396863a322d5c03f0b552ed65da848d090e3dfa5dacf8109123e3a15ec48905792e66011841f21512e5631f8b83859a0c325bfc35b06be37525bbcdb906b6378a387cddb1b66146c6ee46a7a68e09fa1c9c393010e024465c43938cee110c386870f214e1a9c1c980831be2330c0268dfc96bf11a4315471183ba14bcab0467986e25332147ccc7051e33141fc8e088cef19dc33c90a70e220e4c2218e010a3636e207fc17b01fe036a563d1a71b2124fe56380da81073d547418e471a42146c0414927927e17344934b55832206e22c1c63f0a6e160a5a1c1e31eb52d065a0848906ba3d4a5a0cde709123df2223c4150c0a111a59dc41f2a251aae3558ac78912544a561c11b219603b255fc21d25d52ae68bb807b10552aa629887358e6a1132551c6ad0f12512254ec0e3085e4712547cbd909ee2f12544c38f19b52a0e91f8ac082f305e40c0817b030e388a0bcca8302f2060c6da4a83aada36aa539c10101f23002535cd5f0216301a517c25704fd28b60e882e693eb0d6c19e83591ade4d124f4d38317bd045611b8577022a00e215ec2bd236a46324b5c3b1262d259e0408d78921f2b8458c838f1609242e27e8aa291c340f49e891e09183230475a851528810186030803891b70bcc6f648c18a2e5102448c4650955223682d9069069d212e05b884b017a223a364c4150d9121be0ee9463054520ae05384508f0f28bc1d08a368f03010401e8d128efb12142438de28ef7188c31385848ef3460c2c647778976117427990f48eeb18bc27a86548ee71dd43b98b99152d1dd643e8887098222023b9c4c7098629e23b1c4cb021d1d8682791d28ebf415c900475d8d5207323aad341127d1d4e1b285c08c2b1cc439786e10f1218523a2c5c906991cde59685d716751cd62f680848e670dacb1342a982fa0aa4285467d868219f238fc0812481185630a94ca8e2f3ee475385191f5d1c1e3838e850c063ada383c60d0c023a32382c5d115211c064d485d1135d1bee37c85d10d791be637c8863063a25b237cc31b063e223a37bc0732942537a37acab70352242a2bec57d0d391bc629886ef8b5e5622374cb210b962c9a371c6e311ba172c47046e38ba2172446d427b846a4d1c13d46d991721b462e888ba8d8f0ae415d807c8d8b11d436883fe8d870d04a6342dd8da20b7235ec6bd12ce0c7442f46bd863e0c6c44446bb8682547a35bc6270c464d1c9d085848d630d1c82f46af888210f45bf408382f2020a356c4b726f5087e20e821e83c702440f146ab81fe551234bc0911a191a5631893e28d270ebcae5468d87be56da338c4cf2af519be0539416857b104415e466b8116560232cc11b2ab9187621795268bfb05ac12645f982ca4eea2f4c03d2acd06560ca814e8b7716bca7c45b38c824a1a2d5c41d2955169e23294e68b4b0dac9bf45a396aa13dc5af45a18b82171c21993208107020cadf41cf8846073a2b3c19723c9126e14b849a8a171884988413d827a576c1da83ad074e31ba09ec13d0a160f041dc8c768a173e641e38c6a827b04f47cd44538c3e189c8c1434d958e174c2ea9339151e27d45418ac7157211042cf8ac30bde16542f1862f0a162aa427b834d08a63fc2285cac70bc6142c2b3860f055e0ad44b585af03a63fbc7f48249099e3ffa2b3cab90eca1da47fc873f243214949cd81ab0ace22322cfc3852599162e27b95068b0313dca02857d8f7253fa285c57d155218e42598ab91506131c260888d153a192c9188a6b158e174418a850b157d14ae294852b0cb1126627a9506869b0d3424c450388aa4d940be434d8afa2b1c55c8a8308820d344468503153a13442e89507157e4e6c2298e1a8a072ae422085d126f6515c55f878906ee51249668ac2869b120c55c81ab062e0c7c2918a6b12d61ce47fc90c528920d3419e85028afb2ae425d8a828af71bec8184567867a0d048f782d114e512665548567157e2b1c31c8499099e192c229cab90b1e16bc2d4896b15062b0c15a84412722178c229860e89332b1c55c888d09322b0c9c887890e7e2a0c22084c70a3915ae31c864a8ad306ac261851e893318e42d485690932407a2b4c52f0b524a6c9c582ab2c49159e2e88ac68ac706ac291450d86d6100a285c5af12d5140e9e98ac289c318fcade44dd8a52164c2b4413d827a3efa26dc3f51fe60cd2264c0bd08e912961ef94dc894700f400e8081256112868cb869522d9126e20f85652055122e3c392ca889b171c2e0844b854e17da20cc71709ba2d3446084bf172906ee05181ba882f18e4a09440f88f2033a1ffc2c905b90ff618683f786a20c3a1fac2a904010f5e0cb835487430e841eb83f50b5e28521fac4b509862844435894507ea0c6c4f243f587ea0f4c2d4953e87eb0c544fc43f388ca47821ebca0f074313041d095830b5e174451843a1898212ec51684c710de1104259858f074228cc2d4940d12920c544fe831b13d20f4e0ed9178874318bc2f1860f0eca3fe43298651274e0cf427891f913f90e6625a8810872b149c30892510b850e4606e862523e10d365548a7306530d0486243258a72171a188c35b1849)) (q (ReplayFast.packedGroup 6 0x2e034822f201e005cb0a800b06be2d0a005c22f21e600e403f806105d200ec07a8017201e01ccb0c863f0b060a3407080690a3605ec06a801f007a105433f865f0e821a0400586730d461c24360914d02a200b46cc8d910772111a016c22f00c2403c01c80732c3218fc2c1856f051a020c0168265231a0d7c7a5408380d212cc1178061007201ccb0c863f0b060a3404191d501a1020e117803b00d212cc01c80732c3201842c1856f0c7e03d4807961521e60b345ca8b3b009a38dc0418e5d04d2093a034c22f0076403cb0a8069051e04a47aa835f1d550a3e1178061007201ccb0c8c9f0b0503860bd803d015646a433f841517e501a6117803900e65864030858321e6585480780a10c7e0a3407080691a4a0d7c67b4069845e00e40399619007601842c19615201e01fc05082e90c7e15bc00b828d00d2038414780f5007a0a4c6bd8eb70156107c33f818918223acc17e8b5f146a51b2149c03d045e00ec07a806105d200e4050807f201e05ec1af8f651b26107c682428f82523d7c1af8eb0851b1534a3181dc81c301a400b822f007201ccb0c803b00c2160c2ac807f201e585487980e1051a327c094835f19f10a3611790f300c200ecb0a900f007201fc03996190ab2005c03480e10822160c2b7863f01ea0ba401e8287051a04a41af8d77015619fc0c381891d1e3a8c17e958f092a2d7ca36428d86be3a82143d031051a1bcc29d867503b609948c640e181c204a47b58e871a4e3d3c0bd803d074a2e62070c0f505d2544429d80e1000a33b468f83930ecd0386208803d051a3a046c7817b1a0901a6117803900e6586401d80610b061564050900f2c2a43cc0708069050e36cc65e8ddb1bba04a4a888d5d0a9a05646eb914f236a40c2146c3f900320e9481886eb07010a1e117803900e6586401d80610b060a3c034822f2c2a0d7c6de40e1a01e08bc01d80e11bb2048c7aa40e1845e5854034835f1b7101a6117803b201e58546be81232685005e117803900e6586401d80610b0615bc174900f2c2a43cc00b893f005a0994034828701c235f40918f7f05163d52143c06d051a35147e58eaf234e04a46ce406d9eaa3a0c6908129158d01a68078017127e08bc01c80732c3200ec03085830ade00b4050807500e2585487982870b5212cc06a8bcf127e099403680690b0615bc31f855901ea0ba40ee886f059a41b433c8b5f0296144c1498fc51f420ee415e4293851a1a2c7238f511e963d5c1dc84d70b450a1e00b822f007201ccb0c803b00c2160c80785a92a22046c070ce07051a3762026c22f00c200e403996190c7e0bf45fc4017845e00e4039961900c2160c2b7801701c200b464d900f045e00ec64e8ca302460132070c22f007201ccb0c803b00c2160c2b7863f002e4cc41668b5f20da57d42a680f5014201c4807961521e603545ca814b005a326c0708293051a38cc6878f191cf23c540aa90ef229d0386026812920d101367b582871e7100b6117803900c24cc416695f500e6586431f903f17f2479a00bc06d00d208bc01c80732c3200ec03085830ab203d417480a1201e58548798265002e00b402680e105320d7c75e81292a22360c2a680ab1d4e036c1c9c57b0d210a667f18eb71aa604a48d38da481c301b403480f5193101367b28e8d194a0eb4355402d802e08bc01c80732c3200ec0308583194e01a431f855901ea0ba4050900f051a00b424480e1075a0e9c7a6854d10dd00b61468017045e00e40399619007601842c18ca704ca15bc31f82e9014201d4038900f2c2a43cc02682fd2b1e2d7c51a829917f20d9c35384050662144c0164299845e00e40399619007601841478582809b0a3414c8d1d1cfe3d0c8d381291b19005e117803b201e013414c828d002e0e4c6be81231e850e4e117803900e6586401d80610b06403c6ee828f8252327a00bc04d051a0a64117803900e6586401d80610b06329c132806d0ade18fc2ac80f50142403cb0a90f30966005c6ea8ddb0e1e0bf4ac783ad17f20d9c353828f06620e4a00bc28d053201a4117803b01ea00e4050900f2c2a43cc6be811b1a3a3d0473f8d8d0a36005c0ac86a4809b08bc8079615009a377c7468d7d06b63d22026c22f007609940369615051632ac0268d7d06be3a6a026cca9045e00e4039961900c2160c2b7863f0ab2028403f961521e6384c6658def075a0bf4ac78bf906ce382c1478677009a37ea655c12306be370a654ce191afa3e4a653c265045e00ec03082e9201e58548798c9b194e327465181231d7a0d7c7b54ca7994e0a4c1468e791a1e3c6c8d381291b11329e65282871e72346c73e8129234e362a652cf6b1a5a3a3409491a71b29328e8078c9d1945326e117803900e658640308559007603d48078c9b193a3284651cdd3050e377a650c22f007201ccb0c80610076046c64fc5a92a213276807829905260a346e88d7d1e25326e036806919330ba42449212927f24fc7ad82931e2d24fe143828d1e5d0af615e80af211e24fc3448fa11a8a19d48c642bd9cc2396c15e8ce496770604ac740e19676038210fc189091a57ac10f4c1182f6061c74a4bff807a010c66e465f807e197a5fcc3710c552fce7d083f91a892fb675383f919f92fa60de8335029d1a9e2e086a683033ff45af814a8123105400f803f030202bc364867f0122) (q (ReplayFast.packedGroup 6 0x173c4f04cb197ce173c52b4cafa1ba505a30dc61b08e132b60fd808e995707eca4c925e995303941a58308994f1afc184461b88b2115c550861b08b2115c034892e994b06a48684ca3832e4482650c05904fd327e299926a993b3d9c1ac8f8e993704c4b0a812e993301d403c81b89867068c3f64c1186821fb2604c25727ad2fe60d48a5897e7011413f4bcba7fa2f2a5f6d003026528860388a20976b06a44764b99aa2e1e0a5bbc37720712d5e288819909d92d360ee827c8e2b4244201445d89fa1174185830f067a035438a4b4388d253325a0c4f70fd92cfe9d594869677033482d4b2988c615e2360c6c1167d2b1e1f580e2856f0d1ca7e84f502720ada556c3eb0b81168e2d184f509fa2d5a51ac05502e128563868a1516d527d62f585ed00f9259e2f5928308560212375c6eb12b60c7c43e493f86362a0249bc0c720d124c60768308923b01cc8094711831e03c2352c6a50e222d122bdc57b02e5246648c8313063a224a48cca5b062e21f2485c04528b1236e02a948c90df09148b28242906f52fca1047798c4a18a43bc47c986fe22a23a0c53923891c462eb85d116911c3e2e585d116e11c362ec85d114351c2e1f184ea8e13052427546f380aa20c45fe950f2a6205ca375c31d0636214a364c05505011b069f88b4c8d5717743e446a79f6e3e9c26b8e588d4b174c2eb8b6a864b47c41f1833106491a8e12b93fb01c51a5ea62809981320b02349c43522511a46059905a8d170dac273468188d254da33bc5390c5519d682b94fe8ce706e49b6465f809e28ba2c1c401297e49a22bdd4db02e906ce0c68165036515e61c1847a8adf28bc12b80e30b8a189c5f783568443028c110451387563be224acc1302223702223c10101fa30ba222c29712cd110e0eb924e883f08741088ec8883b18cc1a387ec88370eac75443f99f2e3bd42af8f84872f2ed46f5439386860e621c0d5191bc50b760d48398857b082c61942999b3e3024149c0fd18490a3e17882ef1b990a3646d8ef2850f54646f182ef1b8d09a660a862523c1093e2e183d0845f123470c421f976a37a20f1c25723da0ce431382d1033e421c8e241ad8c560ccc12d417b82f632249168fc2830f38bc1798dac8303189c31185891696570a0bfc5c10b8e0a9c12d417ba6021a4c63e415982b22ca421f8b2a82b310ec2208b2c82af253c18d89ee82ab0dac8f341539fd2483c7e140ff899e18e482640e19f2e3e1c2dc8f2680c301846b140918122055c0aa8d7a812300140a98cf680db24dc27e893080c3339c0ac8153199d012ea19890b155900663278f88802f3afc28d8fe4801708bc01c806100e65864005811506c618fc38882cd2305002e1178061007201ccb0c863f007601c400585730af20064166906d16be052c00b804b0676424403690dc81070ea4ae4406da2de564a025c039172a01c489040319f663f241d28fe0802f08bc0308019002e00ea00cc019201e08bc01c80a100ea002c03996190ae61774030863f05d201c4b0a803b21e6076438882650be6407c2fa8129099e577413f8257252614440a4824b239a13ac18682c70062012a034c4c9017a0b72018c069009a36bc744803116fe0d7c7a3806d075e3d02018ce231aea3a547498cef015a00c2034c35b06b23a2c74183af1d09012e025804d93ea359a025c919123a4e92016c2d12121008e8ef8406803f3ab41af8f58803308bc01c80732c32002c2b984b3203d005e08d9068801708bc030803900e6586431f8559007603d4050807f00ea01c4807961521e6160c2b78017051a01a42598ca1179e002c0118019075a104400f802d0096375c6db8cc10c0a00f434b90090e1237e4b1d85131bc20bf45af404b875a40c414390a7197a32e4386851b088d00b666582871bf5007e20883ad05d2078c244821f072e429c386802d0886007c5f6402d8966144467d82872439007e22384431d020fe4676401989662f3c2ac80f505d201d403880191b763a7c1d3821f0a223aca00cc4b3179e03d4174807f00ea01c400f85110032121420e8b57102e0e9c41b8df4803f0ba428b85110033383c7f38d510912107c01e8836801708bc030803900d212cc03996190b0632845e780a100ea01c4b0a800b1d52006428b85111f81006611780390142002c7e296151d52403c7a980732c3201842c1856f0032106c7dd804d06ba3df200cc22f007201ccb0c803b00c2160c0348ca10142002c6ff96151d5205ec8798d43007a007c00b856f0c7e03d4174807f201e20dc3a0865f0d46397c0d6815116820bf459d400b845e00e4039961900c2160c0348ca121e6403c31f828d002e0ba4050807f2c2a002c6618cf31a8a348469d801f02f6146cab283b9088e1c3438490950e82001c07f400b845e00e40399619007601842c180691942403c31f828d002e58540058df107720fe46dc8e07003200f428d802d0c0a1fec364402d81ea37647a5811b07f2458c6c84019801608bc030803900e658642c18c9f00d212cc1178061007600e403996190c7e160c2b7807500e2585408d8bcf1b7205fc5bb8e0305fa2d7c289400b807a01a411780610076403c01c80732c3218fc2c1856f051a005c07a82e900fe585400f800b1d5e3a0c74e84150c0a0ee41fc8019088a43e4048870b030e389c33a8e9100960bf4ac781510301) (ReplayFast.packedGroup 6 0x347c3408511086a17020bbc4bb1139011e07781b70a12566c03b807902ee42e47ea8e871d1a18dc46384db0bee0e8c67492e70c8e011c62a88b716c2321c70790e91ec1210629c81d5108200dc11e800b00e639f431b8e590b1139f629c8bca908339f40778539036e0b7c6f9862b10823a3631b8509030a044c64b8647088d39e62c881d51cf13a1e03b807105813a06a5f9141066d39e673c8e7d81b2289273cc53908c60b7c9f3459185ce16440664e618a12231c7c745918b220e1c393459185c240942c8807304b6333c5124e039cfe3a6c3028e948b2340946f985911083320c42045919c0600dc17090251be605340db80ef0a12044c0c28d25037e38bc2c88649088d38be4fa85ad1c5e1dea701c2e10c4e40947018e5986d605fa701c2e10c46132c6894df387d65632667c62728fd325e2c881be9797096c0144a5387d64bba515d44309d10fa61f4919c944b28ac2ea85d30ba22892515ca2b14a6176c5c64a2b8bae17645154591979607142c893b8979707142c88bca90e7320c43b487187b20dd2434d29306e92106433884110d221cc15b8870990717542ec88dc98e3460c25645238882148a616cccf17552e765ec837d174d0a4e6f982929253107c616418795f22e744948139030d2ef67e88bbd192d30de61b821d04223b1a626cae7189a2b6262bcc57096131be5f5821119a130de61b82071889315e08e84a69883314c1058c4098a731bc62983c1078e3d32629cc570772314a637ce0318b11d6e46e837d11890f2e26b8c82877f1d6c1b18e5918e20f2c1df83c518dd38de7308e3707560ef47be4e619ee631741d88f709cbf0d942264e5d877a0ec47a54e5b953a450a72ccc711cb20f041dc8c889cb331d41e38fac9c97172c2e489da9c8f391c21d8441135d391e4eb843d134d323e62c8f5f07623d52638cc711c8e0eec1de8c8e9c8f32141e18fe09c7322cc454843f115d38de62f83a518c11abe21e86ae9beb3aec07e8e169b73482c7094c558a1222dc4638fde96f315cc12048b796f2235c21e88b690d70dac90791e6808f21ac44988a9008e211a626c43f15c10a4e969829301fa4b44605449b8a1204f42d18fc7191a3fb478482110935157e223855f1899144e289820b1bea3154a5383a518a52db69c38b6c96f310ec22088ba8d5f06fc357844116f136c62288d6b88524b9a626cd6b1886156c626455f888e04440808db90abe36c2717c9f503e602141f3807c9c4f1124710c66f25cd31066208c4507823be2620c3c70772310270ec5d1116507ae0f5921e9893081c62440298052382a709ce0b0a7200a2705c5390b8531c67d98fa9079231c2704cc391dba0ec476c4e079162175c4544e03ab0e3d7a6b5c55d1ad52d865b08c45075a310a5b0c3b5078e3bf2411c8230416084462c4823988e088c7724495892a0bcc1778de8892b208c7774447888e1252289c51316c137f622994ee9bf710944154df9844608741088ec496c337e4622492396ce2d844914df998820e946214df58422144e28983bd07623bda289c5131df9003e008800f000931de62983a518a905ee63b817a9be704046f9947485270a4ca3a4df3877a0eac6ff4bbd87623fa25d2c389089106fe9f081be96cb10d428841bf977e13f40df4b6196562b9c15b8b6096b701ec857444f814a113a5a8cba516b62d4425a8b64974b2e949b184b717792e969a68ba49be32d6c5a887a716c937be7ec84791d9537b60eb80cd05cd379e0eb8dde9bc752e4254424d849a0a0a6efc2e10c4e51126edd0f30cf60a0a6ecc9d90ba227826ebc3852951375644e84411125374e4178de50f5537462a68bfc9b9b0ac451f4dc39aaa08843644dc188762a426dec281276a0a0a6ddc18f01d536de83c82a3237922561b294869097227c2eb8894816f212c05b88c49b6711045c24daf93f217545734dad8baa27fa6d5c29d040124269ea89089b4b09f41418ff32a99367e1b6847a9b3b01eca994abf80262afa5ffc03f17fd0cb619694ba9b33007483d40d780a2035a250c0af0941365614a8f0e8b4b18e42d24d938dd217442e48b1e90934f0442481ab127124269a4890896ef1b945bb4d918c421de26c4c0532b2118f631e86271b11363e0e88a2d1b1a03326c5c2831b160a026c6c6c91aaa362e15c8262916b3ea47a786051f690dee1be837b116936261cf858c9afb0b34a324d79873e34726bbc3d9287135be21c94869acb178434a4d63871a546a6b0c83d1abb172c41a4d45a6da066c09949ad8b9226b26a1c5c917c134ee21485f49a5b065c8434d25869e06dc0d04d21a7722f2a12cd30f237a050412c807c828f051c68f84eb0c5209ba68fc14709d933a6100824699a335946688ce91c3907160e28bbb89ea2eea68ec46722e1344e31491709a1f067c0cd84a887af0b3ca3b83d7206d343650485db15e531de71092b918d60eec63b44cd899a33e622f857899ef2d5c2734cf39286176c4b94a1994322dc42e78a1a943317242ea8a1899db4b8455a4ce792de194a66ec283226a0922667c3791719332e03981f3276d331e1679466998701d41604cc18542091a65bd23d196d32f68b5817499730d8c94d4cb1997232c21fec62707f9289e2ea85d3144d32e62e485d514a932b62a7861f0c4e0ff40768077033632b265bc1fb053a09f265ac9571967)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf842f785ad0c6e325a15bc5bb056e00bc36c950503a252bc776838a868f01cc03a85f6834352dc26994af034214e42f742fba9e604ac0ba42df85be0aac66042df8bee330c67442b7805e10bc15b95bb01860bec83082de85f700bc15b84df2906030cadd842f06e6133c17d8a451e660d1c2fb85ef00ee0fac0a743478c4650e498c83eb0016536c09642fb856e00bcadd80c3085e16b416fc5f70bde01cc1f5805b0af50ade0178365296e0adca82862305f6344c20c82de85f712cc16fc2b703a210bc16f84af1b490b7e15b802f2a1a1124a82862303a2337451680b3058e0d947ec94b7085e0dcc1e785dd0b5a50e498c817b05020fac0f0816b06fe035416f86130c662b84626925915bd0b7e56486530f0a0b7c36982fb11250b7e3c187850dca1b4c17d8ae115b6492c56f42b7805e0d94a5b842f069e0adc26982de856f0dcc15b834687af04f411e8030868f0d940d042b7805e188c15b8d1306ca52dc217834f05bf106483085f7095e4dac9a142b98b7a098215bc373056e00bc21782b90bee17bc03b83eb21790ae69748623085e16b4a1c83eb1afe42f481682df1d0e00dc35442b7805e0d94a5b84d30c4600bc1b884b1297e36ec075807124c905360a683ad078e31fa0a6cc8b076a3f12017c2b9029a00bca8082b7068e0b3cacd846909ce144403d843525ce0f5a1a3c02f0572540403b807907ae14e41a3863708990dd680d83c9254a31ea1a3c02f2a02053415c82cf217242447ea8404856f00bc0a695010c720ada15cc14d005e540416783e107be0f5c03b959a856f0b3c041d1df212202a2018c03127fe0adc7d683ad1f3d00c601880831f520ebc7cd42b787720e9c7e141a18c7249d20c3c0a7058105360178047968e5404512402f8b76011c45781d12a9254143118a2d04ca0d3c07a82d504060ae46c4868d030e05342f781a10c960d1c15b8b6d1da600bc6348125047e2de215bd505145a0d1c1a783750d6e0adc26086e997ae17245ec42b796622e8c4958b9f056e2bea35bc6b7098217442e58bde8d6f172c9a8437586ea0494339c23f26850dd61ba867300f23f541d1818486eb188c314837518ae12b4800818486eb0d8c1b5839b28790d1eaea85cb0ba21ba41a38b3c834322bc0a68b2d008d05360c38047115e0ae4516950503a21a340a695490c4602cc3138629069e16b4830940d192e1adc259812702520474ae3827d050209140d0804522120e74ae18375195e0ddc39989231be2172c4544923869e35dc0df88690b323482434cc671f1a0ec47c147338cfa2b2c23a871d0d420d6c0b14187808e22bc15c8a2d2a0a0744346814d2a9236243118627058e18a41a783e128fe36c497382550e6634942268ff306c601e464c843518ae03cc491864b026619ec434942529e251ec0c38b2f096e1df46858ae0965f17445dc4187830e2cba434d5d515962b2443484c10ba251ea491c4b3025221a46c789230ba222a26c7c34f1aee06fc2e88d209aef31947c083b11f1521a6aea8acb15922b5429485d1037e4da45db90f48e6741847178127023a571c0d042b9915e074415c8663839a098c039807700f60164adc42b9808e22bc0e881cd145a541431486230c4e55244348ff304aa0d3c1c5844905722cb43258d250b820fac1b583e70cc64bd411f82828cc7080c12082bb027a443c39985090b463b447c08f950cc63bc2399c0e70e65349631386290b7a461c2fb4b2d945a07440948b2c90d316b4830812907160914434836b1ff617025bcce9b06be3d22354cb7904910736ad8827c805f004c01786690d52073490f81c11dea3fcc7944d1f8b222942565c34106862b2a457c5bb115e294264bc53706d635da596c64911bb09246d58244915f164436c48a991522d645b184b5169d22a62d18b6315c615f449046d98b7628922c8c3e10a7205fa07ecdf5192e3ae407e8e148b03174445245798db2174c2eb88dc857357542e885d715e60d1c59641178bae17445794105820a37a40808c62820b041408b8c06830b3e2463183b11efd011e45781852a0a0b3c0238d8f1bda2e2a0c2c8af2a0a074431482cf008e06142bc90611b4a0ae4ad7826305010a4e9fc958c830b22bc516950503a20b3c66e834f036e11e426580ef0b021644149836b2b1a14240c288c700be3e2c7bb83bd18c906165168def08f2132ca8282cf036e03bc2c0829306d65634284864903091646a8281d10c52337431385911152369262ac419268522be02388ad8b762942423c38708f51606259834f036e2b242658a53115a224c4578581108d22a62d6824890e301ec6614591889237ec438882a830b0d3c0c28a53088e06fc2cc95d4808f011c516859101990dfe224834f1592294c45488ab1c7222c41bf8f7294a7294c08880fd180d294e6da8101184516460239505059e18a452981d10c4633741a78627036e164462a80ef0a12044c830864b00be231c6d28e611c4e08d4a1492a11139337601b9135013e0a0a62ad17106d60e6c1cf844c8b23011ca8282cf0c52294c0a681d109961924077850910de349466e82b9057638bc10040478b222d84171804701992d86167820f199d16462c881d514490a4e1a78e370526017a420c0731795011e2c8853908c6075473c8841059e18ac023803700e22884340959a808f14e4231804707d6) (ReplayFast.packedGroup 6 0x4fca6f1c461145529562688b289497118c9ed4a3d848a048c184474794aa292ca248a3c8c2f00bc1e944718e8e1b9423884750c2e4ab26ecce0b0b8e10bc0354db78582402cacb4d9d9b1a0d4a6b5cd9d272d0f661ec827f080e35aca5d4db38072552a6d8c99f06fa26ea6d5d0f3007202842054d3f8c82119c69f4da5835214926c7c6790109363603880e5289d163631f93dd06161634072912086f7112429d838b06f622dc7d44d89847e08f46aa4d7f93ea2872654cca901ca0c2435f81328d9b0d4c0be446d8dca1b343a3854527320b64236876c9afb033c4184d77828227d2454c8a90b8135d602a86c91aaa09548bb8d69a162101a0a3d1f30c4a051a692c3dd0852100a689c423272d3436a7d8357272a521a349c0a120e5051e1f18c15265205140a386929a170f8cac64cf982724912676cf830aca3bca66ec5d10bb20c944fb4cd984ae32b2425d3a710961a72668c3832079332e2e885d913ed0c961f180e30d461894192492f89ee24ba4a8c951059e4f22664c28319323952467c24b119d330e19e951491fb174447e46d38e0a330a1bdc37b0da5330e56085d315153306017803a882308342084caf805e36da656c53928fd0e261c48cac860f00bc183496b965e077a208c41112d52aa603d8aa884f708c413d458b8c62162a460c4f111811cde2e887368e0b175c3824bef84ae47145f789f50051249e16991de924b24944934c97870e1f4a645c3652911320ea50918498ff034409a4c778aaa32dc0474c678bc2053262bc45f108d01860308d6717d6508c6684c55819647d2626c3632afd3006074812e93f727ec6864bd799da2a7a492c5c90ba624924fdc5d50ba627ea511c5d30baa288a5e5c14914551c261f18c1501c6113421a80790e11085612b8214975b2b34564838f15a92e7e09a86a502612e265d78b9b071e2d4a5c2c9f511592de616690910cf2543a5a3c02f2a7d2cf67258dd8966314cc5af4b2f805e076a539cde3094d287629a95a892a300bcad5494791fa22ee2e98b848e031c045ba85db146d1c062ea85d314390ade15b870113b521de5c785d717c521b615195948e03174c38047798baa17444a845bb805e07f215bc5d70e01011e02389570bb626ba041c08310ee174c43640838bb6175445d40478baa174c4a3402f808e020c167802f0c7e07d49ee90691afa52cc08e90608107011c01782cd0c7e07d49ee830b03360d4c15687792999011e5398083008e0b3c15b40478b76011c01791cb1a3d21ce3548872965b132c67c441b965a0d7c20d4a73810600bc166953d0c7641b453991788107011c01791cb059a18ec0414b2da94e397463b4adf84ae4f22556c46907be13b4273945302d2455c2034a89a3be1022054d1df015129cea2394b294d74ebc35f817094af0ab4457439f887a36ca023c047073d2926274819d14552916318862f17810e7e1cf802f239629140f8932d1c25291631d82cd0616410429c91df0b8d28b65e5807b1cbd248e8f58ff4800b33646b4800491fb2f642eb8b88916f22dc71c48afa75e53ac27448ad8a722ab2455c00b026122a621a844c9127174443ac5d914ad0e4686083911fe921ce5ec85d5149119f633e88728723092c09b839088374b4c95f83bd08350f6e1ed83e30899212e27885dd04d1097612e8841866a2fbc1aa47c980f608023aec0a7230a513416047339d423ac41de8c2a8db323f40dc4109821230040888d748213042c0848c228da722ac3e488b08d6f1d7433446a98bb2174452646a5831e03ca33ecc830ba221d2329ce9106be3cf224dcc99272d0dfe9e2840884b319f45648acd15122b520eac0f30259074623484e8834336d41798e7281fb29cc535402f805e0744167950507a2068481281d509be416ca1b825906fe1a9435484db09361adc28492e71d020cdc3298165083203f235bc14508d20fac27646a9a0c21a961bf81d1005e0b3c26f943709a5194e28488c72542212a24dd473230a4eda1bfc1d1059e00bc15bd50507a214e416f425983a200bc167950507a20684973853920b6137c740902503aa50dc101823b047a08c412c838b08920b7c2698419056e51cc02d8445074603ec8eb837e888b01ec9df437f8a1204f424d85a319923f1c7848fed088a323216fc46727cd0ade19b81652685068601781d1059e541426f9437034209641a3803705bd0966830946709a5068601781d1059e54141e8905b0b5a0d1c15b833704b206840b4842924b50ade8a182ad277d068601781d1286e40940ea838b0b5a0d1c11d82cf2a0a0f4429c905b09be0cdc19a825902ca187421981a129ae31520e8c02f06fe0adc97381d1115912c69c08bac83a307446c6437f856e0dfc1b59077073d12be2ae855b1dd50e7e2dd8b8a86ff16ec5c582b70a721704224839f005e0d94257837f03a256ec66e437f86fe2892257c37f02f61a921cfc2b70a720bec1b2837f005e19241cf823d290600dc66e8840873f112409e86a485f716b49c542b7805e0adc1b582fb06c612bc1b18caf08050bee15b90d9005e10cc1cf85ef1b4617d42b890610542332c12395ad01860bea1cfc36f06d610cc2268363296e0dbc1b5839f20c2134cadd817e86ff075439342b7805e0adc1bf84b10b7632bc59f8a50896312bc1b4817f03a22cfc3378d54895f543c2c8437f856e)) (q (ReplayFast.packedGroup 6 0x197a368c2b5056227da367c5d113ad1b2e18d89e68cbf197c29f46c386362a1232fc31b199516ce268853708c21f4c82993f306ca4bba2c4c2cd01d9161618f831b10c915e6a1a831d10b212ec42945438a860c7c18d88868a87217418e8964827f00342a140ed81da0d44a5940ed861a0c2c09f80ec86ff0dfc22445438a761bea29fc5d10bb2255a264c5d110c5116e20f8c3a857b116c15e447f9ce2084460f42bd9bf20af4618445b842e081c10e8c3c87ff0b448e083490a722fbc15d865e81b318ec0fa90610b5a0c2404784e10b0a1274a7d80ec808b03641ff81c7050609f4022824b02c6471c8a840d98d961b3c85a869f22a2058c1258bf28197032c06c439b82ce09fa118c1f507365304524863b0c5252ca006c00d046200bc29d83d7863a4ce21cdc1f505af4f7c9ee83090a16295c3bd400d8a76003437182318462003401782d707360f5c23f85d10992116c18e8a8488b7116c317837d098a175c18e8a9103560f6c55a875f17ad0f6e2328cdd23c229d42788c1087370e6c11842d784620034017839b07ae14fc2e883db0a5214ec459888f11ae164c3ad862f098211c433e85790f060b5c4698465064a478436188a685af116416b43d78996117c23d941b0a7216cc1b188a924b90e6e0fa85ad1c4908c6118800d02fe0e6a16bd25325c20b5c38c87490a890e6e006802f07ae150c2e8839b09930c7455d439b863a2a141cd8aaa88b70c7456243d78a7614fc2e8846b11661d6c46b8b35119908c6006817f005e13241eb823108b608c401786d1005e00342c482310ba2131c18e81ab156a2aacaa39299292108c6017800d0b1214244638e1d0462174446b42318b2614a4006802f0e1a174444788cd0c760e3c25d8777058e0b5c8c1845d1db608c47e6470d8ba2234a368c31d0ba22aea2c4c53f0a870c742e88ac48a7f174446f44c9801a00bc1ed847f863a11b62e88a9e87b7174446243d7801a00bc1eb83da88b70c742e88a8487b7175c368831d0e090f5e23091e11442405c668417f8c7641842d681f50a6a16142f694b305a218a4a72843306c600bc269836b08fe032c0bf916710de4e3413b803714d601c4498439d92d621ba1cdc37d16690da6220858a860b2e6434a42c990ea40e206fc2d12381008e1f0950e801b174406f8023001a0b241be874d0e1d0b2606f802306d21d342e58bb081bf1744011800d005e037c1be8b6f16ba2d9c54285290c6a12d429f854308da08d639d87830d51037e06f8235004600341bb8369174e2e6c5a984bb08b61ce427b94ff0a3a4ea4496423586d200342e8830506fa1c32011c00d06ee037c017853b0c7e07d483085ad046a008c0ef83d6846b14dc2c4836b073a21dc2a9400d81be0e6c40583db046a1d342e884cf1c3614ec6f7802f0b962f7c5f3834d107a20ec5b885290c5e130400685450e961c6c23a84c901661d546c48670801b03a424180f505d20b5c00692531bee115462642358ba2037c1cd880b005e0b245b38bbf17ba2aec22b8635207614a42c98234859300bc1b4839b01be202c1ed87211bde12cc44985290b262a145ae8a3d0e1e0b1c16482d9165630243d34721805e0da41cd80df10160f6c3908892947b115c31a92528e4314a42e5862f0e422a145ae8457096a28f2390c52909822cd45558bc90e4215143a5871b27de132423a8455176e24d405983e323c24d2c8ab94868e432cd45e484c10c5e14a416b872124a60c945db4b35898218bc1c78b3389ee4122390c4c10c5e14a423882db05ae1c8423a92531bea1c4c22a8bb717924da459a90b524de47c2449cb6f178e37c426088758e261b947fc873b0d5313dc9f690c487b700bc44984cf1bde1744354887501d214ec2ec8ccb14a21c3429c86fd09820f6c0be8471148e0cf43c187749127174401785d90d52332c3868893147e1304294859308ae18d451ed039046b1c6438d87490469202e31d81f50b5a202c51bc5370b120dac1ce855306c621de029943c8a1b0d8c286480b8a7613760118d1e87af090c6418a3c8737037c1b4839b07ae17445d385cb176213743a6c4cf0a722f3437ec53927b255fc1b588a889bb2ebc5a9859317122e6c22d84bb09ee1bf439c83cd29fe10e459f892c88b72ebc317874d1ff22d4c5c48b9b09ba0ca486285dd0962330c59943d78ba20c121cdc0df06d217441cd40238b5a41840fa863b05a24f4c9ef834902464b6412293030eba008a1cdc5ad03ea18ec18285cb176214d42c48cad07c20d8c9c6913b08050c162ec8a36846b151416b868281bf0da406f85d10609072e26794d51c3608d411b8231050655ec0b5954a839310eca2b40df889214ec47e85d10bae2d241b48b7509822034405853b171600bc382838b01ea0ba46f988770a52164c31784710e4237d45be80e9099e37dc0068ed507ae14e41cd836b089900360e581c905ae494c22d800d01bd37d6260845709ee41aa6f9c63b03ea50342d6853516fa162431884f72b1537c65b78bc720762eba6f7c58f1c351cde1a3950a86d3295429d8a4b06d237b45c5853925821cdc16891c11cb61d0239bc4630a7637cc268863b0cee0b1c23d83650b82171c2ee824b0ba21cdc0df93a48333118c99d40dda3c2305406e91f114420664991436994aa0da26f6c4d120c10da629d8a248527118414987d306d2) (ReplayFast.packedGroup 6 0x8d216bcaa50636270211ac7790baa418a0bec4710c7605f407f85af0eee506432584b3046a0b5c50985d516cd0b5e16b8bdd149a2efc3188ba70a0613c40df86810b9e2f7a281c38f20920ddc2e7916f17bd0b5e3968a22846b18ec0be85af0c9612cc23894190eee03fc16b850316a62dbc5428b5d0ff6286c3fe84570c62176c11a83db0dca02d405f82d92072142e295876c8a0711c40be85af28320b5c31d864b09661ddc07f85030baa285a281c5e3143217548b78a11141e0ddc18242d788e205f407f85af0eee18ec325941905ae12cc2818baf178e32c411a8b7722dd140e259850b0caa28fc2ed85028cab18bc27b86ad1bea1e2439186550e7a4fb2285c72d0e01140e3968b7c85af18ec0be85af0c9612cc23894190eee03fc2e985d508820b5c28580dd8c6213dc2c5851d09b20cf439e8cb1144e1c8c298850301b9142e3968a1e89b314743dc939085af17242ea84411472147439d87390dca3fe49c88747148628cc9ab916e82fb21cc23882d7099e386ca068a15258203a400684d917562f8c260862f14a21bf4232817d0a162f4419e823709ea30ccaa544d9801a03a42208a510baa1bf452783a108ca05f43178a41067a1262215c42b0b410b5e23888c710e6285400688d309b20b5c3418be3178a2a3c5d586ad254e1aa63c487230e7a1aa2341c00d0baa28c45278aa314751376356878885af16b483081f505ae048c92644d9801a234c26e8ac1178a2a3c5d58bd1176e18c411a83db0d5a294439582d90f1213643418695079e1aaa26ec00d11a6110447084dd144923862ea8a4f14762904522858b0bc60d6c11648d389824d3a463c47109a22ca4512471b870e5052238c471118e16bc3bb88d30e3614cc2a783851451234e46988c691bf2a9418e88ca917322e418e8a8a8eef18ec2d492cd03ea32e238dc53129b2237a238c6f90baa11c22c2c6eb0ee6130418d877688e3161423845798e3615e246fc5af0a6228b48b748d38b5e386c46984d2816f23e42ea80b691a716bca4748c7801a231a466cab7063a2352463c67d063a27c42ea8ac09077130c26088b08ff3132c62a47d396da168c7b6820b1e211abe61b841f0b4611fe35781be88b711fc103821d1841107e22d841f18911d7e3148bca8e9332d42ea85c912a91c1631d849f06191b3e56183088d8b53146dc4675a98a384a32fc5390cbd19961668ee68cbf2b1c56f46158c7e52ca308c3eb11521a0209cc34109ea33e409c861488e3213418e8940827f11c409f454583ba35d229dc31b069911c618d847088ab115418d853a808b011418d875e8a770c7c43f4471863e221222ac855063a257209fc85b063a258a022c77712bd003631d800d0a7604fc02282cd20d241b449b917908aa11c4325901d24aa51945a185d10a1251ec5b381bf173a3ec2238d069126e18ec267811d17060dec19e8b4308e217445df8b67037e4d9c31886650e2511c62e88ba688ab04fc02282cd0c7611548bc893720d241b480e864b0166003429d85b128ca2d0c28485d127c211c41ed8b5d09824dda238c2cd16a62e6c5d085cb097611745d885731b1d1156022813f20d202cc31d800d023a2e0c1bd833d1686133c259893720da17449f094cd08aa11c41ed84730cea24d2238c92d0ff22e6a1fbc37b023a16c432543db8f4e0d6c52c437b859a0fdc5c142178fa626ca022c045001a1b3a0ccc31b14fd011631d813f06f6133c32581990cbe01142e8875b0d860c6c29d800d0b62163c07485cb069a1c142388a750682085c1ed81a303522fb459f890c87b71c141be84c10d8a1c6437287490e761514900861107b62ad2362c70506fa130436242178e0a1d6c1be84c1038e085c6ba890d03520d8437386e50d8b4fbc5eb861307b511c629a86c4808b14ec00685b10b1e03a42e8896d137636c44cf84c10b9611c44f082b70dce14d4022898f0d8b53542b991c4808b267c2608341008a1b143bdc0b3193501160e382db1aea23dc0d493cf00890dee0cc800d06f61b3e41d86ce86f70dec3bd86cb0ba222cc43a86c291670c6c555487590ea4d9a453c31b14f51dee3bd837a91270c6c53c487786362a4a1bdc00d06f6214c2e88db10592271a429c4b5098226521bdc00d06f520ee2e8880b86362aea3e9c31b152d1dee2e8875b86362a7a1bdc5d11375066609f92c1027e134429d8b2911fa18ec32f813f09a214ec00681990c9616c42d98537018a118c9f98b2903ba198c0e6825508f6376c1b280850ae632a46bf84490a120dec15e80a321a6509418d835b286624a21bdc13f0a7600342688b29056d04fe3e9813f059a519c3e9877b027e197c3ad863b09a610641bd47d38eb604fc3bd853b001a197c66082cd0c7657642d890912306477ca87844902f6174418f88b286f757645bc831f06f51dee00686cf0cbe04fc834800d0eb617443bd846701660b3431d899f137636c443184c108ea06ac372873b2122172ca4a920113c226bc47089ce8ef70b3431d80ed2bb2267c4dd8db1138e2de472394568eef0c7442b475f863e22023adc13f2a7a0b34834800d0a763b9c31d85b128aa03b23aac31f11151c8639089608e97014c03e4721863a216238dc31b28691c3e18f88828e1b218418e89688cbf197c29d86168df7284447d8a0f035229641cc80b30682416c505465f801a))) (q (q (ReplayFast.packedGroup 6 0xc6c36940d9967a0c6c99c40d7801a02d411a815708e2110416b84bb0c76035c2ac86bd01b216cc28184f70c62162c22b86ad28ae14742e4833d0f121ae439d873d0e721a5437287230bf617fc40d8491091e49dc06a83ab0d1e0c2418681e1058e0b44330852d038608ac295898c81b3003405a823502ae11c422082d70976036428193b90c62162c5d986ad0ba6172428e87890e761cf42f286e50e561c8c40d849124ee1a2438183d526fa03e64e5831b155d036600680b50c76035c0ab86bd046a0374268864b16520774231844902fe4f348e881cd0cc611ec163824b1bb60d9404285dd0ae630dc4c689bd2749035e35e82d702ae08d42d8864b09a21172069c103240102d606e887701a6037405a80d701d2133ca068e1b01b2072c07c81af036205b437e957f27b20dac218807d0d8e4c1489481f102ce5214196827e82db0aa436640f9aa9608fc11e823708ce09f483a94850dfa0cb206cd2c1099e0364a458193037200cc068867081af003454185d31171034e06e80b5165a034c267940d1c361d3407c8055039636246c5827b2a9608ec06b9485167e0f6422840f981b2247464c93972916064c72a8d6881b303a4068812e81a7190400680d300aa35f49929397112a102a069c8cd118620ec069926d01b203e2081d0572491036642481b7119a2a0c06c8d73020616b44b38d811056181c6bd4103950623642f1862f1b0608b408188d081b317fc30586091b0635ec6c084290b5a0d1c22840b581ba21dc05a800d01b208c405a8b7b001a02d44a380d9016a05b42d69061096607d20b6c4f7001a02d40bf816d01b20c0c5b48b4f096a13620b6c0d9016a00340b6823197b22f145b58b8d185a07245d5416d81b202d4006816d0b5a41842598b7b001a251c0fac631001a13dc0bf858b0a3a0cf439e93d309c21c8c6b195d682ff0e7c21f8b4482db251c22e8b7a81b302d406c8ded09a2292c006829302da2dec5e2416d889205b45ec8b6b17c62f440bec4bb02f905b60b688bb0ba612ec5a2416d8a1234840b68fdf073e2da20b6c5091a424e447ef8789073e1cfc5a2931f16c502fe22b80be816b036406e800d016a2f645e28b6b14aa07d40bf8baa816b08c406e80d9001a29540fa80b517722e5c5ac8bc10982110426c84f11a4217245e191e107c609a431294870852113205ac0dd0462036452a81f500aa154c07a8203001a0ba405a8ab716c62e8c5ea84b708ae16542f1838f017e2cdc1ff85ef1f9619247e840bf871e178c2ca8631240a0d043c187850db61c8c3a786bb22a2124c87d816c816b037411880d914aa07d41f7800d0c620c0c54087f70fea2da45a785e3289212d422b83db060a1e0c05a80bf05b2142a181c4f7001a0374469844109b20c0c1ff8d428607110427b84d90b160d0459c4231801a03741eb81f5060608c20fac63b03ea16b451b4303801a037418186e908ba17245e1430386062ee45cb8aa512662d645e084c1017a110436e84d9026e13c43858d208607117455b8b6312722e8c5ea80bd096e115c2ca85e3071e11cc38c87130ea20c0c9658d210a4e1c2222ec45d169e4b141ed445d89ee110446984d9175224ec96f8abc87af295406c423197b22f145d58b6b02ff1ddc5f140f987ae1b8a06cc0dd10ee003407c88cd150622e421f800d119a237c25e8a8309ee162c26c833d01b103e600680dd0e42233446f84bd150601542a984f7046223640bf94490bc6230c3c1878908ae1b94356946f08e603e44584231801a233446f84bd0c7607d42d6823126321174468417f9652003446c800d11be233427b8a8301ba1c8402a817f09b2068c21c817508f22ff2390c72101ba21de2d794f48e43003446688df109212f40bfc00d11be18c446684f715061fb428f833d0e723fe4a2480d991b205fc06c44bd897612f4458470f8e420c6c387475581a2326a386c70d06361d523fec9c713be267c8838fcf139d1fee41c836b06da139a3a4c36b19e21d223bcc53100511d6e1f192ee8e930d8c20146878d0e1d9a3a3c0bd239e33e2368c3a31f8d1aa631787ec86eb0dd4a4f452b8d5a1e24194417da9221c9435440dd82fa037429586838d86267a0ccc199133114ae0be80dd0a560c6c2ea89e48a5717544a24471927e266a06ec17d01ba11c440589d688e30374238817d0a561d1c15f87790caa133c07481d90a6615541bb86830e921d6c18d84c113ee1b4455a84f51722173c7b383cf11520d323a4c3771376273c2608b910e920f3c1b188a9095119563dc87870eb60c6c459865515891e1e4e389bb13be1dde26086548e8f00340ab452b81ba05f4238800d09a20afc0ab8779192e4b040df85090a5622cc18d84bb0da23d9a295c9c713be12ec1c78fc710d61d220abd371158103760be80dd0baa055a11ad45d156d037611a817d08e218ec3bb80dd099e03a40ec864b0a6616a42aa86830a5613042ea87868a5711042ea8747063627cc29589ec8e8f253429589528d0718ec23292328a5713d426c40dd8eee08d4220817d0ef21ee42ea86830e8e0c6c4f980dd0a551ee626084bb10ee26c23bcc5a903b24ada3bbc235088205f415f84710c76134432585a92582325c28485d50d0612ec3a3831b056a012c7b3474792a61aae27b84d88d0727ac18d894a8a5728e426c4503a6a62a6211ac00d02fa) (ReplayFast.packedGroup 6 0x45a2016c54d196e376c072829f195200b2072c27d054a3634016c02d06a5012e06b80f501ba02e40028151016a099431d804b280e31dc2a4814d0c92071c09a8133037a039487f827304f2055c3b78171089206d45f441c7a1e6002c367817483870d7c62941bd816a02e406b8005280e03740de863b026a04cc0728157263a05620dec0b901ba001431d80b501ae04d409980e502ae112407a800d195607eca4c830100f6460c5af91df0a2204f40cc8b6d0b461c5c64a8fdd1fce0fc433592a882af0154a878aad02e206f48ef414d98ee1524a03863b01ea054413281af2c2a19240a68309263a49cc0ab844902b243fc13c86c50af606d63fd813d03322db40bf86cb01b105fe64887711aad0566224815901b231044538893096a06620acc449104602fc0ac8787027a21ac4d641599322174c4cf415780aa129446d414d995648f40fd9499208601ec92b827f07464e5c28881670bfa04f40e885a316da3f9c6d48fb91fda11bc360404b817218ec06b80dd000a02d41bb85470a9a0d8c65b8ddb26560c2498e93db070a1124025864906ca053406c82bd08b630dc87f851b23ce0664a3d8c6700d9053631d8449196e0c24072932b263a4d0c87f91e71b7a525c51585090d5e08c209cc99d1326265407cc5e30609012e22480e527b632dc0d881210096036415e90ff0586088403d94c5050214445a8816709d2107c0df81c50b46177c0a640d981b2085c0cc84b7137d03663dc88531325012e0d893db196e036441182c3044201ec140851102ce13a420f831b0095036605f80690ba603642f189aa817f03d417482170332274c4c589bf13ae02fc4b240d980d2174c4d083051345035e05c863b01ae4b345c0838709a5035e05a85430df218ec38780b90e1a035c32584b309ee51243c4873f263e11541c484d281af02d438686f90172072c1c3864923a902e606b8005016a037400682350d7a11c482a84cf0a0603641c580b908922fea06cc54501b1035e00280b501ba003411a86bd05ae11c4525850301ae02e41bc81c881af115c11a847102ae110425d86bd00aa13dca2b851d06ee1cec5fe86e506fe11cc0d880b32bb902e64d4831b1515024600594a1290901b629d89d480d319543414005838602d400280e900d24b043aa4069800a133c0e1400581ae001431f8b810122035c002852f0c7e070c05a84b3259a16a4aaf83771972071c005859f089247dc06890912b8a4fcc163830125de0d8c09685092726068c2ee8069017206fc1ba86c3027101a6284821703320dd40368069009502e628484490172149439d87390dca3fe430d8b930cae1a541ba88a7130d02e621f84412876086c0ac86c10e8e246a048c0d703ea070a002c1c301ae02d40fa800501a2018607484cf19350136026835f06b63d02026ce8506b23a52002c22b089218ec06e80b501ae070c0fa8061049a192c134804d263a0b4419e834923060c3c06a80b921e606d456192ff04fe0a0c517921b0a9240342f78b5f1442477c04887d3000a0c6c9aa8905120612dc5e94005800a33841d38cda812317bc224817f01f200146708cdb01220e9c5b68e6a8173037405a80d70456018431d824d0c9609a402682d1061e460c98e8349038602e422481f501ea003409e823b0a9203445af813523be142412f85a31932447c2f78b6d192a3ee47ee8fe700fe0fc4954423b98fe1dac664404d838602d406b824d03ea034464d80dd01ae02d40e181f5045618ec12680610c9609a4068844901ca466413d90f3036a0a4c806900f144252849958a2b009a08ec74442938e4e36f213dc135233203943b5891d19321afc1d1932b027a28ac0cc81390d96208a09cc8e7130a264c09c899684d348f40fd904300e63282126c061285e035a0bfc8e911d6239c1bc817e847708ec0364061845618ec06e80b501ae070c0fa80d100c2192c2a68ddb026a1dac12640618c7600b405a80d7038607d4068826900c204b437b803880c3070c03080e50c76035c3af8b3082ff23a447588e711da07244784061a332070c09180b504d212cc06b81f504560344224863b2b8e01840bf892504f656bc02c807303f61abc2a68c5a84f717cc637417f8bde0d8c118406186ce0d9406b85332332037405a81c303ea08ac06883770c7632ac72f867723ce457403a82c721fe016403081c70a9a316c0bf821711e201a44b2417f809a05fa030c4490d5e0182118c9ad0ff9018607a82e90a62397c8ae807b00ea0b0c03088f104623a22030cbeb0cd60182134c91d024207ec653422b816a035c0e1822b0c921cb211dc231063624142798906846323b427988ee84570e140fa80d1193636ac07281350372029404b840a82ff05fc74441f588c6134442341c3816a1be40e180b501ae0786966838503e1070e05a870d0a861be40e18585039607840f8c5d308a9078605a813f8df202d437584410e1a136427884f5027e11940e6c3df09cd072e2a185850dd61104355870e838702d438686f90dd6150c22087f90e1e15e4355417f89ea24ba081cb5d2afa2d9a07cce4713262654abe899881af02d400680d70c8208d435e80e9099e4b042818471098203e423288912afe4c14282850705a2052489480d907c6040a07cc00d01f21af40ab823508e2110426780e90ef613d482c924882db02f41ed4103856e)) (q (ReplayFast.packedGroup 6 0x86e0fd800506260c6c4b885af043507ee0fd85d1150107ee0028a5b062a256c2ea89e50de21d1205cc005017207940fd821b8ba22b8a0fdc0b904360014570802f12e207946f381d70886376c2248ad92abe16ec0fd421b800a02e46d742178baa27e205cc31503ca02e401785d50ba625146f3899081730c5401780b8842b031ca5a933a83f710fc61b41f78c6e2e020f2c00503c907d62678c0083cb079457341f18d16129a0f4c531042a1c9a0f2c1e506262a120f2c02f133e001418a8ae683c300141a741d1ab2a0a8c50e41cb839629ec002831315b9072e002802f132a0c5456e415582aa4e4a0e4c485091a385a0e3ce091dae0f1c1d68c34838b21e418a884e837b291c15889ce836b2584189897683673bfc2438dc6833303d401d417f895a12a4232902c82e724f40d48bd881b303641d483c3184d05668f6862701c5055e30c88cf072905368978aa904b5006e22b84f7096a1a54182946f0f061e24372873f1036147c00d86ed0ecd04fe197814e81d301dc074413983665342081c77d072d03a603882c281cb317c1d68c60812302444a582b3138d03766278f2d07563caa06cce9d076e309206bc3c9075e317a05fc841053e46f2054c1bb00ee02a205cc99b0ba2267a05ad4cf066d02a605182c281374c949cb4091856a3732034c23d050501160ba8173031a5562006c435223900160228005059a5194002800d193e0112030d1cd21a609fa006c045000a2d1c0228641000a0b34017800d20d245e4030864b0076132c8488fa500d20c3c066849f093a2cbc0bd83732a1e1122034c641005e0b34325909106a207ec382807300f60dbc228817a80c3001401785b08097170c5284045800a0114025863f059a4244966404b800a012c030804501222d0c8bc8537018e02cc836863f059a00bc006806901364f74185811d15864e74325901106ce0db42c693c30cbe0d2497e8d3b0a2602a204dc00d00960114002806101222d0c8bc8537018e02cc836863f059a07dc005809b2306407433c938b015205ec2248fd508521d2c20440a992422d3c5ac8bf916c5026e8bc906d018e18fc2b98d8f01364f2c80e867904ee02d204dc5731b1e45e40fb82cd005e026c808836706e236740548279016b10245c540a98a1200345ca92731a423a2204dc577001607dc00680c720da18fc017811d024e2e5419e94a106a60b0c7ea901d083624845a78b5905ba2d8a048c6170009012e002804b22f20b3402290690c2a002c31f802f07a602cca9e800d00d2134c325857721222de42698449027a0c7c703404b80960182036c7071d6a3b0c3028e8a809701143328004808b0014017804b20da0112025c005009601b4047c1d722f101b6025800500c200bc31d806d059a03b415f917906f62cc406a811d24e62b0c284864b0a9a460c8ef80a9011e04f42d18e89067a1c0408185d50df6288a047c09b089101b631d82cd005e24dc0764069938227441ed89b480c341a4002404b800a012c31d802f07ee41a2025c02f008b18ec2c4402da1e600e40508385081500160168641017202d4002864b099e1be40f080b5000a00b4320864b099e1be403481f0800b00b405c8641000a02d42d48045099e03a41fe8061295a0b445e7836b06c61554025912702ca552c0488db2809703a4a5695391a7e40b40d78db2808b02e42d4802d0e3602d402585430dd601140348455089219245fd4069816a150c01680b90e36161409f404d885a143a025c0b9000a00b438d80dd016a153437c81f11b8635f2016c0b9005a14bc31f80d701ba001405a955f259a16a45c08cb903ee002c3969261212247dc168830105fa0d8c9c9804d00960b0c13c92708097571c22482e9009606641ba81bf08fe01a42ce89c909fa26fa034c37510d2062c036404d9916514c5b2404b8892571c02581bf06ea1a0a025c2d1089203d4034804b04ee356ca6d804c80db3f947088c891fae3d8c7c68fbd00860a2c32d404b80d211240a8876f29f62fa4025806d0b4618247b0406d86ea16744de4069888210fca1d831b132100b605c802d285a00b405c80b523ee023c034829f0586528429993f280d3023c03680b5017200b406b872d0c76192c268837723ee11242598dfd293a152c9f994a120ce00e46458c5b017e01a409c89bd06e9023e03680dd016a02e401680d70e5a18ec32584d1096600141858a7d011e0c2498e9543032a49840918121023a322c0ba88a904f2316c05f89ad00d101b606e80b5017200b406b872d0c76192c2688377089212cc6fe80f5000a0544655923d03f60d44a4c8cb72472002c848807700f64fd418085111916053c06c8199017e01b440593830b3a2ef206cc44900d2079402580d9038a07a206cc5950b2e04e2025ce111e6a39a42508f8c805b012c06b80f501ba02e40028151016a099431d8649005a036414f90ff058645dc97f80750362013ca508a21074622f48eb813d16da06642d1817f1fce146c76040d981ae18ec05a804b01ba02e40028649005a52c42a480d921e6585401c827f2c4605c206cc0b50c76035c06e80b9000a0d44a588d8d280e039409a813302ae0bfc2248b5f23be460c09e80d9117a44848f340d98b4614242f78b6d0fa603647f640e59b1a0d4431d80e504ee47341688331061e49cc0b940e5a80e495c13f8159292e) (q (ReplayFast.packedGroup 6 0x3c8a057c18f0153028c0dc40499b2e394c05680111a6a38b43424025804a007401a8013015202046cb810b009102a600e82e305ce009402b801312de084411488231b0e3c2c051810b0466017c5cf82bf03ae18f42d84049803a0544012805705aa00d4009896f1dde365c0088087031e03ac0548f430efe19a484280c1015a394ca4b8d3504e20122054c01d006a015c4b782e702a2482c79180af015234d2057c2e704f20afa054c26d0091021e24a813110a1007602b8035002600744b78eef0232318c0439131015e04147a180a9017d021e02b801d12de00d408c8c6300263a5c08880bf018621449a180870929046600e80350026196424a819910a2030c05fc0350026015c00e896f017e318c83f86591d2e1254080c8e5035225ea05fc0350026015c00e896f1dde02fc7a180af268502fe02b801d12de02cc01a8013055e02fc0d19131231e12546f48e5311ca423c1b085750dce19b434d871f02c502fe01a801300ae00744b78eef05aa3a5c05f8d3501d20afc0a482652486012205fd0cd28023b3c13281eb157d02be04582892262463c6f491251ca502a606180a8810f03a4075407f9dde082c7a1401d806a004c03f90cf063e015c01a801301020d6c02f80bf2262030c1ad80bf2a5e007448e9176803b0d6c05f80a3003a081c1088c3918364334119808717ed00761ad80bf01460c5418f8f05188e38c46e5808d003a00fc0c1908f212a08cc85f8f0c810f060c01f8315063e0a541088c91181e321420a80af010e19fa05fce77042230aa040ceef0422318a02bc035237a409402b8273057d015e82d8035261e0b3c00980571e863b941778295017e4d0c1a2907f2262534c0c68c591bba040435a80812136349a05fc0350026416c03fc82320fe4d0a02bc0350026015c03f905b06b24d0c1af8eef20fe44c404b820b0512318c24a8de9020a34d4891871f0312199c4bd908d0d5207b202bc035261e416c167934329a64cda01ac01328e60d3c02b9025017e00d401c8822806b0d3c02b82cf006a51cc0c2819b01e6409426f827b08ca4fdc2f882ad054a02fc08c81391ed504660c285f1055a00d41a7805720b604640e0834f00ae0b3c01a8185033603cc26f827b08ca4fdc2f882ad054a04e67058138830b0d3c02b82cf030a210401a84df28e600e448e81328387197c59e4185806a51cc2229267280504e61549106806b51cc1a78057204a02fc82d82cf088a004c01a81392282044c4118851030a07dc264885e830b218c8a188610bc63c341798e18817f094405f405992d20c4c4bf405780ae51cc01c40578386061414f82a500ae09f40ee80590046247202cc185053e015c15281c304fa077413f82ad2a4a07dc009882328e6111402c844f038e4e2400d82a91c8e3f8a0e1c013030a0a7c4119361054a01dca39844526da105c02b827d169a153400d845103861cca02bc18500260a7c41182a5055a382c1a7947303b20f440ff805704d5071e0d18013030a0a7c41189590c660d3c19e89650fda13c427a91d712c507061af8ebc830b0d542f8819102660b32009d0792192071c151818503820b548de896f1d9e528c13e8943062e4d0c42680132906318c47190bb20fe07e41728e2d00ee46520e0c1852192071c15181c1294609f40ff41c1830a43240e382a3038243cc13e826b03ff25041898942838343240fc81fd00e601ec80f8577003611441ac8c8e830b071c0fc81fd001601cc03d901f03ee15dc00d8451030a25bc65781dc8027004c79181c11e86528c35b95ec838f43240ff80250446087411481c71ed23b342a681f920f207f40ee807300f63d0c2bb8caf1592114464741ff83fe00e4b0a9473268507fe62c907906b2318a0e3c0250446087411481c71ed207f42bb919f0035071e98681ff053a3b842bb9177038e006a166c113038b4af40e242c7800a2be41898315152e00bc4d940179182005ca2042c39e0e3fa42b28fc28553178c2f089dc85270cc4a5d428f96ae1422076c63b059a41b45a1867708ca03b2146c05524c63054313861f2121078e0a2825703c50a2e189895e85030a041508d0c85034e8492b427b81ce566a011c0230d92495c0e98ab9167d008e140827b146a008c02a8385094a543c8ef83332766053a140c6430e59008e1c2802284f709ec1c28bfc84f71cb41c2950f084616bc9cb8dd11b85078e0f1932684d3095c3bc425f8f2a53f2126c85f000a0c5c4be422593b627444e0824d0f121cfc4e089d104be0894479425f8f121cfc27b825f29fd08964ed89d1138213dc11289a9263e097e25d899a844b27444e084f7133612ec11289b513b6110412687890e7e158c291885f034656d2126cd650d2a4314194824d13b108964cd82250d5a27643c48d6513b5089627b82250e263fe434a90c5065209362ee833d2a2a2632112c05508ae12d440d903901660ddc41892632a1e068c4e583cf044908ee0028899062a216210fc5ef05563fcc01441fb805e5852072c18503f6039205fc2cf017d040e081821e846b13dc94f869484630c4c447422b8ba2223a110c4b9096a221a10dca9f0b2a29e210bc28f051907ee1e383b51ef9072e26a8508817322a4273401b83ca02e40fd821b000a2464189831b12e22b842e88ae301fe072c00d8ae50112085a00dc5e30ba62b8c00d948f15b5) (ReplayFast.packedGroup 6 0xb943f84301809e14e42e085c726461a02172c16702d200fc02091e30dbe1b8439f878b06520b942e9881d04e2466c40984f10ad21a743cb81f50fc50b96027805505de1ffc29c85a704aa171a06fc055007e010c02080df01c608a40e8c5d30fca07444004229807e010c02087f1104e07463b091e282f700fc02090b502f6478c3f4417b8e5200fc02191d281c7200c2e9882e81bf00a4180853901c500a602a802905fd03762e9803f104e1f8ca35881c80534ba4340817b005209dc3b7816702d2015406f92e9023200fc06e87eb104208a440c4119832a0dac31c92c723bd03760ca836b04ee4ba40208119034e18dcaca83650bd617b4a1581d1025e03720e8c6491ae2002c09680dc823318bc01f804105ca175c27b832b0fc9037e02a8169009e050408c874106ca5694a1580df03a2175c2e8880c83a300fc3ef880f117e20820bdc02904ee1dbc02a816280530c04014804f0282095c97281190a7219d2014c3010606481c1b2853907d60f9c1b8836b029e00a413a861d03a205ec18286430c7654d2182c02f06e219dc00282d282f743cc2d8817b0035074631b82fb03a100a603b827d1c1600a40748637060e16b46b8430386ca1c9a180c05505ff0bbc17ec5d30b9a20f2177c80d05d3172440442a9855220ba06ec419226a134c06e85a31e6d0b9640c85d110390b7606b803485af1ef4166c63306550ade3eb83150f650abe3ee83190f6d0aa62e4882c853f00143ce428984ae1a8c0ac8d2d0b8909ee54d802f136d035e18b831d01ae00144ac80f5017e16bc0ae82798ba2299a06bc203000a03d406b427380aa0dfc5fe4271a82a4154002845f0c72132c1b1917084db029c1bf4095a03200dc04a817484d701cc8714177803612fc0bb42658ba6175c590414b88ca052a128c2f105e63dfc1fa8efe849b1f241d1424b89760da205eca67017a244a11dcc0f191a123463c4233800a2bd2118c8f5035227520b2c197063e0c5445240cd82ca0332108cc29042239d2115c45f22e108a61a0944a83a300140e8422389ee18c41a081a90fda088625d801a840f12ec103421da7062f6a105c313017d071e01781548387131c26282c682ab065c0aa85d110bd05560aa86490385055639681548387065c0e3885903ee218400d81c310ae2a8c42e41c790ba006c0e18857098207dc00d84410c72218426c84f109ea216c23281f08387070c42e81c70036065c10388610a5e16a4a7b85d310a9081e22086aa838f006c42e84bb038721643b1815590aa174c0cb40d981b205520cbc0c7032e25b2063c0051306081c0e380c7131e0b3c10589db038614fa105c9d7018e263c82889bb059e071c47b81a9000a260c29982df0439031e4eb81c711ee0794191820b0166031c4dd8221045226bc6f38223196908a62608ca506f24aaa111cde70b2108860f289d70982071c47b81a9000a260c4ed837d08ea0adc59e87130e3a42d4350839120e2273a105c32313ae071c0f2800513060b9c1718629042a26ec260820b0442276c1be8b3d0eb6333c4e7824b12464b82110c2d51fee255c5b08cb2838f00144c181c701920b8c18b862927b6218a105c9af0bb6255c0eb82b6838f00144c181c710c641744c7833f018607944eb89bb0982082c0d18011099e08761c989c6841705bc0ba90f3292e569c2678f32840f0c5c43141fb800a4d820f6c123007507ae002940e832f00149c4413f832e04fa013c5eb004d07662338c70838f0c5c002898282af0d040ab41c586862c620e0cabb0382174455b85c9069a1bc40c241c1957617544f74185830600144bd831312c9060e0028315063629920b1c8fd128d057e002816302be262a0b1c02f14e20c4c568415f862a2b420aacead1d4a0eac617410f8bc208d201ac88f02be00d40aa84cb111e043c0c1415582aa223c43e8441110d0556441888f045622240aa888702c6222a0c1c5d11111058ea1a86aa82bf174c43f4035806a21fc2e9888e806b057c3b980350456222201ac87d111e058c01a9481030500d60b18881111e21ec0c280231086221c22081c1006a22120e0ccf909ea47620c2c88f0307175443241638e8a223a0afc8811106088448f8887111e08ac444887d088213644458155911e21f40af887f110e10eca1a8883046a17742f081550699057e29785a910fa220ca7b854f11020ddc4438a77111d035e18f93608183133406540bf817e035c0af80c1005e0c7c126415f817e001418e831f0ba205764c1802f14d904e6002831f12e904664fa952082172984017897681af02fc002872d063a035c52e85d314d9035e05f831f0e5a0014017844319e50306002831d14cd02fe00280bf113e229400285d50b92219c45184430de202b205fc0050b0102de0ef8248815f08ec0178882815b00140e2408790d2035c7be83b718c1020611888a480ff1374a0240578a622b1a024c4391bad00d601a87891096001443c403588ca478427891f1026e221c1f1873f006a012402b84390ee6147202bc3e3290e1642024c73f0d3e221c48488430a42242c0af40358d3e11948f88137110e051c1928843016e0572012c00515f5004601a80131dde0044040807f040e403c767401183f6007401a8d9700263bbc02b82d518c60094008810b010e466472980ad009202bc7a1877f0cd24fa417382770cba))))) (q (q (q (ReplayFast.packedGroup 6 0x38f401f80410c923904300800503a20d3c71a4007807e010471f85e9000210bc1b992071c7600a400395730bea145471a82a11c7a074471986490c1a3902014c5e9007e010400486970a3214547198e1f1c7a025c324806b1c8238d430681d080131f1c2ea882e800f1f1c2e7882c8003037401480bb17fe00f402180411a2a01840008d312942159a000c043017600f4014800101be353a000c05d0002018401480bb17fe0134021803d1a96001c138814f29b62dcc67a8d470a32013a003c029007a010c05d806117fe328c6988001032a33140268d4b03c612346a083631a7a483c00392cd1a41001e01e804300823454004800700c601942ac857f0ae234246a682f90a8207bc67f86b3211a482c2ba86671a46036c8d280f506ba2fd488d8cf480bb010c05d803d005200040308bff032a33140268d4b00823454203950f29c234c40768d4f054e45f402e81e306c612346a0405d8c6e1564021803d198a017403384831b2a34242bf92c7212103b60148043007a02ec03080411a2a538469880df809a05c206ec00100c200a405d93ad17fd02ee0268061000200a405d80dd0bd200f40208ca31a22010401e85e9032a32ec68c836b02321e0424681e281bb00a42f4806101ba435413f40dd8052013410640bb80c20004a8680bb239a053c0268029007e00f49e340bb80c254349d992e7009a0184000802906d602ec0ca94bd0232037411381590451037601e8d371a5e32fc246881709ea205205dc04d00c200a401f803d19c6339432781e119ad01360148a8d00020184014804d029e2ffa030c0010052018405d80df009a037206fc0bb00e2037a06ec0290002018405d803f007a010406e8cd319c6094c30e8ce5000a0d543278cd681bb00a400080610176037403980df86ca09ca06ec0290002018459f80bb007a0feca9890990d2609b492b861d06660dac1b983710b4a477c9f980f30c6e190c32281a71fe633a441f855f26da055205dc043007a01042038d1517fe15bc12982931a7634c46a7900702e101860028029007a010c05d80411a2a095c5ff82931a62050400080610a1e0aa421382ef1a8e10fc1a187e280c302ec021803d0052352c0208d1504ae2ffc1498d310282018482e8001037603742678d490c9e353c21485ef1a8e503428a818481bb000407181be8177000405d825715660dcc1f6837100f203b205dc001005217a40a0800501be02ec55985a501b9037e09f844504ed018603080de84ef0fb48ef8a2f0c7651c2106c03d0082346c68c864f1a2102ee05d8a2f117a095ca8a91bf0bd210bc0a086c703b9037e01480df29d200a401e804317fe010468a83311a62050412b80010375037e03080de837700f402180411a2a368c2878d4f02e3193c6a540df80522ffc021803d000217e467a80411a2a0cc41ad8d3080c30004014806100f210b406f837306e203b62d293f301bb000406e82ee81bf14e454e406180ba018c032803d00820fb41b880bb145e095c29c93f3261a40cc2f48bf1297e340c8918cba800300a401f803d008200040a28bff02e2334c12980ed264a01840a2803f008200f4669825323ae05c48fd80df266503b61f2916a81bf0514a9d8639080211943158505059e45ac067406184e2037a000c029000256cc000802904ee0a040a18061037600bc021803d00820f8c0768d75080e345469882a32416400c4b78d091a4608345fa428187be2ffa0ddc281028601841ef8043007a34c40dd8d4e84ef0004014827702860b440118043007a01041f1828d080e3454153842922fa55041ab807d1afa0a0c3408a21281a0772168c00100460b9401482d085cb20cc2e8883c85a30a0401182770286018401e82d11a7217846ae42d18b92074213bc03f007a01045ff8cd307c61874a708ce519ae06ee327864d037617840e841bb807e010419587ee800300a401f803d0082000466994e119ae07442e982e8800300a4021803d0082050c0dd8d15239a34c400082ef0ba607461a087f08003010c0dd8029007a050c0208d15239a34c41ad8cf5231e07440008276844f0d040af41bba5d209dc17f400189c600f402180410052345412a85a707d2120c0a180012bba32f40dd8b872ab2348c6a38bf5054a34f429c88ad11520d8c2ac8d41235e10441138d090ae63532152c3bd003509de0e884652a6d07460e88a210d01078e1a087e683a314e40a18b850c21037e0b892f10326378a027c03f0086010440f815f058e4e8c8f140298052015406f81e3009e05642e9880282b300fc021804103a1013e01480df03c6013c02a8159055247b416882cf04eb1f740f2c3130381056601f804101c647b40ac82570c4e481c7058e3b067237648108e1f0a3238fa0f1c03f008620bc413822923a613d439787890d3a1f8c168928d067647b419e82771ac21dd4aaf81a681bf00a402a80df05ca078c40681e5087609d419e834306821f8c94687f084eb0154172804f007e010c0208e631c763944152827523ae10b40cf807c84eb0bf4a75868083c7015401f804103c609d41808e3b1ca20a9423488ae8603110421f87f284eb015413a843f05d30d043f24275807e010471d827506b23922172d20716e65322076c02f01d9078e0f180e38ba60ba206fc05501c500a601480df02860c0415481430602051402a82ef0ba6) (ReplayFast.packedGroup 6 0xad42ea860f13c61da4011873f1b4a240202ec59f000a01745308de71b59017602e800514d2379c2ea8a0480bb001410381c11bce1754501405b9dbe0b6c6d3405789ea13f4582404d862a00140268b110ba22c52027c5d51401013618a80050636298c58a80050baa28042e98de715d90126002897880872ad4020c00527d500fe159936e807b125c077402b8146443a014c5ef22860ab41348b5a804318cc99e400783a607a2000c0070002008400287bc8043000400380210f7600bc18a87ac8043001c000800506261ef2000c5d5000200bc3ea800506261f8a004c02f01ad00060008009004206a43db40218012008415981968043001400487b1000200fc01e804106261ebc1a1821306c21ecc373905b0d3602cc0ad4009800a175418a87e28003000401580010011001e01080070052010c16380050fba0c4c0e08317042a1e4a021c81f007e010c01e846b2376013c39886a12392058434881c0805300043d18021800e000401487a100420a7a014c007005200fc0218de50d321ca48e987d1062600143ed4029805e001c000803f0086379434c872902f6474c3da8029011e20844a885cb104900a618a87da80130c4c14f40078012001c01f80410052379434c90b523c60124026880d0bae1fc402b8834809b012401f8041001200a46f28699216a478c00383250fe1012601f8041001200a46f28699216a478c00380010ba6174402483250fd614c42cf870880931f9402b88048053001c0008029064a015c3cf85d70f4900ae3cd802f0f32001418a879c805300043d585d30d1a1e7a004c00700120c9402b88030bae20a2004c15f000e000401f803d0082478c36f869f105e00243d191c90ba60b1c6858802801300fc02091e30dc21e2c90281a7038200642e88828800f001c0718007001220f200cc1d72abd00262e6880c800f11a40e684f10002001c3d5882f107a374c0d486a10b961d0c41a80490a41001e2e487a9105a379434c8ff90d3a00143f04001800a001c0048029000a001c0008275004200643de402186860082014c7db06261f42010c03f0086474c86394fc800f001400382cf05c6001c010814120ba0b3c017800900020f44a69952d009a016c01581ab0051016e021803d23be33d2026c02f008600f40209023005600a40d58ceb19f633d419885bd19de193c67e402b805e1f7418a87b68043001c82e82cf005e00041e8803f008600f498794d128e600a40108e29199a0f8402d40298f220c543c6402183560aba004c00700020f440a380090f82174c3e540098baa176c4064007800a001c0008043007a01041a780090f7e1f5c1a18f1f1a621fc41598f3f05360262004c001000e0d3c01f80430082478c1a086e11e3e1e2c01086b100320022010c03f0082478c370878b0dbe1cbc02184f100421f748e983290fb6466c3ec402189e200fc02091e30dc21e2c36f872f008600843e391d3280a1f148cd87c2804317542e785d904b620f45548834800f001400384f1000200fc0208009004200bc15b832b0c660062010c005000e13c401f804100421f3c16687cc8043000400384f1000a002418980198baa1f8a004c03f00820b5c3df4007808200640038009000a0d3c3eb83431e490026003804100320d040f08f24800f000400480190042001c01e8041000a0d3c6888167240e39ec28c8f2080430d0c00283410fad00660008261000e000400c80210b7e1a5c0b393b11d11008600082b90032013400393b1007a34dc6ac8d5103a21814a618d288033000400380191faa16fc15c8449182a053a00cc0190052000400394c3000200249d8803d0056017428c80210c0a18043248d2a8043002401e802103a2133c677936b04b5017601e802b0a2a349c69a860503a100ae01e864f1a65006601485bf00020ae4003816902ce481c0048697003200ac02e816702d2525c09794f3182a065202ec4cf0c920192015c16702d24cb402e80610c9200ac032c06d0041017628a8d7b1d0a01740868c29041e53ca030ceb1284e181411481d10286473474b40198b7e0ae434b932d0a32145c00c802100c2530403294271b42383407b805c80cb192432282910bc6069a030c0610c921914148836b034e0b0c031c5950035018609780051e65006628b851900c2133c0fa834f0031018628b85190056509c6d0805d020e44d4642405d8f1e0acc3cb402b8c9244d4a3c8c5b048e069c2f18196805316fc00082b9000e00240158167240e1a5c014851906be3d92014c029045207440a191cd1d3500ae003802b0c72000400485bf057200f40268d530a2a14646ab8cfd099e06349b584e503590136000842308a201cc12d402b8002002401084f70baa1f0a014ceb700da14543248ebc804313dc40e40078002001c15c8001000e09840038001007e00f402085bf0042338c737804d240e399c34b8e4d0c0a08a43f88401065618c440e4021800e000401080290536061a014c03f007a344c9038cd506be3332010c0070b7e000401f803d0052337c735804d00561a5c72486031cd20d7c715809702d6008432484811cca0acc1d0404d80020022014c0070b7e00040048029005708a427b8401103900a621f85d50f82305427a87c4800f00fc0208e3f000e382c020803f1c8600a441685e1105d00a601f80410bd200040158e3b0a2a)) (q (ReplayFast.packedGroup 6 0xbc00e401981ae0062009c005002502060028080808301040fe41cd8022436a0e4c0110641031e01780c68103035c04041c38882006a0d9c34312ed037606e81c3036647f20e1c55b0391037606e91fd090e3f2a0dfd15701b506ce0d984870aba3f220decf3f1c8a135c7a240d981b2006a018c031003505d61df801a823743cc01d811b02e906ee27a841c835b0d0c2c541ab8b26006a0d3c4c50035041e36c8c7e81f703ec083419588c2001a0c1c3e123cd06061f9800682fb0954656417b89ce001a0bbca99005e26d20b4c3790035059625b801a82c710ec00d40cd859e416c06694d0827b0c4c44f40b9982e135c636407f827a006a02ecf3b06be3a3a026c01102aa0c5c4bd4049869e036c56695cd15aa13cc78040478aa61094a0e40098012001a020cb4b10d900fe008896e8013002401f83eb0c6e14c480f91f70c56259c8b784e7051e0d8c2678181193e037a01fc53123ee0102004c02f001200fc07f80188083498405c403f8a6211a401f863712ce498467b403f8a62184200cc20b0069001e0bb800702d20102003c04d0082001c00c85a90e5a011a003c041005e00140bb8007002201244e58343062e0554a41905d09be01740eb834f007e05ec5b081628083010455a801b02ca2a8403f8ab1040e070203fc07f008205dc0fb8aae80ff05f402081651542006c0028a6309a2070403f8a9482cb01040bb8aaf02fa03fc0b2417d80820b720bdc94d0b9e27320bbc041028e00bc2e88ab4828f17440a3404182ee17440204177862600145888b15000e175450080230ba62bb20b8c4c7003505ae2ce801a809f166400d4043887a006a003c16b008605c4003816b000a004406b81770626244456789791136088c58180ff009d05de0b580d7002205c4003890714de258c01a822302f905c60b581c106260014587400782d6001c0f28171000e0c4c0bb4171800e05ac0bd8ab5068605c401a801b049605f655080ff0ba22aba0bdc313000f00140038b130b922c52027c5d11621001e58a801112f217445888007009d05de0b5816482e3035c0b5c02f02d600442e880c682d705ac0b4c02f02d100fe01f81bc82d705c4017816a82e305c40eb8ddf005e174c00889a4808f00bc0234171805e00444a685d5018d0126008804882d7004406341698022272a0b2c01112c5058e00d8e4708923d020b0c3b90035056e1da801a82b30f0400d414f878e006a05ec0bd15f5051e008819682870ec400d413f8792006a08cc3b7003504361be801a81f7179c07d410797c217845f140fb8bc62f9207bcd45261d018603081c081db0dac22985a081cb424454440e39ada1dd206fc01103f5021e043801a81bb121411740db8206026404bc09707f102ee0c89470815f194c1ac835b1d0502b648e8c9926b206e405a834b066d0266056802f01322a9a056c0111385026600283131611025e2578cec80030004682408f80023662035c0010cfd019e1a385ef22fa10a40e7873480c3006ca1d8dc080bb0afc87f805d29263f6202ec1d71bce4094a418662805b111407d4011862a006c0168005163601740338215005a080c002806100d6133c58084c1003a416c173888d15ae075c1a082bf00224d0a035c02d000a2c3402e8067042a00b40028b0107b614ac059905b15ad018602e8067042a01840168203000a2c0459084c100d62c342678465003a416c1738ad70682172c0088b27022e076c418875a80d712ec43a406180c2019e101802d000a0592030c02d000a2c6c02e8215009a00b400284f51602130422c945b15e60184590837d27de2e4437283cf0e761764a7f851d141235bc48b4061800a00b4026805d042a2c04a2d8af30b3e0014016805d009a0854580945b15e6379c50482b104060afc26084f5164a05f458684cf03fa208c7b3902d0071017618d802d000a29b2016c05d000a0c6c016806109a208540fb818314d2081c62b8a6080c30c7c047844100ba02fc2d4802d0636080c00280ad114241bc0db8845040e06a40578763007611240fe8210805b0c6c02e8005005a02fc04785a90882018418f88a109b2081c27884f5015e013431c858280c3070c04b402d80ba080c0028061005a12cc03384c1096e2c1420b85d51406075c6f38fd9204a376c1b18449069e5734072406780ba00b425981f70b3a00141638afd088212ec15a85e315ea183c31c87651ff2119c9c8935b09e213d40f88af6805b018418d859d000a00b403385d315d1019e18d859d005a112402e8203000a174c577844100ce0ddc7ec89fa80cf0014033945715d5019e00284cf082e00747d4854d05cd018618d859d000a060c52f84c1005a174c52e405d8b3a0c6c0338099005a058c18d806b0132019c03084cf00b901ae0358099863e00142e8889e80cf0c6c10180050966019c05f81770b6218dc04784c71af202ba04bc4c1112d023e002831f1139019e033806b863601aa033c00500ce1304036c5d115f5019e0028064805b00140168067099e019402ec203000a110402e801d20b622342e895d5056a3e2455c8f4280d700140354067805a0014033806b842a09e2033c00500c201962e88b1680c3017400285d1160e2bec29583db0d222b4a02ec00504f1005e00b890e805b080c002805d099e07dc00980611bce0afc016882280c3070453484410bc6) (q (ReplayFast.packedGroup 6 0x25dc4bd84b512e9003e017801101920554061800f0966326a007c02f002200fc00780ab820a25ea007c03f005e004406481550186045405584df0c52054416a849505e606840958c3f001e059c05f81cb019a3bc2007c00f0d0a341a08ac21503663612082c81112ed03260178199007e03d408280fd14a606dc06484d2820300bc0fc40f789fa0b5a073c0e701ee317c0ac8f7e81ef08341178c6281cf3dd462e815b1ee1036601d834e819b00bc27e84f5137d02fe0fa8007085a4ccca524071a33254bc096404f9faa126c0ea4039805e400c660802f21e6013c6808038809f00bc01c802f21e6001401d8071013a013c31c84cf0292036406680bf0cb254e48c1817e81b300ec0388149013e00bc879807500e644a40fd81e503c6098c13f8a28817f001401d834f005e57346b3801111e1013e510804f013a08540178005017e03341638011003a05944df40cd800a00ec1a7802f059902fe04e804f00e20014079812e809f02740388073009e08540948a21017e0b8c0948005005e07b410a90f300760d3c8ca81f9007e359c06692a10702004447688eb11e21234abe40cd800a00bc00888e4807f00ec002802f007d02fe5108005005e07b4323809f013a43cc03a807100760d3c08a836b23060e8c1b18629232a16a420281f101b21014002803b069e00bc9508dc909ae00444b782671c9d013e01790f3000a00ec1a78417017e0b8c31486230c4e192c0f6812b05ce002c01c900f00e601c403a8a21232a001c06683630aa60dac2a7896b01ce085c950804f032e088c54740e7800a00ec1a7802f01b3036408b95d481b3359c0de88e5056a245a066c6230c524c646b8834f04b2001c04b8d6717764a8448a40bf882e00ec002802f0cb204a401c864b203e01c403a8a210c420d1c2dd814907460124003403b805e039c0a580cd20b602fc879803b007204a405080b1006102fe05f82cf000a03dc06c94d1014a4cda06cc0f70202036207bc1c7000a069407b81188203071c16782e1019a02fc00880e7000a32bc01780c71faa09c408080f3042e1cb402781da81b3071c06680bf0296039c167800501b209dc1fd8fd5100e455cab7836702f5071e0738417018202fc59d40cd81ce071c20b80e7089202fc008814b0199071e22480bf0296039c1678005005e416c0d280f7023200e409480711442192c01888070c420d9495740f7a0b6047407b4119834a085482d80b30296039c0028caf0232071c0e881b303b338140a18e1083a33c1c0a18f02838f416c05980e7000a32bc62581b3182504660d2821520b602cc0028caf0232071c1298c45036630320e3d05b0166052c0028caf188606cc6054119834a085482d80b3029600146578119027e3bf46ff81b385e60b920d2c0bf0022052c07380cd859e00140178e811982071c0db81a5088e09d461481191d5102fe008905d038e330416780051d0250dc0a580e7195e033422381b3053208441078c4318160bcc05f41b3859e06cc31c90908367004482e81c719820b3c0028e81286e0334269811282970b3c0a586392305052e16780e7005e460c31b83a319e201d401c864502e9039e321814b20b60014324801d01ce06cc10682e9042a0b3c17080b3195e0a4c172900d28e6460c143414b81ce1924167863903b1039e32482cf05c200140178e8120ba03dc31c8cc701ce16c4403814b22a503de82d802f0cb20b3c74091311e6603da0d9c2ef20b60ba482e8215000a192400e82cf05c202cc657802f0526400c806807100ea51cc403956f03a206cc0ec91df0a2205ea0d9c011000a00bc31c863705ca14441d192a1050e121412581b31ee50a4e17482cf000a192482e82ef0266534464c9337052602940e8807f230615b431c83a285df0b3c321909085d319240088cc1038e044c00280cd286e06da172c011000a00bc16a810b12f60f6c4ba42dd977217445df42d789ea2322168c0af041a4d0a166c03f28490b0e7e08fdf02b6321a15cc63104422d02102c2b104090ade110858a856705d42a6807e856301dc83241ef840e097a0ebc3cf172207ba0c0c1ef030247a40eb419f833e07ea157c4f109ea0602112c20725c105ae1b58403008f011c224404f82d6013c11242ad828a001a154c1ef08050a4e0c6956e845739a47f284d71fad030631c84cb000a03041154289832607ea060c45f27b60a4c06082888543320426b8c86853f0d6c7bf4289800a1c6c31c9415053e0a4cab1836505122e2a14fc4cb16521c6c512429ba6ba2b02149c4cb000a18e410a822b84560d8ca0a42918b5e386a147c22121ad07960e881e503e9078602a8a35066603920ebc1d703c201f2146c14503ed0a0e03c807508550a060e7817a84f3324c1e58c1c84ef09d47548eb5023230a213ac2750286094c6174275984e04fc7564271a8e61114228426d86262af2134c19508f9096e0ca817a84af07bc0fb401b879a006a12ac3a50035094e1d7801a84970eb400d422f8756006a114c3c50035089e1d9801a8447166c00d42138776006a108c3a90035083e1e1801a841b0e9c00d420b871e006a103c4c1003507ee26a850e800f13a400341f789d6001a0fac4ed000d07c6277800683df0f8c00341e587d6001a0f1c3df000d0786282800683af141c0034145828a001a0e8c469000d073e2328006803b) (ReplayFast.packedGroup 6 0x26041038011000a17442e9897d12e616a415784d912fd006e0088197000a034c00d8b0d01fe2c6c59082070bae176408685cb15e6282459382af28a205f40c0401b82ca115c008800500362c6c31883db09ee0b6428e873b0dca1db481c853d06ee50b4590401b832e163c0b285ad0b5e2c9400d8b2082972b045628aab0037043410590390dfe006a0a4c5d112f90366008800501b1051e0088005019904f6002826d1639021629a808506d60bea09cc0070309034e003800d006a020406981338ba2045a08cc0070031034e00380d301bd045e002813c822b03ec08684b08223069c0b882c682130d8c6cf410589662ca2080c5d1154903f653385d114d903a654385d31555039e132811715e100960128005058e039c27b82210afa001c52f40e7858e06a4189822110222b2c58085d30b9217545748aff19b227f206cc28b12e9033657e831304f502fe99f8a9e80db01b41898a9f15362a6410592c90a52122a036c06d1601009600880cd04660334012800512e9009606680bf004a00be01780ff01a716bc00c40cd817e0c4c18b800702ee257c54980ff006903265d58b9b032e03fc46240c7818e2a7a061c3130bae2ba205fc0070173001405c85d1160102e6189846c8123073c04840b38b92065a055c0d7116d024627884f50559021e3178631013101c610281cb028a0cdc31481f4809b001c06f404383861aaa01fc1c309b100eea0f8448803b007409f821304a631aa00ec01d18ea095463e4021804200ec01f8043041e0a8460c40439f46135c72b403f827e084c05c403b807604fc1098c728077321c1078faa804309e435382a50455007615281431f3d005600a8c73190e095463d4015802a0a940a18f9c802b3eac1178fc08027070c02189a6801f302c1788c5e801b001c06b400b978a2eac0b98398800f00140178011032e001c00589d10baa253c2e98de7134d002e0178146800f00340d1800b005e00440038155099e030401c8135003a030c10380aa801b0044017800b000e05540cb841701820034103800f0baa174c1d08de71341003e0068207002200bc00580c1032e17444da400d802200bc005800702aa133c0cb803b069e00fc00e8e97296a18e40e18d6b1f11001e01780f5009a002c060800d098600ec1a7803f0072003c059801314a6068c8c780d3039e001c278851f0fda1cec3099246802703d489880eb0022065c7ea81c31d2a0444630400f807203d401d834f007e04246dd80fc801b0c5c09c400b81b2004c7ea800d007200fc00980790746021c005864901cd002e00580f30016063c03c8077001a0d8c01c800f042a004401f802f032e3f5407485f7010e380c2d8854d29060b9c059811d022a008400e400d801a003c10a800b1e66004401f802f0ab200e4009819d031e3f540748071011602441b1838b002a03347788c651e8a3e042088f8a812300fc02e408b8c6e16a465c92cc80e3002c009818f033a003c00682151e660ddc966802f01d200441338e89019a005612b800729f63642009c0f30015003e077800a801b00bc00581f900ee03ca005c011007e00bc0648155001a002c0098039001e049c17381f903fa4c34039807b055611440cb853700e2005404583630c924e2a045cf3b1ef218147b9407198d231443028c60802b083c11782a51f1a15dc7be400f805e00440648155001a00e415191bd001e00fc0968c23018604046da8077050a0ac414e82ab02923a6473f8e9b02f2388c04584210b56023c748801506c63a3a005c02f002203240aa800d054646f4007803f09660404039807705620a7403881b91d3239fc6da8133090e002c13e809080e3030c4559482804326fc0b282c6801f068c0a581a3005e004410a803f007204b405980c3022a0b944df82c70c66057c22b847305961c4c7fc90b50cc2055c19385b50461003601780110192055410a803f001e371400681a3004200e409680b305ca18cc1758118804300340d1802f002203240a58154801b00bc00880c902aa085401f800d004202fc0824021801a00bc01f80c90022055410a800f1b8a01c482d8d5f05c618a46da82f502a226c44c4815903761fb427884fb09f200820acc02f096658540984151807e0ae40064071801a003c01f8db5005e004406481550186049c64c801d266637ac10a802f09ee214c4d8400d801e00fc6da8dc5005e00440648155042a26fc4bd82c705d6003409381650039003601789bf02aa085416384570c6600fc6e2905b05c6357c31486230c4e01c4278960126661d646e7800d0ac2274a038c15f005e055410a82c7137e37ac066850109fe0086003817b026e54bc0b38365004232fc6f08297094611bc603812b1bd1003e007802f002203240aa8215007e0b540d1807105ee0bb408c814b896600e40994119834600bc00880c902aa085401f803b007204b405980c3022a26fc0af82c708ae11cc3898ff9216a1984673832702ae16dc1184115805e02ac3d38bb4815706a44754071802225dc4bd81c912ea1b5434387a6801f00bc008803f022a02ac08a800f005e00440648155007e125417981a1025630fc0938c9900760b8c9998629254201c406681f106ca0dac774822f07010456007802f002203240aa8215007e02fc0d0802f002203240aa8215017e326499992a1090e26c410389be817f)))) (q (q (ReplayFast.packedGroup 6 0x3f548ab8451084605ea033c56b1c36015c56690610132192c311802b0096187c0d1801700ce0534071406787461d241418b8a80af386c32586230056012c310856b002e41848e08337066a17bc09b8f33031a3fcc9c6809d2ab20494056847d00e2059c0a280310aa62e2a018ce1b0ad6005c83080db006210e402b8099051e071202bcf0109fa079c2e88088806300c459f838a80970d3ca39844524ce02ec05a839b015900ae325861f1c36015c015834f28e61114933824f16a900ae02b864b0c46386c00b906100960cd419b8ff3031a25ac12188710055015e325861f1c36005c83080070e6e087c0ef82428097386c2b5906100963a1c43880a3220a4ccc07983a301b9012e0258007002e077a025c64b0c3e005c121932d0095005e2d790610522192c31180e109b615ac09783371e66015c0a48fd504de063400b40578b5e15ac148864b0c46038409783371e66046c19a90611bfa136c30f854f0dde154415380670e6e0d1c22585ef0aae0acc9db80090126015c057409381ea0024206801b0ad63ccc8148057000208a41ac8f58800312547e38eff1c023d546cd818b052a024c0004057803615ac1258253092a015c7f541498b5e37f432580e10c3e153c37785510292053c24d81b9013a0aca0a7c75307a105262d782910c96188c070861f0a9e1bbc0a4807b0ea609720a4c5af0ad60a44325862301c204bc19b8f3320c2136c30f86ef0a22005c3ae94e308a1005e2b58dfd0c96187c2a8801b0566403c057824b04a6125400b412f81c216bc32586230ad60a44097819b1e66201a097c5af0c96187c2a890611bfa0a4413882b30a9e51cc01b86ef088a450c31180e1025e1d4c81b412f800e0b14a92884107a22474097956901a1046e2d790610ad637f4148864b0c46038426d861f0a9e0cdc0a68f330036019c7ea81be81c316bc325861f0a9e0a441a7811b1bfa053400d8ba50b5e15ac148834f02364184325861f0a9e37f40a6801b1faa455c03386ef0c4205241fd91e704c205ec0a780e11f223e4c7c7855b177503865a8822701c1053e7bf8f7b1f0a3c742dc8b50829b0534114824b1f0505367c882531efd05262d7864b0c3e153c37795c5029a28a208dc5af0c96187c2a783770c5a15ac14890612b9a046c5658acd096a2eb4599411b852216bc1a7864b0c3e153c2a886210ad6418423e8109174a0acc5d69029201e02ba06ec34f01b903a600880e8821f046c087814f0496317a08dcc611efa056c7c4410f98c6050c7bf403980fe00c400d8237047e00e42f78107021e22d47da8f9b1df6159459283131589043e2f7824b1e963e8430284b1040e27a2085c3131555041e2f7825502c204547e5410582ca0884163410182023dfc7c482551ee904060808f7d041a3dca080c16104963dc206ec0db15aa2b3406e8f00809303cc02440ff806603f606b8081006a070c0f540e9832e070c0c240d98586036463d824b191903660a781431f8d034e1898b04816716bc396405380fe030431c838b06ca3474003896b290e101c0688053020d02a6565810d2ba9022627a8bb8804b00944964085804a23aa014c0251255006e003801b010a0c4c0448343005202a40e040298112006c0698029010a0c4c008800701fe2a7c2e8817681532a4c4f3858a81130214189802901a6001c0608ded0686022404c82b7038102260428313000e07040428343000e0c4c0698029000a37b426880c10112162c7c48aab088a450c2f18fe281130304110810501d10216002801b010a00a458085c90ba2175457f8afb0de227f2042c029010a16bc0444085800a034c268808501a61344325861f000a00a459486ef13f5022606984d1000a021659480e68053001c0c2800700360364060803f000a034c01484d1044213dc2c58fdf06b20d6c7af8eb1032602a201fc011000a06d2014c4d1018203145cf96150236326a00dc01b000e00a41a1863301a600fc31c84cf030a081ca83849909e2073c798817a807f006c0088007062600a41a1896102ca162c0c2402980360c4c0698007068600fc014808515822b140d58089155605940a5408981a6001c014801b06260214560810d0c660d0c31c84cf0382081ca8384991f5213c40e78363094d0216014801b0626001c31983430b920d3404281c1040e541c15786d2810b00a400d8313000e02140b28100810b001c00d8313068600a42e88aa50b160702014c0d300360c4c002846b000e0d0c01f80ff0b5e07044f3858b155602642f180630baa3fa47c6802913d500fe0039061281a12cc0e0858b1556174455280890baa27aa00dc007000a034c00d801112b229b401f80ff01f900fe00d800703820014008810b02ca256408782350d560d342ee808514d1006e059801b002200140a4803f02ca001c059801b002200140c285d50b924b7c2c589431302239445e896e816700fc00d80b302ca00140a98065000a08d40a88d9282a7059400280890baa17245018a07046a05462ee8084816700fc002801b02ca001c05985af02a22c640878b230baa1bc450241518906082c2f1806302a502ce0b280050ba204f40218b16807f006c0698005016600fc2e485d50ba22c2c4ff86f1160d00fe00d80d3000e503407f80050b92174458b813d163e081c01f82af01cd02ce0088005000e25dc20b81850166) (ReplayFast.packedGroup 6 0x6c325862100e23f54311906119e203cc06e8337026e55bc594803080a700e4015801b0002005c0038fd526da03cc0898133006900e6003802b0036000400b906108922ca4224827100722c6c5808207268638846c94039862607045608a9f158a06ac0868343040e052c12f93430c72073c6fd813b094d00ae00b8005005600e4029834300c9014e1a18b1a8073070c0b180050056005c1a1834116422bcc56b85d9141233646c9402b805618e4002801720c2001c029805f069e11148a1803906d60dbc1b682df2b9e0cbc07d81f5033e12ac0cd80eb013239b47ed84d71fd900e6002802b1a1e51cc22291e520c210e40609143002e016c1c58e0b0071017e0298439002e4184003806d00f6043c07f805e80f70dac1b1836f089a17bc07d8f9302c23de2036c053000a10e40008017000e01d402f8431284a01869bc81c080bf00ac2b58483000a10e40008017000e043c11f803701124d0a029c007005600140298001087217440b1807f00b6005c2b5848301fa02242868673021d016e01580c1000a10e400b906128e611142868d0f23ca016c1b28cad0071016e6878445069e18e438a832f225229ca029c5d1000a001ca18402b800a000400b9061000e00ac02981c128220c4c0564053809210e40e1804b0416088427b805b00be0d6c029405f888a00b4368405b9d5620e475c4053820220e4a12402b800a005c8308007005602e4024c0a306262c640e18b248057001c00b8001000a014c1b18eab053e418400b800500020d8c00380531d5600ac07e834f28e611146a2802d230a450c33d955b1f8e1d047e58fc91dfe14642ae821c80570d7c7aa4001800a012403d906100560ddc00085ef22fa349402d801a800300ac1bb804919321114000801720c2017c21184250892543c036811507a20184054820d1f0901b6973844880c304541e880a91f25017e01580490002005c830801b00b628341b583dd020d016e000802b00be005c003806100b640d202fc16902c60b1a02dc10d018500ae024844500b600ac219843106c6345a015c0491932001c0159061002e01bc0b181c300fe10e402d844500f6068c100805f0bba10bc2ab948703be101c805824124f244ac0fb84a9010e08b202fc05f085a01b203fc06106262bca036d48725ce294202fc43706ca345a015c05b0092000401581a3002e4184003801b227210a421184250b1e01bc292873b0dca017c033903900d9017e140939f09ea08942e084b11fd9016e02493250002005c003802b0b1e068c830805f00ce0224037801b040e44e42148423084a051c140939f01c617041a18d928003001403f8049088a016c00080c10056005c0039325012209a409881cb046e019c24a84852541024699280c51931016e002800120c2030400b800700ce082c052813c8003030400b800700020014029c09300cd00060848049000a11147bf8001003644e42148fc70c9e3f2a000c02b02120014024807f088a3dfc00380d70182103464c9325018a04c4134823f046e072c0004049805641840298109018202740028049002e001c9cb93330036016c7e3809109fa079c055c2190386034a048c195277a096a02dc07f021203040a180b900ce028c11d8125047a09a427e805a80ff03043524053813a001402481a3002e4184101800701564e5c00d807f071a050c12a80b5023e44c40298c0318720b6c0e080a303862a7c0ae83430122318a03fd39700fe028c05d850d016a047c89880531b360b6c76c40bb80de058c0e18b8e80ff4e5c05d837700fe0dac1b78403089a2e2a03fc0b5023e01fa05dd397034602ec06480b5023e44c40298d9b1db20b6c0e081c3153e0d0c7bf809183de1aa41a7947301222d52064c36306d6100c189806081774e5c05d836306d6100c07340bb81ea02d408f913118f2014c6cd808d039a3b6433682db0dae072205ac639095a12a414481ce81574e5c055800720c2005c002809d0d4a0e8c05c8e0104a2418400b80050156006c04e83a3016902e61058066816b4ccc0568b0d1636082c27b8fc6815b070c03240ab800a005c8308007027a4e5c00d80a3062602962e88b24814707040e18ac4813b00140248017000e4e5c00d80998112024e110806e811303d41018067018201bc0e1820701720322037c1c128220c4c03240678096174402b405f82ca01b202bcb0706262a92025c10b161901260028049272e006c9b581b720c2030400b80570402012c898883680af044402b88d70ba2235202bc1c3040e2312025c057000e125406b8dd501010126830800707464e5c025936b266610640248191031e0014100849501ae226445088a500862272024c1b7000e556403f80d9000a033c388806f00920d9407b828c80974e5c0254057a8e64622025c01b000e2ca40554049869e001c067800700de00d402f8103208900ae0159325272e00ac88d81748057015c32586211c3615ac830802b02ea33c47ea9157014a4e5c038807b08520804024402b8c96015c70d86230056012c310856b002e418404e812508fa019c0828089039613f47c78feb2baa06ac56a40898c96188470d856b002e4184038801b01120534aea8ad5175a06ac7e4408986d620e40bd406780ae386c32586230056012c310856b002e418456682dd00ce01c400d814d02c6070c3a48b7c80e3)) (q (ReplayFast.packedGroup 6 0x133c041872d0cf900760018001003e00740908710803f048caab401d800e00740e083131406175458d401d803a000c00f80f30005007e7ea819b033a3a1c00d82770a323a2200ec0031e660034000836b1bfa19f4091811d02420d8c1b680f3232207c47ea8020801f01d403c80ec801703c4004cfd50065000e011800b0b5e003c011800b0b5e000c297854f06c6006c00580230b5e000c297854f06ee00d401381d30406000425980072726177407e8ded0c62002432887830dca40e416381c316020c4c06340098b5e13f427b80092811000e011800b0b5e37f4011800b0b5e000c00d800f8e5a1122001c0010052000c011800b006a406411c84d1004e16bc25980070092082c31a801f00c6084ca1884f720922c04189821a8007000401484d101ea002c011803503a6009c2d78203000e00dc017801b003a0ddc024820b001e04fc04681d90006080467481d10e6e3a1ca3892d7012d000e04680230016009c24185af0406001c14282b11f9a062420984f7011e0704001831300d5003e01386350416120c011800b0b5e0004259800718fa018ca1884f718f64124016800f160100be011800b006a074c2d7802e8053008c005803503a616bc0148033005f09ac01740378046002c01a81d3004e120c2d7824d074621c41234029800e00dc0508028806b002c01185af293900be0c38ce8804f002c0118007005e009c055801b01661122017c067000e012a013c023005e002e0008035099e017c013800b000200d42678087000e01bc00084b309ee00e4021820b2092546c086872516421e24a024039800212cc01c8be3163a070c0d64039800212cc003810d00da070c9af80a2804f009c163800b000200d426780070046080c2598ee3019a010c05f4035800e003401a83130b02227a013c00109a200340038035022e1744040400b8072001c00584490036058c0e1807e8017008c0058027008a011c1c18bfc808f18dc01185ad004e002c02280550aa60004268826b0136016c4188d3b085235c423b8cd9060d011600084d10b5a001c022826b030e077c12482090129011600084d10067001c014c0fd0035009e00580230002001c0148439167e009c267803300e60144839840f008a36dc02340338002133c2d680070066077c01b886f081e011c0f98db68067000426784390b5a102c89a804705820a741ce40278046002c0148439167e001c31b85ad0002134c02b805903be01740328071049204a4019816f00f6100c013807d0282249a03dc6372122558cae18d7707a101c6743887105824424058907280cb16b41218245013e0b0202ec5ad03e61d5c2c3405986c605aa02bc5ad0002001c09581b1035e011c43891052499011e2d68007016d00a60058637004616b4003801b1faa09ac0148059008e017415d866f00ae09ca02ec0550c6e16b4000800724ae01740f082d301c9017631b81272a061bcc02bd5c3212100a600d826b030e3f5401185ad005201f4013c02714a100a600380a1016d002e01c80230b5a001c005806500ba00a414d8025021a015a036d1db2071015e03380010966001c164804a8053008c2d6803900ba174400380010032133c02b80290dea06a41898912805300a400084b3000e149439d86e510360e4c05e405d80ba0002032c001000e070c14d806509a203f2032c1c3004a019c00385d913ee28fc0b688fe801700e4036807100ca575403d81c3010a002a03dc0710046000400d8091011201ec26940918046006c023826b1a7614dc17d406580ca022600084d1000e032a042c00109a2001c07e406580da00e431b80010966001c042843903860094086806503ae558c201408580e2000426980230036019403dc49b0c6e16b4003896708a20284068812c80e3008c2d68001099e0462036ccd900cb01941898d9280cf000400384cf01010196003933880bb134408c405b8002001c04d88310a6e103c0b582fa80b3026c6be4039800e01ba018c3632725008e00381850022008c31b81970386006c1358031008e07e42c38d710bd634ea018c6490001008e00084b3000e004406f8185002e133c01f8043032d00060028000802f004402c40018002001c00b80230002001c01f813901d213dc110801b1faa09c48ab8c9c804700c400080070072008c01dc01100b617540cb4023804600ec00d84490002001c06f805d03ba355202ec0c1000e126c63f40238076006c22480c10002001c011849b000a00440c28271010a081c9a140398002400c01c801a80b700140ff403b800200e600380e880630004015c007002f2ae4074801a8027004c224801a80030014000802b04e2006a000c02b003600040038017018218e47ea803906ca0d8c01880eb08ce129c80b842703f644a4050813501a242440a282d28073005c015801b007200ec2118427273e535a01dc02b00360004415845126860b4405780a100ba056c1884039884a0dac01d40318c7205fc80b84a8802f00ac00d80390142405c015801b000241846788031015e4d0c00b805b00be12242428b7f1b7d017e003806680b700ac029c01b1faa03ca01cc02b0036000401c8fd526d900e6018803901de00049a1802b0036418467880af02b6005c089805309122dfc60240538ba2232a018c02b00361124015801b014e014c11f955b08a219bc09d88710056) (q (ReplayFast.packedGroup 4 0x3ccc0b7800300020024267811d001a013c00d400d80020024268800d000e003c012829b021a50c400084d1004a133c00180d50966001c00880132b320862009c63108ae13dc82340118002133c00383db0095003e2e881c300c100260048002801b002c0018001001a21dc0f6400d801600340e9800f259a022c5a58030801f002c00681d3000212cc003800f099e00440c2803f01d2005c3558196801f003400581d300990036006955f005616bc46e400daabe002c000800d0de2010415e8197001e133c009800301e6060c03b80790bed003e00091c30c8e07a42988003000e00f4169862a801b000c0068009801203aa006d55f0016000c00084d1099e048479980f3001a01dc100400d800e090415e81970b9226b44ea89b9138a0d3451a81c325be23d2005c01d001a001c01d85ad0b5e2944005800f0745002e0058003003a21cc5128a5100a60004001801f000e10e40e182a9009613cc0e5801480170004001800b0242047400e801f1e66001c0108873144a294489f80f323223f5474382570036070c74484fd009500861bb800100161344001801d003e003425985af0b52153415f81fd057a065c2ea894f1292252c07c89528017000c005801d8002133c003801d01ae19f200ec001099e003400385af01bd0036000800d003a) (ReplayFast.packedGroup 1 0x140018001000e002c00481230032048c0f6823f226a01a2004c00300020024267811d0242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33480 : (runProg 6 (evenMask 217) (s33480,get4 s33480 0) p33480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s33480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4523,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z969 u67 67) u81 81),Z5214,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1963,Z6739,Z1963,Z1963⟩,⟨Z2884,Z7274,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z335 7),Z4789,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5357 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6869,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3388,Z7436,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z554 28),Z4937,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1381,(R Z5470 u120 120),Z1381,Z1381⟩,⟨(R u63 Z2420 63),Z6955,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),Z5098,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u33 33),Z5728,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2659,Z7080,Z2659,Z2659⟩,⟨Z3881,Z7779,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z5260,Z986,Z986⟩,⟨(R u7 Z1997 7),Z6780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7296,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4808,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z5382,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2226,Z6888,Z2226,Z2226⟩,⟨Z3458,Z7464,Z3458,Z3458⟩⟩,⟨⟨Z579,(R Z4996 u100 100),Z579,Z579⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5496 u120 120),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6985,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3718,Z7655,Z3718,Z3718⟩⟩,⟨⟨Z754,Z5138,Z754,Z754⟩,⟨Z1808,(R Z5765 u120 120),Z1808,Z1808⟩,⟨Z2689,Z7163,Z2689,Z2689⟩,⟨Z4091,Z7802,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4734,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),Z5286,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2047,Z6810,Z2047,Z2047⟩,⟨(R u121 Z3060 121),Z7341,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z461,(R Z4861 u112 112),Z461,Z461⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5405 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2253,Z6909,Z2253,Z2253⟩,⟨Z3524,Z7487,Z3524,Z3524⟩⟩,⟨⟨Z628,Z5057,Z628,Z628⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5655 u100 100),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2576,Z7016,Z2576,Z2576⟩,⟨Z3763,Z7700,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),Z5159,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5802,Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u125 125),Z7200,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4211,Z7824,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4763,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5318,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u121 Z2115 121),Z6851,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,Z7382,Z3323,Z3323⟩⟩,⟨⟨Z518,(R Z4898 u120 120),Z518,Z518⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5447 u100 100) u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2334,Z6928,Z2334,Z2334⟩,⟨Z3596,Z7562,Z3596,Z3596⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5079,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5684 u100 100) u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2626,Z7049,Z2626,Z2626⟩,⟨Z3824,Z7724,Z3824,Z3824⟩⟩,⟨⟨Z917,(R Z5187 u120 120),Z917,Z917⟩,⟨(R u97 Z1903 97),Z5853,(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨(R u63 Z2827 63),Z7257,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4355,Z7844,Z4355,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4539,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5219 u120 120),Z973,Z973⟩,⟨(R (R Z1975 u110 110) u118 118),Z6756,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 Z2891 54),Z7278,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4793,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5365,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6876,Z2198,Z2198⟩,⟨Z3424,Z7441,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z558 28),(R Z4945 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1388 u92 92),Z5476,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6965,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3689,Z7627,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z723 7),Z5106,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R (R Z5735 u112 112) u120 120),Z1755,Z1755⟩,⟨Z2663,Z7107,Z2663,Z2663⟩,⟨Z3885,Z7787,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z162,(R Z4651 u112 112),Z162,Z162⟩,⟨(R u28 Z990 28),Z5264,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2013 71),Z6788,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7301,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z386,(R Z4838 u100 100),Z386,Z386⟩,⟨(R u71 Z1172 71),Z5386,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2237,Z6893,Z2237,Z2237⟩,⟨Z3489,Z7469,Z3489,Z3489⟩⟩,⟨⟨Z587,(R Z5014 u112 112),Z587,Z587⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5521 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6989,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,Z7659,Z3733,Z3733⟩⟩,⟨⟨(R u32 Z774 32),Z5142,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1821,Z5774,Z1821,Z1821⟩,⟨(R u124 Z2694 124),Z7171,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z4107,Z7808,Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z268,Z4745,Z268,Z268⟩,⟨(R Z1022 u92 92),(R Z5292 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6815,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7348,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z485,(R Z4869 u112 112),Z485,Z485⟩,⟨(R u57 Z1242 57),(R Z5419 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u60 60),Z6914,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3551,Z7498,Z3551,Z3551⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5063,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1590,(R (R Z5660 u100 100) u120 120),Z1590,Z1590⟩,⟨Z2590,Z7023,Z2590,Z2590⟩,⟨Z3780,Z7704,Z3780,Z3780⟩⟩,⟨⟨Z873,(R Z5165 u112 112),Z873,Z873⟩,⟨Z1837,(R Z5811 u120 120),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7221,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4235,Z7828,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4770,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5322,Z1079,Z1079⟩,⟨(R u121 (R u97 Z2126 97) 121),Z6855,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩,⟨⟨Z529,Z4910,Z529,Z529⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),Z6933,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3620,Z7597,Z3620,Z3620⟩⟩,⟨⟨Z683,Z5083,Z683,Z683⟩,⟨(R u97 (R u65 Z1695 65) 97),(R Z5693 u100 100),(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨Z2634,Z7060,Z2634,Z2634⟩,⟨Z3831,Z7728,Z3831,Z3831⟩⟩,⟨⟨Z940,Z5198,Z940,Z940⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,⟨Z2848,Z7261,Z2848,Z2848⟩,⟨Z4391,Z7848,Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4571,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z978 28),(R Z5249 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1984 7),Z6761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7285,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4799,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R Z5370 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z6880,Z2212,Z2212⟩,⟨Z3430,Z7454,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z563 28),Z4958,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1392 u92 92),Z5482,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6973,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3696,Z7631,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z739 71),(R Z5127 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u33 33),(R Z5747 u120 120),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2667,Z7121,Z2667,Z2667⟩,⟨Z3991,Z7792,Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z166,Z4675,Z166,Z166⟩,⟨Z1000,Z5271,Z1000,Z1000⟩,⟨(R u71 Z2021 71),Z6793,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7328,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z410,(R Z4843 u100 100),Z410,Z410⟩,⟨(R u32 Z1193 32),Z5392,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2241,Z6897,Z2241,Z2241⟩,⟨Z3501,Z7479,Z3501,Z3501⟩⟩,⟨⟨(R Z596 u92 92),(R Z5022 u112 112),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1487,Z5545,Z1487,Z1487⟩,⟨(R u121 Z2538 121),Z7003,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3741,Z7674,Z3741,Z3741⟩⟩,⟨⟨Z795,Z5148,Z795,Z795⟩,⟨Z1825,(R Z5783 u120 120),Z1825,Z1825⟩,⟨(R (R Z2715 u100 100) u120 120),Z7189,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z4131,Z7812,Z4131,Z4131⟩⟩⟩,⟨⟨⟨Z288,Z4753,Z288,Z288⟩,⟨Z1049,Z5299,Z1049,Z1049⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6830,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7365,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4877,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u121 Z1274 121),(R Z5424 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2284 124),Z6919,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3570,Z7536,Z3570,Z3570⟩⟩,⟨⟨Z652,Z5067,Z652,Z652⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5668 u100 100),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7028,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3789,Z7712,Z3789,Z3789⟩⟩,⟨⟨Z901,(R Z5172 u112 112),Z901,Z901⟩,⟨Z1879,(R Z5825 u120 120),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7227,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4283,Z7832,Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4776,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1092 54),(R Z5333 u112 112),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6859,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,Z7398,Z3359,Z3359⟩⟩,⟨⟨(R Z544 u67 67),(R Z4914 u112 112),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1347 28),Z5458,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2401,Z6938,Z2401,Z2401⟩,⟨Z3642,Z7602,Z3642,Z3642⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5090 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1703 65) 97),(R (R Z5702 u100 100) u120 120),(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨Z2645,Z7069,Z2645,Z2645⟩,⟨Z3840,Z7769,Z3840,Z3840⟩⟩,⟨⟨Z948,Z5202,Z948,Z948⟩,⟨Z1925,Z6719,Z1925,Z1925⟩,⟨(R (R Z2873 u120 120) u127 127),Z7265,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨(R Z4411 u120 120),Z7852,(R Z4411 u120 120),(R Z4411 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5254 u100 100),Z982,Z982⟩,⟨(R u7 Z1992 7),Z6774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7289,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4804,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6884,Z2220,Z2220⟩,⟨Z3451,Z7458,Z3451,Z3451⟩⟩,⟨⟨Z573,(R Z4967 u100 100),Z573,Z573⟩,⟨(R u28 Z1402 28),(R Z5489 u112 112),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2463,Z6979,Z2463,Z2463⟩,⟨Z3712,Z7638,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5131 u100 100) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u33 33),Z5757,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2678,Z7145,Z2678,Z2678⟩,⟨Z4051,Z7798,Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z4699 u120 120),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1008,Z5277,Z1008,Z1008⟩,⟨Z2030,Z6802,Z2030,Z2030⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7337,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z453,Z4853,Z453,Z453⟩,⟨Z1209,(R Z5399 u112 112),Z1209,Z1209⟩,⟨Z2246,Z6902,Z2246,Z2246⟩,⟨Z3514,Z7483,Z3514,Z3514⟩⟩,⟨⟨Z609,(R Z5036 u112 112),Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z5572,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z7008,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3758,Z7684,Z3758,Z3758⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5153,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1829,(R Z5796 u112 112),Z1829,Z1829⟩,⟨Z2735,Z7195,Z2735,Z2735⟩,⟨Z4171,Z7816,Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4759,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1064,(R Z5307 u120 120),Z1064,Z1064⟩,⟨(R u57 Z2089 57),Z6835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z7375,Z3317,Z3317⟩⟩,⟨⟨Z503,Z4889,Z503,Z503⟩,⟨(R u28 Z1291 28),(R Z5443 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6924,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,Z7548,Z3589,Z3589⟩⟩,⟨⟨Z663,Z5073,Z663,Z663⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5674 u100 100),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2613,Z7035,Z2613,Z2613⟩,⟨Z3800,Z7716,Z3800,Z3800⟩⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5179,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R u97 Z1898 97),(R (R Z5840 u112 112) u120 120),(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7241,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4335,Z7837,Z4335,Z4335⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4784,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5353 u100 100),Z1114,Z1114⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,⟨Z3380,Z7423,Z3380,Z3380⟩⟩,⟨⟨(R u28 Z549 28),Z4921,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,(R Z5466 u112 112),Z1358,Z1358⟩,⟨(R u63 Z2409 63),Z6942,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3649,Z7607,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),Z5094,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z5718 u112 112),Z1723,Z1723⟩,⟨Z2652,Z7075,Z2652,Z2652⟩,⟨Z3866,Z7775,Z3866,Z3866⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R Z5210 u100 100),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,⟨(R Z2877 u127 127),Z7269,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4495 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4527 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5215 u112 112),Z970,Z970⟩,⟨(R (R Z1971 u110 110) u118 118),Z6744,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2885,Z7275,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z336 7),Z4790,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5359 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2189,Z6872,Z2189,Z2189⟩,⟨Z3410,Z7437,Z3410,Z3410⟩⟩,⟨⟨Z555,Z4941,Z555,Z555⟩,⟨Z1384,Z5473,Z1384,Z1384⟩,⟨Z2423,Z6959,Z2423,Z2423⟩,⟨Z3663,Z7616,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z5099 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u97 Z1743 97),(R Z5729 u120 120),(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨Z2660,Z7081,Z2660,Z2660⟩,⟨Z3882,Z7780,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4631,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),(R Z5261 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2007 71),Z6784,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4809,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5383 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,Z6889,Z2230,Z2230⟩,⟨Z3469,Z7465,Z3469,Z3469⟩⟩,⟨⟨Z581,(R (R Z4999 u100 100) u120 120),Z581,Z581⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨(R Z2479 u64 64),Z6986,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3719,Z7656,Z3719,Z3719⟩⟩,⟨⟨Z758,Z5139,Z758,Z758⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5768 u112 112),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R Z2690 u60 60),Z7164,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨(R Z4095 u112 112),Z7803,(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4735,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1018 u92 92),Z5287,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2052,Z6811,Z2052,Z2052⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7342,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z478,Z4862,Z478,Z478⟩,⟨(R (R Z1233 u96 96) u120 120),Z5408,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2255,Z6910,Z2255,Z2255⟩,⟨Z3545,Z7488,Z3545,Z3545⟩⟩,⟨⟨Z629,Z5058,Z629,Z629⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z5656 u100 100) u112 112),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u54 Z2579 54),Z7017,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3764,Z7701,Z3764,Z3764⟩⟩,⟨⟨(R u1 Z821 1),Z5160,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1834,Z5803,Z1834,Z1834⟩,⟨(R (R Z2767 u118 118) u125 125),Z7201,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4219,Z7825,Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4765 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5319,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u121 (R u97 Z2117 97) 121),Z6852,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨Z3326,Z7383,Z3326,Z3326⟩⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5448 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2336,Z6929,Z2336,Z2336⟩,⟨Z3613,Z7563,Z3613,Z3613⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5080,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u97 (R u65 Z1689 65) 97),(R (R Z5687 u100 100) u112 112),(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨Z2629,Z7054,Z2629,Z2629⟩,⟨Z3825,Z7725,Z3825,Z3825⟩⟩,⟨⟨Z924,Z5193,Z924,Z924⟩,⟨Z1905,(R Z5854 u120 120),Z1905,Z1905⟩,⟨(R u63 Z2830 63),Z7258,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4359 u120 120),Z7845,(R Z4359 u120 120),(R Z4359 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4541 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z975 28),(R Z5223 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6757,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 Z2894 54),Z7282,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u7 Z340 7),Z4794,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z6877,Z2200,Z2200⟩,⟨Z3425,Z7442,Z3425,Z3425⟩⟩,⟨⟨(R u28 Z560 28),Z4946,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1389 u92 92),Z5477,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2449 u112 112),Z6968,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3690,Z7628,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z725 7),(R Z5108 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5739,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2664,Z7117,Z2664,Z2664⟩,⟨Z3886,Z7788,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z163,(R Z4655 u112 112),Z163,Z163⟩,⟨Z993,(R Z5265 u120 120),Z993,Z993⟩,⟨(R u71 Z2016 71),Z6789,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7302,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4839 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5387 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,Z6894,Z2238,Z2238⟩,⟨Z3495,Z7470,Z3495,Z3495⟩⟩,⟨⟨Z590,Z5015,Z590,Z590⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5529 u100 100) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z6990,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3735,Z7663,Z3735,Z3735⟩⟩,⟨⟨(R u32 Z777 32),Z5143,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1822,(R Z5776 u120 120),Z1822,Z1822⟩,⟨Z2696,Z7173,Z2696,Z2696⟩,⟨(R Z4111 u120 120),Z7809,(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨Z269,(R Z4748 u120 120),Z269,Z269⟩,⟨Z1023,(R Z5294 u112 112),Z1023,Z1023⟩,⟨(R (R Z2078 u100 100) u112 112),Z6816,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7349,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4870,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u57 Z1248 57),Z5421,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2271 124),Z6916,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3563,Z7508,Z3563,Z3563⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5064,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1591,(R Z5663 u100 100),Z1591,Z1591⟩,⟨Z2596,Z7024,Z2596,Z2596⟩,⟨Z3782,Z7705,Z3782,Z3782⟩⟩,⟨⟨Z884,Z5166,Z884,Z884⟩,⟨Z1838,(R Z5817 u112 112),Z1838,Z1838⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7223,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4243 u120 120),Z7829,(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4772 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5323,Z1082,Z1082⟩,⟨Z2136,Z6856,Z2136,Z2136⟩,⟨Z3353,Z7391,Z3353,Z3353⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4911,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u28 Z1343 28),Z5455,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6934,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3632,Z7598,Z3632,Z3632⟩⟩,⟨⟨Z689,Z5084,Z689,Z689⟩,⟨(R u97 (R u65 Z1698 65) 97),(R (R Z5695 u100 100) u120 120),(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨Z2638,Z7061,Z2638,Z2638⟩,⟨Z3833,Z7729,Z3833,Z3833⟩⟩,⟨⟨Z941,Z5199,Z941,Z941⟩,⟨(R u97 Z1914 97),Z6715,(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2863,Z7262,Z2863,Z2863⟩,⟨Z4399,Z7849,Z4399,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4579 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z979 28),(R (R Z5251 u100 100) u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1986 7),Z6762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7286,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4801 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5373,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,Z6881,Z2213,Z2213⟩,⟨Z3441,Z7455,Z3441,Z3441⟩⟩,⟨⟨Z564,Z4960,Z564,Z564⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5484,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2453 u127 127),Z6975,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3707,Z7634,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z740 71),(R Z5128 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u33 33),Z5753,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2669,Z7123,Z2669,Z2669⟩,⟨(R Z4023 u112 112),Z7793,(R Z4023 u112 112),(R Z4023 u112 112)⟩⟩⟩,⟨⟨⟨Z184,Z4679,Z184,Z184⟩,⟨Z1002,Z5272,Z1002,Z1002⟩,⟨(R u71 Z2022 71),Z6795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7332,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,(R (R Z4846 u100 100) u120 120),Z440,Z440⟩,⟨(R u32 Z1197 32),Z5393,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,Z6898,Z2242,Z2242⟩,⟨Z3503,Z7480,Z3503,Z3503⟩⟩,⟨⟨(R Z597 u92 92),Z5023,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1490,(R Z5548 u120 120),Z1490,Z1490⟩,⟨(R u121 (R u97 Z2541 97) 121),Z7004,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3754,Z7678,Z3754,Z3754⟩⟩,⟨⟨(R Z805 u96 96),(R Z5150 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1826,Z5790,Z1826,Z1826⟩,⟨Z2719,Z7191,Z2719,Z2719⟩,⟨Z4135,Z7813,Z4135,Z4135⟩⟩⟩,⟨⟨⟨Z289,(R Z4756 u100 100),Z289,Z289⟩,⟨Z1051,(R Z5300 u120 120),Z1051,Z1051⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6831,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7366,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z492 u66 66),(R Z4880 u120 120),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5425,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6920,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3575,Z7538,Z3575,Z3575⟩⟩,⟨⟨Z653,Z5068,Z653,Z653⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5669 u100 100) u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2610 u122 122),Z7030,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3793,Z7713,Z3793,Z3793⟩⟩,⟨⟨Z903,(R Z5173 u112 112),Z903,Z903⟩,⟨(R Z1893 u33 33),(R Z5832 u120 120),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7237,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4295,Z7833,Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4777 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5336,Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z6860,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,Z7414,Z3372,Z3372⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4915,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1349 28),(R Z5461 u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2402,Z6939,Z2402,Z2402⟩,⟨Z3644,Z7603,Z3644,Z3644⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5091,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1704 65) 97),Z5713,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,⟨Z3841,Z7771,Z3841,Z3841⟩⟩,⟨⟨Z950,Z5203,Z950,Z950⟩,⟨(R u54 Z1927 54),Z6720,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2874 u120 120),Z7266,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4471 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R (R Z5255 u100 100) u120 120),Z983,Z983⟩,⟨(R u7 Z1993 7),Z6775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7293,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4805,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z5377,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z6885,Z2222,Z2222⟩,⟨Z3452,Z7460,Z3452,Z3452⟩⟩,⟨⟨Z574,(R Z4991 u100 100),Z574,Z574⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5491 u112 112) u120 120),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2472,Z6981,Z2472,Z2472⟩,⟨Z3713,Z7639,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),(R Z5132 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u97 Z1802 97),(R Z5758 u120 120),(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨Z2682,Z7154,Z2682,Z2682⟩,⟨Z4059,Z7799,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z4709 u120 120),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1009,Z5279,Z1009,Z1009⟩,⟨Z2041,Z6803,Z2041,Z2041⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7338,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z456,(R Z4856 u120 120),Z456,Z456⟩,⟨Z1220,(R (R Z5400 u112 112) u120 120),Z1220,Z1220⟩,⟨Z2247,Z6905,Z2247,Z2247⟩,⟨Z3517,Z7484,Z3517,Z3517⟩⟩,⟨⟨Z620,Z5042,Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5574 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2560,Z7009,Z2560,Z2560⟩,⟨Z3759,Z7697,Z3759,Z3759⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5154 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1830,(R Z5797 u112 112),Z1830,Z1830⟩,⟨Z2758,Z7197,Z2758,Z2758⟩,⟨Z4191,Z7818,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4760,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z5315 u100 100),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u57 Z2093 57),Z6837,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,Z7376,Z3318,Z3318⟩⟩,⟨⟨Z514,Z4890,Z514,Z514⟩,⟨(R u28 Z1302 28),(R Z5444 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6925,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,Z7549,Z3591,Z3591⟩⟩,⟨⟨(R Z673 u30 30),(R Z5076 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5676 u100 100),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2619,Z7038,Z2619,Z2619⟩,⟨Z3818,Z7717,Z3818,Z3818⟩⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z5180 u120 120),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z1899,(R Z5843 u112 112),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7243,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4339,Z7839,Z4339,Z4339⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4785,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R Z5354 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6866,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3382,Z7425,Z3382,Z3382⟩⟩,⟨⟨Z551,(R Z4925 u100 100),Z551,Z551⟩,⟨Z1367,Z5467,Z1367,Z1367⟩,⟨(R u63 Z2411 63),Z6943,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3651,Z7608,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R Z5095 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5719,Z1724,Z1724⟩,⟨Z2655,Z7077,Z2655,Z2655⟩,⟨Z3868,Z7776,Z3868,Z3868⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5211,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1951,Z6731,Z1951,Z1951⟩,⟨(R u54 Z2879 54),Z7271,(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R (R Z4501 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5217,Z971,Z971⟩,⟨(R Z1973 u118 118),Z6749,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,Z7276,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),Z4791,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5360 u100 100) u120 120),Z1129,Z1129⟩,⟨Z2194,Z6874,Z2194,Z2194⟩,⟨Z3413,Z7439,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z556 28),Z4943,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1385,(R Z5474 u112 112),Z1385,Z1385⟩,⟨Z2438,Z6960,Z2438,Z2438⟩,⟨Z3665,Z7623,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),(R Z5103 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u97 Z1744 97),(R Z5732 u112 112),(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨Z2661,Z7098,Z2661,Z2661⟩,⟨Z3883,Z7781,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z141,Z4635,Z141,Z141⟩,⟨(R u28 Z988 28),Z5262,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2010 71),Z6785,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4810 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z5384,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,Z6890,Z2233,Z2233⟩,⟨Z3470,Z7466,Z3470,Z3470⟩⟩,⟨⟨Z583,Z5008,Z583,Z583⟩,⟨Z1461,(R Z5500 u120 120),Z1461,Z1461⟩,⟨(R (R Z2480 u46 46) u64 64),Z6987,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3722,Z7657,Z3722,Z3722⟩⟩,⟨⟨(R u32 Z770 32),Z5140,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1819,(R Z5770 u112 112),Z1819,Z1819⟩,⟨(R Z2691 u60 60),Z7166,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z4099,Z7804,Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R Z1020 u92 92),Z5288,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2053,Z6813,Z2053,Z2053⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7344,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z479,(R Z4865 u120 120),Z479,Z479⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5409 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2257,Z6911,Z2257,Z2257⟩,⟨Z3547,Z7490,Z3547,Z3547⟩⟩,⟨⟨Z635,(R Z5061 u100 100),Z635,Z635⟩,⟨(R u63 (R u32 Z1563 32) 63),(R Z5657 u100 100),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2584 u58 58),Z7021,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3773,Z7702,Z3773,Z3773⟩⟩,⟨⟨(R u1 Z823 1),Z5161,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,(R Z5804 u120 120),Z1835,Z1835⟩,⟨(R (R Z2769 u118 118) u125 125),Z7218,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4223,Z7826,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4768,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R Z5320 u112 112),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z6853,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,Z7388,Z3341,Z3341⟩⟩,⟨⟨Z525,Z4906,Z525,Z525⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5449 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2339,Z6931,Z2339,Z2339⟩,⟨Z3614,Z7584,Z3614,Z3614⟩⟩,⟨⟨Z679,(R Z5081 u112 112),Z679,Z679⟩,⟨(R u97 (R u65 Z1692 65) 97),(R (R Z5689 u100 100) u112 112),(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,⟨Z3826,Z7726,Z3826,Z3826⟩⟩,⟨⟨Z935,(R Z5196 u100 100),Z935,Z935⟩,⟨(R u97 Z1908 97),(R Z5857 u120 120),(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨(R u63 Z2833 63),Z7259,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4379,Z7846,Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4543 u120 120),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z976,(R Z5247 u100 100),Z976,Z976⟩,⟨Z1977,Z6759,Z1977,Z1977⟩,⟨Z2897,Z7283,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),Z4795,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6878,Z2207,Z2207⟩,⟨Z3427,Z7443,Z3427,Z3427⟩⟩,⟨⟨Z561,(R Z4949 u120 120),Z561,Z561⟩,⟨(R Z1390 u92 92),(R Z5478 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6969,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3691,Z7629,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z733 71),Z5109,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z5740 u120 120),Z1765,Z1765⟩,⟨Z2665,Z7119,Z2665,Z2665⟩,⟨Z3979,Z7789,Z3979,Z3979⟩⟩⟩,⟨⟨⟨Z164,(R Z4659 u112 112),Z164,Z164⟩,⟨Z997,Z5268,Z997,Z997⟩,⟨(R u71 Z2018 71),Z6790,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7303,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z4840 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5390 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2239,Z6895,Z2239,Z2239⟩,⟨Z3498,Z7472,Z3498,Z3498⟩⟩,⟨⟨(R Z593 u92 92),(R Z5018 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1484,(R Z5539 u120 120),Z1484,Z1484⟩,⟨(R Z2530 u33 33),Z6991,(R Z2530 u33 33),(R Z2530 u33 33)⟩,⟨Z3737,Z7669,Z3737,Z3737⟩⟩,⟨⟨Z780,Z5144,Z780,Z780⟩,⟨Z1823,Z5779,Z1823,Z1823⟩,⟨(R u124 Z2701 124),Z7179,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4123,Z7810,Z4123,Z4123⟩⟩⟩,⟨⟨⟨Z270,Z4751,Z270,Z270⟩,⟨Z1044,(R (R Z5295 u112 112) u120 120),Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u120 120),Z6817,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u63 Z3229 63),Z7350,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4873 u120 120),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u121 Z1265 121),Z5422,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2272,Z6917,Z2272,Z2272⟩,⟨Z3564,Z7518,Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5065,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R Z1600 u96 96),(R (R Z5665 u100 100) u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2602,Z7025,Z2602,Z2602⟩,⟨Z3784,Z7707,Z3784,Z3784⟩⟩,⟨⟨Z885,Z5168,Z885,Z885⟩,⟨Z1839,(R Z5818 u112 112),Z1839,Z1839⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7225,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4255,Z7830,Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4773,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1086 54),(R Z5324 u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2145,Z6857,Z2145,Z2145⟩,⟨Z3355,Z7394,Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4912,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1344 28),Z5456,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6935,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3633,Z7599,Z3633,Z3633⟩⟩,⟨⟨(R Z699 u94 94),(R Z5085 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u97 (R u65 Z1700 65) 97),(R Z5698 u100 100),(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨Z2642,Z7064,Z2642,Z2642⟩,⟨Z3835,Z7731,Z3835,Z3835⟩⟩,⟨⟨Z942,Z5200,Z942,Z942⟩,⟨(R Z1921 u69 69),Z6716,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2864,Z7263,Z2864,Z2864⟩,⟨Z4403,Z7850,Z4403,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R Z5252 u100 100),Z980,Z980⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4802,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5374,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2216,Z6882,Z2216,Z2216⟩,⟨Z3445,Z7456,Z3445,Z3445⟩⟩,⟨⟨(R u28 Z565 28),Z4961,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5485 u120 120),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2459,Z6976,Z2459,Z2459⟩,⟨Z3708,Z7635,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),(R Z5129 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1789 u33 33),(R Z5754 u112 112),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2672,Z7127,Z2672,Z2672⟩,⟨Z4031,Z7795,Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4683 u120 120),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1003,Z5273,Z1003,Z1003⟩,⟨(R u71 Z2023 71),Z6799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7334,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z450,Z4849,Z450,Z450⟩,⟨(R u32 Z1200 32),(R Z5394 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2243,Z6899,Z2243,Z2243⟩,⟨Z3505,Z7481,Z3505,Z3505⟩⟩,⟨⟨(R Z598 u92 92),(R Z5026 u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5556 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7005,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,Z7680,Z3756,Z3756⟩⟩,⟨⟨(R Z806 u112 112),Z5151,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1827,Z5791,Z1827,Z1827⟩,⟨(R u54 Z2726 54),Z7193,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z4159,Z7814,Z4159,Z4159⟩⟩⟩,⟨⟨⟨Z293,Z4757,Z293,Z293⟩,⟨Z1053,Z5303,Z1053,Z1053⟩,⟨Z2083,Z6832,Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7367,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R Z4883 u112 112),Z493,Z493⟩,⟨Z1288,Z5426,Z1288,Z1288⟩,⟨Z2295,Z6921,Z2295,Z2295⟩,⟨Z3581,Z7542,Z3581,Z3581⟩⟩,⟨⟨Z654,Z5069,Z654,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5672 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7031,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3795,Z7714,Z3795,Z3795⟩⟩,⟨⟨Z905,(R Z5174 u112 112),Z905,Z905⟩,⟨(R Z1894 u33 33),(R Z5838 u112 112),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7239,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4303 u120 120),Z7834,(R Z4303 u120 120),(R Z4303 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5337 u120 120),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z6861,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z7418,Z3373,Z3373⟩⟩,⟨⟨Z546,Z4917,Z546,Z546⟩,⟨(R u28 Z1350 28),Z5464,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2404 63),Z6940,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3645,Z7604,Z3645,Z3645⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5092,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u97 Z1706 97),(R Z5714 u120 120),(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨Z2647,Z7073,Z2647,Z2647⟩,⟨Z3854,Z7772,Z3854,Z3854⟩⟩,⟨⟨Z952,Z5204,Z952,Z952⟩,⟨Z1928,Z6725,Z1928,Z1928⟩,⟨(R (R Z2875 u120 120) u127 127),Z7267,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4489 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4611 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),Z5258,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),Z6777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7294,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4806 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5378,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z6886,Z2224,Z2224⟩,⟨Z3454,Z7461,Z3454,Z3454⟩⟩,⟨⟨Z576,(R Z4994 u100 100),Z576,Z576⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5494,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6983,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,Z7653,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z749 71),(R Z5133 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u97 Z1803 97),(R Z5761 u112 112),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨Z2685,Z7157,Z2685,Z2685⟩,⟨Z4063,Z7800,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4711 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1012,Z5281,Z1012,Z1012⟩,⟨Z2042,Z6807,Z2042,Z2042⟩,⟨(R u121 Z3058 121),Z7339,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,Z4859,Z459,Z459⟩,⟨(R Z1229 u96 96),Z5403,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2249,Z6906,Z2249,Z2249⟩,⟨Z3519,Z7485,Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z5044 u120 120),Z621,Z621⟩,⟨Z1553,(R Z5581 u120 120),Z1553,Z1553⟩,⟨(R u54 Z2566 54),Z7010,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3760,Z7698,Z3760,Z3760⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5157,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1831,(R Z5798 u112 112),Z1831,Z1831⟩,⟨Z2761,Z7198,Z2761,Z2761⟩,⟨Z4195,Z7820,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4761 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5316,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u57 Z2095 57),Z6848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩,⟨⟨Z515,(R Z4891 u120 120),Z515,Z515⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5445 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6926,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3593,Z7557,Z3593,Z3593⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5077,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),(R (R Z5677 u100 100) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2620,Z7042,Z2620,Z2620⟩,⟨Z3821,Z7719,Z3821,Z3821⟩⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z5183,(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z1900,(R (R Z5844 u112 112) u120 120),Z1900,Z1900⟩,⟨Z2825,Z7244,Z2825,Z2825⟩,⟨(R Z4343 u112 112),Z7841,(R Z4343 u112 112),(R Z4343 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4787 u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5355 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6867,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3385,Z7433,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z552 28),Z4927,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1378,Z5468,Z1378,Z1378⟩,⟨(R u63 Z2413 63),Z6945,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3652,Z7613,Z3652,Z3652⟩⟩,⟨⟨(R u7 Z713 7),Z5096,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R Z5722 u120 120),Z1726,Z1726⟩,⟨Z2657,Z7078,Z2657,Z2657⟩,⟨Z3875,Z7777,Z3875,Z3875⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z5212,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1954,Z6732,Z1954,Z1954⟩,⟨(R u54 Z2881 54),Z7272,(R u54 Z2881 54),(R u54 Z2881 54)⟩,(R (R Z4503 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4535,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z972 28),Z5218,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6755,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2890 54),Z7277,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4792 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5364,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z6875,Z2196,Z2196⟩,⟨Z3422,Z7440,Z3422,Z3422⟩⟩,⟨⟨Z557,Z4944,Z557,Z557⟩,⟨Z1386,Z5475,Z1386,Z1386⟩,⟨Z2440,Z6962,Z2440,Z2440⟩,⟨Z3670,Z7625,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),Z5105,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u97 Z1746 97),(R Z5734 u112 112),(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨Z2662,Z7103,Z2662,Z2662⟩,⟨Z3884,Z7785,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z156,(R Z4639 u120 120),Z156,Z156⟩,⟨Z989,Z5263,Z989,Z989⟩,⟨(R u71 Z2012 71),Z6786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4823 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z5385,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z6892,Z2236,Z2236⟩,⟨Z3472,Z7467,Z3472,Z3472⟩⟩,⟨⟨Z585,(R Z5009 u120 120),Z585,Z585⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5503 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z6988,Z2507,Z2507⟩,⟨Z3729,Z7658,Z3729,Z3729⟩⟩,⟨⟨Z771,(R Z5141 u112 112),Z771,Z771⟩,⟨Z1820,(R (R Z5771 u112 112) u120 120),Z1820,Z1820⟩,⟨(R Z2692 u60 60),Z7167,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z4103,Z7806,Z4103,Z4103⟩⟩⟩,⟨⟨⟨Z267,(R Z4739 u100 100),Z267,Z267⟩,⟨(R Z1021 u92 92),(R Z5289 u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2055,Z6814,Z2055,Z2055⟩,⟨(R u124 Z3105 124),Z7346,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z482,Z4868,Z482,Z482⟩,⟨Z1235,(R Z5412 u120 120),Z1235,Z1235⟩,⟨Z2260,Z6912,Z2260,Z2260⟩,⟨Z3550,Z7496,Z3550,Z3550⟩⟩,⟨⟨Z641,Z5062,Z641,Z641⟩,⟨(R u63 Z1566 63),(R Z5659 u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2589,Z7022,Z2589,Z2589⟩,⟨Z3776,Z7703,Z3776,Z3776⟩⟩,⟨⟨Z864,(R Z5162 u120 120),Z864,Z864⟩,⟨Z1836,(R Z5808 u120 120),Z1836,Z1836⟩,⟨(R (R Z2770 u118 118) u125 125),Z7220,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4227 u112 112),Z7827,(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4769,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨(R u121 (R u97 Z2123 97) 121),Z6854,(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,⟨Z3351,Z7389,Z3351,Z3351⟩⟩,⟨⟨Z526,(R Z4909 u100 100),Z526,Z526⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5451 u100 100) u120 120),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6932,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3615,Z7586,Z3615,Z3615⟩⟩,⟨⟨Z680,Z5082,Z680,Z680⟩,⟨(R u97 (R u65 Z1694 65) 97),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨Z2633,Z7059,Z2633,Z2633⟩,⟨Z3830,Z7727,Z3830,Z3830⟩⟩,⟨⟨Z938,Z5197,Z938,Z938⟩,⟨(R u97 Z1909 97),(R Z5863 u120 120),(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨(R u63 Z2836 63),Z7260,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4387,Z7847,Z4387,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4567,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5248 u100 100),Z977,Z977⟩,⟨(R u7 Z1981 7),Z6760,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2903 u64 64),Z7284,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4796 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5369,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z6879,Z2210,Z2210⟩,⟨Z3428,Z7453,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z562 28),Z4952,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1391 u92 92),(R Z5481 u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6971,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3692,Z7630,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z736 71),(R Z5112 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z5744 u120 120),Z1773,Z1773⟩,⟨Z2666,Z7120,Z2666,Z2666⟩,⟨Z3983,Z7791,Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4663 u112 112) u120 120),Z165,Z165⟩,⟨Z999,(R Z5270 u112 112),Z999,Z999⟩,⟨(R u71 Z2019 71),Z6791,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7323,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4842 u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨Z2240,Z6896,Z2240,Z2240⟩,⟨Z3500,Z7473,Z3500,Z3500⟩⟩,⟨⟨(R Z595 u92 92),Z5021,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1485,(R Z5544 u112 112),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z7002,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,Z7672,Z3739,Z3739⟩⟩,⟨⟨Z785,(R Z5145 u120 120),Z785,Z785⟩,⟨Z1824,(R Z5780 u120 120),Z1824,Z1824⟩,⟨(R u124 Z2707 124),Z7185,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z4127,Z7811,Z4127,Z4127⟩⟩⟩,⟨⟨⟨Z287,Z4752,Z287,Z287⟩,⟨Z1046,Z5298,Z1046,Z1046⟩,⟨(R (R Z2080 u112 112) u120 120),Z6825,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u63 Z3231 63),Z7362,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4876 u112 112),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u121 Z1268 121),Z5423,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2278 124),Z6918,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3569,Z7535,Z3569,Z3569⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5066 u112 112),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5666 u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7026,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3787,Z7708,Z3787,Z3787⟩⟩,⟨⟨Z887,(R Z5169 u120 120),Z887,Z887⟩,⟨Z1871,(R (R Z5820 u112 112) u120 120),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7226,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4259,Z7831,Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4774,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5332,Z1088,Z1088⟩,⟨Z2151,Z6858,Z2151,Z2151⟩,⟨Z3357,Z7396,Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4913,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1346 28),(R Z5457 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2347 u125 125),Z6937,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3635,Z7601,Z3635,Z3635⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5088,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u97 (R u65 Z1701 65) 97),(R (R Z5699 u100 100) u120 120),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨Z2643,Z7068,Z2643,Z2643⟩,⟨Z3837,Z7732,Z3837,Z3837⟩⟩,⟨⟨Z943,(R Z5201 u112 112),Z943,Z943⟩,⟨Z1924,Z6718,Z1924,Z1924⟩,⟨(R (R Z2872 u120 120) u127 127),Z7264,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z4407,Z7851,Z4407,Z4407⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4595 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z981 28),(R Z5253 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),Z6771,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7288,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5375 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z6883,Z2219,Z2219⟩,⟨Z3449,Z7457,Z3449,Z3449⟩⟩,⟨⟨(R u28 Z566 28),(R Z4963 u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5488 u112 112),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2461,Z6978,Z2461,Z2461⟩,⟨Z3710,Z7636,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),(R Z5130 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z5755,Z1790,Z1790⟩,⟨Z2673,Z7141,Z2673,Z2673⟩,⟨(R Z4039 u120 120),Z7796,(R Z4039 u120 120),(R Z4039 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4695,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1006,(R Z5274 u120 120),Z1006,Z1006⟩,⟨Z2024,Z6801,Z2024,Z2024⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7336,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z452,(R Z4852 u112 112),Z452,Z452⟩,⟨Z1205,(R Z5397 u112 112),Z1205,Z1205⟩,⟨Z2244,Z6900,Z2244,Z2244⟩,⟨Z3506,Z7482,Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z5029 u112 112),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5566 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u97 Z2547 97) 121),Z7006,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3757,Z7682,Z3757,Z3757⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z5152,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1828,(R Z5793 u120 120),Z1828,Z1828⟩,⟨Z2732,Z7194,Z2732,Z2732⟩,⟨(R Z4163 u112 112),Z7815,(R Z4163 u112 112),(R Z4163 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4758,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1058,(R Z5304 u120 120),Z1058,Z1058⟩,⟨(R u57 Z2086 57),Z6834,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7372,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4886 u112 112) u120 120),Z499,Z499⟩,⟨(R u28 Z1290 28),(R Z5428 u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2310,Z6923,Z2310,Z2310⟩,⟨Z3585,Z7547,Z3585,Z3585⟩⟩,⟨⟨Z657,(R Z5070 u120 120),Z657,Z657⟩,⟨(R Z1605 u127 127),(R (R Z5673 u100 100) u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7033,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3799,Z7715,Z3799,Z3799⟩⟩,⟨⟨Z908,(R (R Z5175 u112 112) u120 120),Z908,Z908⟩,⟨(R Z1897 u33 33),(R Z5839 u112 112),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7240,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4315,Z7835,Z4315,Z4315⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4781 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5352 u100 100),Z1108,Z1108⟩,⟨Z2166,Z6864,Z2166,Z2166⟩,⟨Z3375,Z7419,Z3375,Z3375⟩⟩,⟨⟨Z547,(R Z4918 u120 120),Z547,Z547⟩,⟨(R u28 Z1351 28),Z5465,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u63 Z2407 63),Z6941,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3647,Z7605,Z3647,Z3647⟩⟩,⟨⟨Z705,Z5093,Z705,Z705⟩,⟨Z1712,Z5717,Z1712,Z1712⟩,⟨Z2649,Z7074,Z2649,Z2649⟩,⟨Z3861,Z7773,Z3861,Z3861⟩⟩,⟨⟨Z961,(R Z5205 u120 120),Z961,Z961⟩,⟨Z1931,Z6727,Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),Z7268,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4623 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z985 28),Z5259,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1996 7),Z6779,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7295,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4807,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5379 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2225,Z6887,Z2225,Z2225⟩,⟨Z3456,Z7463,Z3456,Z3456⟩⟩,⟨⟨Z577,(R (R Z4995 u100 100) u112 112),Z577,Z577⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5495,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6984,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3716,Z7654,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5135 u100 100) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u97 Z1805 97),Z5762,(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨(R Z2687 u60 60),Z7158,(R Z2687 u60 60),(R Z2687 u60 60)⟩,⟨Z4079,Z7801,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1015,(R Z5282 u120 120),Z1015,Z1015⟩,⟨Z2044,Z6809,Z2044,Z2044⟩,⟨(R u121 Z3059 121),Z7340,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,Z4860,Z460,Z460⟩,⟨(R (R Z1230 u96 96) u120 120),Z5404,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2251,Z6908,Z2251,Z2251⟩,⟨Z3521,Z7486,Z3521,Z3521⟩⟩,⟨⟨Z625,(R Z5051 u120 120),Z625,Z625⟩,⟨(R u32 Z1554 32),(R Z5653 u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u54 Z2572 54),Z7012,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3762,Z7699,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5158 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R (R Z5799 u112 112) u120 120),Z1832,Z1832⟩,⟨Z2764,Z7199,Z2764,Z2764⟩,⟨Z4199,Z7823,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4762,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u69 69),Z5317,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2112 121),Z6849,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,Z7378,Z3322,Z3322⟩⟩,⟨⟨Z517,(R Z4895 u120 120),Z517,Z517⟩,⟨Z1322,(R Z5446 u100 100),Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z6927,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3595,Z7561,Z3595,Z3595⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5078,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5680 u100 100) u112 112),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2623,Z7044,Z2623,Z2623⟩,⟨Z3823,Z7723,Z3823,Z3823⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5184 u120 120),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u97 Z1902 97),(R (R Z5847 u112 112) u120 120),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2826,Z7247,Z2826,Z2826⟩,⟨Z4347,Z7843,Z4347,Z4347⟩⟩⟩,⟨⟨⟨Z334,Z4788,Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5356 u100 100) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6868,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3386,Z7435,Z3386,Z3386⟩⟩,⟨⟨Z553,(R Z4934 u120 120),Z553,Z553⟩,⟨Z1379,Z5469,Z1379,Z1379⟩,⟨(R u63 Z2418 63),Z6953,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3653,Z7614,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z714 7),Z5097,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5725 u112 112),Z1729,Z1729⟩,⟨Z2658,Z7079,Z2658,Z2658⟩,⟨Z3880,Z7778,Z3880,Z3880⟩⟩,⟨⟨(R Z968 u67 67),Z5213,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1957,Z6733,Z1957,Z1957⟩,⟨(R u54 Z2882 54),Z7273,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33480 ok33480)
