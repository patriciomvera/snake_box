import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28315 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 981886979388424232) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 954875279242330188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411765419) (lf 828755800259641370) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1138699) (lf 1026930675532202056) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 837764095133827116) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996997) (lf 1035953265466703968) (lf 5167996997) (lf 5167996997)) (node (lf 16577847519) (lf 127555698196516) (lf 16577847519) (lf 16577847519))) (node (node (lf 14027202705) (lf 8633913979596758794264) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 100063074844726) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (node (lf 3211569) (lf 1900728) (lf 3211569) (lf 3211569))) (node (node (lf 1261025489527685140) (lf 8043618171436002656284) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466155454618) (lf 1053944575440011322) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 104463537258516) (lf 7181492323) (lf 7181492323)) (lf 3539315))) (node (node (node (lf 1597575) (lf 94567060471852) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 1035937872303685672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023109831) (lf 1053954470507790412) (lf 127008023109831) (lf 127008023109831)) (node (lf 630829) (lf 108861986488346) (lf 630829) (lf 630829))) (node (node (lf 95118293082253) (lf 1053958870097805396) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 8486403088396713525292) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 128650914431082) (lf 5436465223) (lf 5436465223)) (node (lf 3211529) (lf 122056931524646) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 918817894384107544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 963870383332311094) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 7010483400919983849484) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506497) (lf 111063828348996) (lf 3506497) (lf 3506497))) (node (node (lf 828750302635262088) (lf 8486457122796149047324) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292335) (lf 117654187327552) (lf 12819292335) (lf 12819292335)) (node (lf 1603336999258325028) (lf 6493974572352735019030) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 128652189450247))) (node (node (node (lf 9463472261) (lf 100064887242806) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 1026938369496236072) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 1035944470044786772) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 96767761055776) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 9060679776) (lf 1302673) (lf 1302673)) (node (lf 3288702989) (lf 954857686519414828) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 1044923083607244808) (lf 14966972615) (lf 14966972615)) (node (lf 3227925) (lf 130853293113386) (lf 3227925) (lf 3227925))) (node (node (lf 10268876933) (lf 774704900767809564) (lf 10268876933) (lf 10268876933)) (node (lf 12349489300) (lf 1053942376416755766) (lf 12349489300) (lf 12349489300)) (node (lf 1558297154224275482) (lf 127555697999884) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342667) (lf 15570878534) (lf 3342667) (lf 3342667))) (node (node (lf 8043492070650799079562) (lf 1035913683719208988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 125351842578496) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 828759098526138390) (lf 128108608643239) (lf 128108608643239)) (lf 981868290979348504))) (node (node (node (lf 1237127) (lf 125353386082368) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 128650377510952) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 1035945570093285462) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986667575) (lf 114359947362336) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 774702701744554008) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8486529189186280128556) (lf 4228243499) (lf 4228243499)) (node (lf 114912791167120) (lf 107761266884616) (lf 114912791167120) (lf 114912791167120)) (node (lf 3178785) (lf 114361021104176) (lf 3178785) (lf 3178785))) (node (node (lf 100615985504407) (lf 7822194192156302082076) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 954865383100809274) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 84672327663636) (lf 52232909938767) (lf 52232909938767)) (lf 3318163)) (node (node (lf 87971467575444) (lf 94566053412904) (lf 87971467575444) (lf 87971467575444)) (node (lf 117111747289283) (lf 1026930672914923592) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 1044946174291296278) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85771235622940)))) (node (node (node (node (lf 548875) (lf 128651921014824) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 102262098051112) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 963882478497087564) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857655943338) (lf 7305703371390492999706) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 614411) (lf 109960223391816) (lf 614411) (lf 614411)) (node (lf 10920688686960707141640) (lf 837764096744439852) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5167947789) (lf 126451354222688) (lf 5167947789) (lf 5167947789)) (node (lf 135255903944894) (lf 114360215797796) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1812111379) (lf 1026904284635594776) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 7822338321638029361206) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647172) (lf 7453160222693544607756) (lf 186922681647172) (lf 186922681647172)) (node (lf 3473719) (lf 7453376422963449479230) (lf 3473719) (lf 3473719))) (node (node (lf 88520954929289) (lf 837755300114546716) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244535) (lf 954875276826345536) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 107762072190996) (lf 15772459235) (lf 15772459235)) (lf 3424633))) (node (node (node (lf 1335443) (lf 1053936880133685292) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 112156629106728) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486466157489772093574) (lf 963886876006727764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503521126143398363182) (lf 114359544709146) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479093893) (lf 1026938371845161046) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 7896125292435443646508) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 76974940848136) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 96768432144426) (lf 3195149) (lf 3195149))) (node (node (lf 46731190509573) (lf 954846691403137048) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466531) (lf 981884782378696758) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 7674566187574735667212) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195205) (lf 15570862148) (lf 3195205) (lf 3195205))) (node (node (lf 85231410240267290920763402) (lf 963856090218020892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 117655797940288) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 87970996813846) (lf 128108474179749) (lf 128108474179749)) (lf 774702707851493400))) (node (node (node (lf 10000375941) (lf 963872583899070522) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1026940568519524392) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 116556286525524) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023635) (lf 7305766425083811184672) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 125353386246244) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 963864885774172204) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 7305658325498614562824) (lf 53331750412361) (lf 53331750412361)) (node (lf 3277079) (lf 12349472816) (lf 3277079) (lf 3277079))) (node (node (lf 14295474325) (lf 918820090991149084) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 102262098100282) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 8781541968785162420236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342673) (lf 8191291228506517274698) (lf 3342673) (lf 3342673))) (node (node (lf 1286173) (lf 85769960947740) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 128650377510976) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 12349259798) (lf 135805324288199) (lf 135805324288199)) (lf 1026904287253135384))) (node (node (node (lf 40134926082057) (lf 9060614208) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 7379517379178834346028) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 1026940568519573594) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781975) (lf 15570567200) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 1053925882802274328) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 8634112148975479734316) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7674755336560062316552) (lf 6107603027) (lf 6107603027)) (node (lf 3195173) (lf 130853695766576) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145171) (lf 8412490002516081475612) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8412697184591615311930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070879) (lf 7305631310497920057364) (lf 14967070879) (lf 14967070879)) (lf 3490145)) (node (node (lf 1302559) (lf 918834384642424872) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8634103157169387765832) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 15570485270) (lf 128108608659657) (lf 128108608659657)) (lf 981870490002604060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94562295316491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 117653516058664) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 112157703012428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 876645) (lf 936849887898239002) (lf 876645) (lf 876645))) (node (node (lf 1663115) (lf 112159246516300) (lf 1663115) (lf 1663115)) (node (lf 1333091880732491784) (lf 981879282807078956) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724033677) (lf 8053981280) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260675) (lf 96768163708966) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 7527172385566955733016) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 918834387595395126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 6125012663782550487052) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440955) (lf 114361960628286) (lf 3440955) (lf 3440955))) (node (node (lf 101715631349909) (lf 85769423683612) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356211743) (lf 112157702848576) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 114359142055956) (lf 15504007363) (lf 15504007363)) (lf 3539321))) (node (node (node (lf 872488965) (lf 963870384875814966) (lf 872488965) (lf 872488965)) (node (lf 88521290481808) (lf 112158239719464) (lf 88521290481808) (lf 88521290481808)) (node (lf 40136939708425) (lf 981901275053113428) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 90170691190816) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 119855828041818) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 8486421102795223040044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 6493929528659879837704) (lf 7449862223) (lf 7449862223)) (node (lf 3162383) (lf 7453376411968333201450) (lf 3162383) (lf 3162383))) (node (node (lf 86321931657363) (lf 83570400690200) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 100063611977782) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 7453250294686092181516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591))) (node (node (lf 102815008792731) (lf 1035913683048071196) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 119854821228608) (lf 175926222913568) (lf 175926222913568)) (node (lf 127558718357668) (lf 7305649325995941199894) (lf 127558718357668) (lf 127558718357668)) (lf 837753102903230488))) (node (node (node (lf 13221666949) (lf 102263641997370) (lf 13221666949) (lf 13221666949)) (node (lf 55528088969221) (lf 126450683084840) (lf 55528088969221) (lf 55528088969221)) (node (lf 8560226109437932765320) (lf 1026938369496318038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 128652189499498) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 8634058105779951190060) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192777) (lf 1044928581165465608) (lf 62128917192777) (lf 62128917192777)) (node (lf 3522841) (lf 104465416306736) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 1026906483658653724) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 918836585008037946) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489244826) (lf 15570403340) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490133) (lf 130855440597066) (lf 3490133) (lf 3490133))) (node (node (lf 18143888187405) (lf 918828887084204072) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 918844282663174216) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 7453367393773962166294) (lf 131407143526567) (lf 131407143526567)) (lf 83571944325144))) (node (node (node (lf 84122371432581) (lf 918844284475113544) (lf 84122371432581) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924214) (lf 91270471270436) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715085) (lf 774702705234247704) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1053936878858616876) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 122054918258696) (lf 5839151123) (lf 5839151123)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863))) (node (node (lf 7896026202252887867526) (lf 6863008536317934354460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416630936) (lf 102262098362426) (lf 12416630936) (lf 12416630936)) (node (lf 53332689952801) (lf 7305676346494193844244) (lf 53332689952801) (lf 53332689952801)) (lf 3457383)) (node (node (lf 6375612447) (lf 1053942375476805672) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 1053952271484534856) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 7010483408616565243930) (lf 128108541542600) (lf 128108541542600)) (lf 85770967646236)))) (node (node (node (node (lf 1335429) (lf 918828891312324652) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 128649974513704) (lf 53328528777241) (lf 53328528777241)) (node (lf 118211393167559) (lf 1026932872743518284) (lf 118211393167559) (lf 118211393167559)) (node (lf 925773) (lf 7305793443383040573466) (lf 925773) (lf 925773))) (node (node (lf 81000833945388945089052676) (lf 112159246647372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1053936877918748716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 1053967665184194660) (lf 112713499443340) (lf 112713499443340)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 7896125281440327368728) (lf 12013723795) (lf 12013723795)) (node (lf 11879678096) (lf 954863184077553718) (lf 11879678096) (lf 11879678096)) (node (lf 117112082825364) (lf 7453178237092054122508) (lf 117112082825364) (lf 117112082825364)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 900805694897848348) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309471) (lf 1035944469373550656) (lf 105015911309471) (lf 105015911309471)) (node (lf 8634112179769926238370) (lf 7010456384819777716246) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 1035927978913873974) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 116555749425192) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142137864) (lf 116556286394452) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129856716849) (lf 1044926383752790048) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 128651921014880) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 7896161321232462676012) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 84671522357256) (lf 16040730831) (lf 16040730831)) (node (lf 3293455) (lf 111062083518506) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 1026904285978066968) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606357) (lf 1026920778652483638) (lf 12416606357) (lf 12416606357)) (node (lf 9076798001593970114710) (lf 96766418878476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3342663) (lf 114362497499206) (lf 3342663) (lf 3342663))) (node (node (lf 120409073885339) (lf 8486529180390187106332) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 7516979264) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 6494019608349008805910) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 918817896196046872))) (node (node (node (lf 188423) (lf 116557561364544) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 1053967664244621352) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 8634103164865969160278) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 8191246169420499304480) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 8412417942723020161048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1035922479141093420) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 127555697967112) (lf 114912858317001) (lf 114912858317001)) (node (lf 3277083) (lf 7674737344151785357360) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 6715389547731715719196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 918836586618650682) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 82473304375316) (lf 1826911) (lf 1826911)) (node (lf 3359067) (lf 1071984268622544976) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397525) (lf 94564442800168) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 8412679177889687191624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 108861718052886) (lf 131407143297191) (lf 131407143297191)) (lf 819740903416971292))) (node (node (node (lf 7379382255801213173892) (lf 109960223260744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 819749698234925100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1035947769116541018) (lf 1679437) (lf 1679437)) (node (lf 2023615) (lf 1044928583044513828) (lf 2023615) (lf 2023615))) (node (node (lf 11879456905) (lf 774702706844860440) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 837769594302578742) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 6124985642184786214924) (lf 14295916691) (lf 14295916691)) (node (lf 3195179) (lf 13960151120) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768341) (lf 819740901605031964) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 1026922977675739194) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556703776) (lf 1044931880505704468) (lf 193520556703776) (lf 193520556703776)) (lf 3482023)) (node (node (lf 4228112407) (lf 900822184887795752) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 954875277631717452) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459499) (lf 8191075029336124031002) (lf 7181459499) (lf 7181459499)) (lf 102263641554984))))) (node (node (node (node (node (lf 286725) (lf 9060483112) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 102261024309288) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 8043744298613848326220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207851638955) (lf 7305676349792728727578) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 106507) (lf 1053952273028038728) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 8412553061706957799468) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1053967664244621408) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847487) (lf 7305766427282834440228) (lf 16577847487) (lf 16577847487))) (node (node (lf 7674638256168252833928) (lf 837753101091291160) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622121) (lf 100063611715638) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 81373255860236) (lf 14698569875) (lf 14698569875)) (node (lf 3309873) (lf 15973417070) (lf 3309873) (lf 3309873))) (node (node (lf 88520954929301) (lf 8412553052910864777244) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466155389082) (lf 102262635364410) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024067) (lf 7305793440084505690132) (lf 6913024067) (lf 6913024067)) (lf 3252619))) (node (node (node (lf 1204363) (lf 1026915282369413164) (lf 1204363) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 1053952271081603112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7896134315035445444742) (lf 1053954471044661324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 8781541976481743814682) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 116557293158484) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 8633977040986658373676) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 7231754255613330292744) (lf 6376005711) (lf 6376005711)) (node (lf 3227913) (lf 15570616358) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 918817894920978456) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 963870383869182006) (lf 3959840787) (lf 3959840787)) (node (lf 65426780905495) (lf 7231844329804901122060) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522881) (lf 1044946177378304068) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 8634031075386093895708) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1026938369496236096) (lf 12819292319) (lf 12819292319)) (node (lf 128108474425541) (lf 828750302432985110) (lf 128108474425541) (lf 128108474425541)) (lf 702645113813434392))) (node (node (node (lf 10000343173) (lf 102263910039610) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 117655261069352) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 1035944470581657684) (lf 128106595147913) (lf 128106595147913)) (node (lf 679987) (lf 891813892027105312) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1053967666190827620) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 963864884700430380) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7231862342004387381256) (lf 16040714439) (lf 16040714439)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391))) (node (node (lf 117108257235077) (lf 819740897712603164) (lf 117108257235077) (lf 117108257235077)) (node (lf 11946721428) (lf 100063612108854) (lf 11946721428) (lf 11946721428)) (node (lf 1558297154224209946) (lf 104463000387596) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178833) (lf 130855172161606) (lf 3178833) (lf 3178833))) (node (node (lf 8043618172539944263818) (lf 1035913684256079900) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 125352379449408) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 96767089967126) (lf 135805726957799) (lf 135805726957799)) (lf 83571944194072))) (node (node (node (lf 1368199) (lf 125351036977163) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 128650914381864) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 1053959968065929302) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023655) (lf 8191291205416773091360) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 83567179005976) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8634103141776224976940) (lf 7449468971) (lf 7449468971)) (node (lf 114912656949392) (lf 1044942874816839688) (lf 114912656949392) (lf 114912656949392)) (node (lf 3211553) (lf 1044949474571059248) (lf 3211553) (lf 3211553))) (node (node (lf 118208171548823) (lf 7895981168451274506268) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 8412679170193105797178) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099727) (lf 6125039689778361270292) (lf 122610245099727) (lf 122610245099727)) (lf 3375457)) (node (node (lf 87971467575436) (lf 837769590141796392) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840311491) (lf 109958679756872) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 114359276273686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 900805696709787676)))) (node (node (node (node (lf 286739) (lf 9060614184) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 102262634922024) (lf 14966579355) (lf 14966579355)) (node (lf 56630687948871) (lf 8634058123372137234508) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207784521898) (lf 7674638252865355120666) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155211) (lf 109958679560203) (lf 1155211) (lf 1155211)) (node (lf 1333091880732508196) (lf 918828887084367916) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082885) (lf 126451891093600) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162371) (lf 15570599972) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 1053925882802470936) (lf 1812127763) (lf 1812127763)) (node (lf 35737416572945) (lf 8412634131997808754742) (lf 35737416572945) (lf 35737416572945)) (node (lf 186922681647124) (lf 7674521151578461880332) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522871) (lf 7674737351848366751806) (lf 3522871) (lf 3522871))) (node (node (lf 101715631349911) (lf 1026906483658850332) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244527) (lf 981896874993221696) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 108861583835156) (lf 15369789635) (lf 15369789635)) (lf 3449251))) (node (node (node (lf 1597587) (lf 94567060602924) (lf 1597587) (lf 1597587)) (node (lf 725166411895472272) (lf 1026932871938015272) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8486466157489704943750) (lf 963886876543598676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943847) (lf 122056126218266) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552835717) (lf 1053959969609433174) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 8043699245025388494892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 6493920521460625080328) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 1044931881982099498) (lf 3244301) (lf 3244301))) (node (node (lf 10182728842672787832836) (lf 8634058094784834912280) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466515) (lf 1026920777310273590) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 87970325725196) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227973) (lf 130855037943876) (lf 3227973) (lf 3227973))) (node (node (lf 85232590831888008332066826) (lf 981870488190664732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 119853210615872) (lf 175926223028256) (lf 175926223028256)) (node (lf 127558718603460) (lf 8191075027137100775446) (lf 127558718603460) (lf 127558718603460)) (lf 774702708119928856))) (node (node (node (lf 11074117765) (lf 102263910301754) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 119854284357672) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035209) (lf 8634058128869695373398) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 126452897808486) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 963864886311043116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 91268592222216) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293463) (lf 127555698294832) (lf 3293463) (lf 3293463))) (node (node (lf 14295408773) (lf 954848888546983964) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 7896107285733515526202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 7674755338759085572108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375445) (lf 1044949476315889738) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236565) (lf 819749693805658152) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 128650914381888) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 127555698081814) (lf 135805324288167) (lf 135805324288167)) (lf 1035911486239457304))) (node (node (node (lf 79790579942186610048679940) (lf 9060679744) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 7527091331768779194412) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509461699) (lf 1035947767908532314) (lf 129206509461699) (lf 129206509461699)) (node (lf 16577781943) (lf 130852622024736) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 83570400231448) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 1035922479812231212) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 1044946173351772168) (lf 5704933443) (lf 5704933443)) (node (lf 3309861) (lf 12752191550) (lf 3309861) (lf 3309861))) (node (node (lf 118209782210711) (lf 8633850931400998748188) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 981886980865081402) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038159) (lf 7674566191972782178324) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 2214846491) (lf 981884780365135912) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 1026930673720262728) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 130851950936086) (lf 128108541542600) (lf 128108541542600)) (lf 1026906486276390940)))) (node (node (node (node (lf 1106053) (lf 94567328645164) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 119852807749672) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 112158239883340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876621) (lf 12349292570) (lf 876621) (lf 876621))) (node (node (lf 1155085) (lf 1026932874287022156) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 94564442964012) (lf 1400875) (lf 1400875)) (node (lf 114362968260804) (lf 1035953266137808996) (lf 114362968260804) (lf 114362968260804)) (node (lf 3318163) (lf 1044931881713664038) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 8412616101106624823320) (lf 12013707411) (lf 12013707411)) (node (lf 11879694508) (lf 954863183003811894) (lf 11879694508) (lf 11879694508)) (node (lf 14295908548) (lf 6272586616372495335436) (lf 14295908548) (lf 14295908548)) (node (lf 3506491) (lf 15570812990) (lf 3506491) (lf 3506491))) (node (node (lf 101715094446217) (lf 85769960554524) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576148527) (lf 963886874261880896) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 15570468884) (lf 15504007331) (lf 15504007331)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 981884783385329718) (lf 1409359877) (lf 1409359877)) (node (lf 88521156264080) (lf 116554675683368) (lf 88521156264080) (lf 88521156264080)) (node (lf 44535120453641) (lf 1026937269984690260) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 828753601639006240) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 119856096542810) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 8633995055385167888428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 82472499068936) (lf 14027448523) (lf 14027448523)) (node (lf 3211535) (lf 7674737340853250474026) (lf 3211535) (lf 3211535))) (node (node (lf 10268876947) (lf 83570937561112) (lf 10268876947) (lf 10268876947)) (node (lf 12550824099) (lf 8486529194683838267446) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951382) (lf 93467883945996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227975) (lf 8191264204709729747014) (lf 3227975) (lf 3227975))) (node (node (lf 120407194837147) (lf 1053928081825988636) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 125351037239360) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455)) (lf 83571943931928))) (node (node (node (lf 13221798021) (lf 109960223064128) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 128649974775848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044945627757707400) (lf 1053959967663194198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 135255098540210) (lf 107762877497376) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433759) (lf 9060679792) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 981879284283686956) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750363153) (lf 96766150443016) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162395) (lf 1044939578966261808) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 1053928081825529884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 8412634134196832010298) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489179290) (lf 130851279847436) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539285) (lf 122059750096976) (lf 3539285) (lf 3539285))) (node (node (lf 1279039888305635348) (lf 954857684640038952) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 918844283200045128) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 7674728322658879438870) (lf 127008828350631) (lf 127008828350631)) (lf 83571944390680))) (node (node (node (lf 110511187370117) (lf 963880280480464968) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 8486322023603420708908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1026940569324912730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3080313) (lf 1044926384021225508) (lf 3080313) (lf 3080313))) (node (node (lf 11879456909) (lf 8412490000317058220056) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 94566053969964) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 15570370568) (lf 14430150867) (lf 14430150867)) (node (lf 3408169) (lf 13289062470) (lf 3408169) (lf 3408169))) (node (node (lf 7896026205551489900678) (lf 7527091322972686172188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 102262635233338) (lf 1531963) (lf 1531963)) (node (lf 193520556818512) (lf 93468420816916) (lf 193520556818512) (lf 193520556818512)) (lf 3285391)) (node (node (lf 2080595991) (lf 100063074762792) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1053952272021405768) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249672) (lf 7305631313796454940698) (lf 15638249672) (lf 15638249672)) (lf 85771236081692)))) (node (node (node (node (lf 1597573) (lf 954857688062918700) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 7516717096) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 1026932873280389196) (lf 127007486189767) (lf 127007486189767)) (node (lf 925741) (lf 7674728324857902694426) (lf 925741) (lf 925741))) (node (node (lf 81000834017446539126980612) (lf 116557293027412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 94565516705836) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968211596) (lf 125352379547748) (lf 114362968211596) (lf 114362968211596)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 918817893310365720) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 954863184614424630) (lf 1466419) (lf 1466419)) (node (lf 14295793812) (lf 7674539165976971395084) (lf 14295793812) (lf 14295793812)) (node (lf 3375425) (lf 8191246189211708604484) (lf 3375425) (lf 3375425))) (node (node (lf 828750302635278484) (lf 7822338307344378200092) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819325111) (lf 1053958868151468096) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 7305604289999667413014) (lf 1876069) (lf 1876069)) (lf 83571943604235))) (node (node (node (lf 2483134469) (lf 100063074762759) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 116556286296104) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 8634103163766457532500) (lf 128106595147973) (lf 128106595147973)) (node (lf 7583965233) (lf 93469226123296) (lf 7583965233) (lf 7583965233))) (node (node (lf 81605370723245044590002182) (lf 128652189450336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 954857685445673004) (lf 3288703019) (lf 3288703019)) (node (lf 13893198023) (lf 6493974564656153624584) (lf 13893198023) (lf 13893198023)) (node (lf 3326223) (lf 114360618450986) (lf 3326223) (lf 3326223))) (node (node (lf 14295408787) (lf 1053925883205468184) (lf 14295408787) (lf 14295408787)) (node (lf 12013838485) (lf 1035927977370370102) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 1044931879968833548) (lf 1794139) (lf 1794139)) (node (lf 3457353) (lf 8191291226307494019142) (lf 3457353) (lf 3457353))) (node (node (lf 102815008776339) (lf 8634103132980131954716) (lf 102815008776339) (lf 102815008776339)) (node (lf 6644392003) (lf 8053850176) (lf 6644392003) (lf 6644392003)) (node (lf 13208400238163494748198) (lf 828755799991205910) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954846692946640920))) (node (node (node (lf 319495) (lf 117656804573248) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 125351842578472) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 1026938370301657174) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 8781541979780278698016) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 8486204919017992585240) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1053936877919010860) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 104462731952136) (lf 114912724066449) (lf 114912724066449)) (node (lf 3391773) (lf 108863462883376) (lf 3391773) (lf 3391773))) (node (node (lf 87421443301523) (lf 6862963500321660567580) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642841255) (lf 8412670162993851039802) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1044917586854330388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391835) (lf 15571075166) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397517) (lf 1026915279751708712) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342723) (lf 963880278936961096) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 1044943975268007958) (lf 135805189808295) (lf 135805189808295)) (lf 837755296490422279))) (node (node (node (lf 900799099506311300) (lf 1026930672914726919) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 837764092986343468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 1053962167089184858) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958111) (lf 7305703376888051138596) (lf 1958111) (lf 1958111))) (node (node (lf 14026940553) (lf 819738701508034584) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 963870381587300406) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7010429357724455305228) (lf 14698602707) (lf 14698602707)) (node (lf 3244331) (lf 127557308973136) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 819740902141902876) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414162721943142426) (lf 1035930176393625658) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 936849887495585812) (lf 1859683) (lf 1859683)) (lf 3359091)) (node (node (lf 6375596055) (lf 918836583665713192) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 8412670172889455689804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 8781370839695903424538) (lf 61030076604459) (lf 61030076604459)) (lf 9060220968))))) (node (node (node (node (node (lf 548869) (lf 125353386082344) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 1026922976333217832) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 963882476886474828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857656139978) (lf 93468823470106) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 221195) (lf 1053952273296474184) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 8633913990591875072044) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448837) (lf 125351842578528) (lf 5436448837) (lf 5436448837)) (node (lf 16577716415) (lf 7674737337554715590692) (lf 16577716415) (lf 16577716415))) (node (node (lf 1204243) (lf 900803493190172696) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 8412616117599299239990) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 828744804203675660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3359031) (lf 1071978769453793374) (lf 3359031) (lf 3359031))) (node (node (lf 84122774184073) (lf 8486340029205837201436) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816283967642) (lf 1026930672914726976) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913024035) (lf 7453367392674450538516) (lf 6913024035) (lf 6913024035)) (lf 3375481))) (node (node (node (lf 1335435) (lf 1053936877918584839) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 109958679560232) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 112158240014412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 7674755346455666966554) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552868493) (lf 116557293224020) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 900814490990870572) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 7453115184498247565320) (lf 7449747535) (lf 7449747535)) (node (lf 3293449) (lf 7010555475006696325162) (lf 3293449) (lf 3293449))) (node (node (lf 46731190509587) (lf 954846690329395224) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499315) (lf 8412697182392592056374) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672326) (lf 7305631306099873546252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 954848890426392604) (lf 32437539397651) (lf 32437539397651)) (node (lf 860289795624386718) (lf 1035945568885194816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425509) (lf 7010483406417541988374) (lf 128108474425509) (lf 128108474425509)) (lf 702645114081869848))) (node (node (node (lf 11074084997) (lf 900822189384204346) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 117655797940264) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 1053958868554301524) (lf 128107132035269) (lf 128107132035269)) (node (lf 1666396739890462770) (lf 12349341728) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 125351842578439) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 90169080578056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))) (node (node (lf 14295441557) (lf 837755296490520604) (lf 14295441557) (lf 14295441557)) (node (lf 12349374612) (lf 981886979388473402) (lf 12349374612) (lf 12349374612)) (node (lf 1558295504352788506) (lf 7674737324360576057356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211601) (lf 1071984267951456326) (lf 3211601) (lf 3211601))) (node (node (lf 8043618171440365453450) (lf 1053928082228723740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 126451354222656) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1044931880639922198) (lf 131407277777095) (lf 131407277777095)) (lf 83572212629528))) (node (node (node (lf 1630343) (lf 126452897726528) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 8053981224) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 1053959968602800214) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023639) (lf 8781587015776552484896) (lf 2023639) (lf 2023639))) (node (node (lf 2214731785) (lf 954846689523728408) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1026915280557473836) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 108860778528776) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 122057602613296) (lf 3244321) (lf 3244321))) (node (node (lf 118209782161559) (lf 8043555121041219354652) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 8634040099078023069754) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070935) (lf 6493974571253223391252) (lf 14967070935) (lf 14967070935)) (lf 3408225)) (node (node (lf 86321998758028) (lf 100059853537320) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182403) (lf 109959216627784) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266164902) (lf 1044949472826228758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 918820095219302428)))) (node (node (node (node (lf 548883) (lf 9060679720) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 112155286831144) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 981896876469731404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 96767358402586) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1269899) (lf 109960491827272) (lf 1269899) (lf 1269899)) (node (lf 1333088032240467976) (lf 954857684640202796) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 128650377511008) (lf 114912724082829) (lf 114912724082829)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 83570400428056) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446953) (lf 8633995060882726027318) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 82472767504396) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359035) (lf 108864402407486) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462601) (lf 1035913683047809052) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244511) (lf 1026932871938015296) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 8781541973183208931348) (lf 15369789603) (lf 15369789603)) (lf 3473785))) (node (node (node (lf 1597603) (lf 94567329038380) (lf 1597603) (lf 1597603)) (node (lf 88521290514584) (lf 1053954470104891432) (lf 88521290514584) (lf 88521290514584)) (node (lf 1646665) (lf 8634058127770183745620) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 15570518042) (lf 16040943823) (lf 16040943823))) (node (node (lf 112711552966797) (lf 117656804786262) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 918828888426643500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 81372987424776) (lf 6375989319) (lf 6375989319)) (node (lf 3293453) (lf 12349423658) (lf 3293453) (lf 3293453))) (node (node (lf 83418980732527781374738436) (lf 1026904284635856920) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550856883) (lf 1053942375477149750) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 90169349013516) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293509) (lf 1071984267817238596) (lf 3293509) (lf 3293509))) (node (node (lf 85232590957989897410068490) (lf 981870488727535644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 1026940568519524416) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127558718603428) (lf 1044923084546768918) (lf 127558718603428) (lf 127558718603428)) (lf 819738704125280280))) (node (node (node (lf 13221601413) (lf 1053944576715079738) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 119854821228584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747652) (lf 981902374027870294) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1859795) (lf 104464342564896) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 126452897874022) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 8412697176895033917484) (lf 96768634470564) (lf 96768634470564)) (node (lf 62127843418185) (lf 1044926382142177288) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326231) (lf 1071957878195994672) (lf 3326231) (lf 3326231))) (node (node (lf 7822122132367603810436) (lf 981870486713860124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503578646) (lf 8412616119798322495546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 114358605185036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391829) (lf 122059347443786) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236557) (lf 837764092583575592) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 8053981248) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 1071957876451164182) (lf 128108608413863) (lf 128108608413863)) (lf 1053925882802143239))) (node (node (node (lf 79791760533807327459983364) (lf 9329115200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 8043600165833586163756) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 1053962166686449754) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 1071984265401319456) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436219409) (lf 83570937102360) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1035922480349102124) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 114358336749576) (lf 5704933395) (lf 5704933395)) (node (lf 3162407) (lf 13154844740) (lf 3162407) (lf 3162407))) (node (node (lf 6715326495144419672198) (lf 774704905331245084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1026922976333529146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038111) (lf 87970862596116) (lf 14967038111) (lf 14967038111)) (lf 3391845)) (node (node (lf 2214846487) (lf 100062001020968) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1026930674257133640) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638249700) (lf 1071984264730230806) (lf 15638249700) (lf 15638249700)) (lf 85770967580700)))) (node (node (node (node (lf 1138821) (lf 900814492534374444) (lf 1138821) (lf 1138821)) (node (lf 53330676293663) (lf 6442975272) (lf 53330676293663) (lf 53330676293663)) (node (lf 118210990497987) (lf 8486529206778466173004) (lf 118210990497987) (lf 118210990497987)) (node (lf 876589) (lf 127555698114586) (lf 876589) (lf 876589))) (node (node (lf 42334217805837) (lf 1026932874555457612) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1026915279751872556) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 1035953266674679908) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3449251) (lf 8781442903887011250214) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 900803495874592792) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 8412670160794827784246) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295908500) (lf 7010456379322219577356) (lf 14295908500) (lf 14295908500)) (node (lf 3277119) (lf 130854635290686) (lf 3277119) (lf 3277119))) (node (node (lf 101715631349897) (lf 7822320292945868685340) (lf 101715631349897) (lf 101715631349897)) (node (lf 96111964126363120197550110) (lf 981901273039798336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 1071984264596013076) (lf 15772442819) (lf 15772442819)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 1026937269984591912) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1053958868151566420) (lf 44535120437257) (lf 44535120437257)) (node (lf 1076488969238724782) (lf 7305658338692754096160) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7527046286980775231620) (lf 125353386082400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 918828889500385324) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 8191029983444245594120) (lf 14027448519) (lf 14027448519)) (node (lf 3244303) (lf 108863060230186) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235091) (lf 8634103130781108699160) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 8634103147273783115830) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 1044928581433901068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260743) (lf 1044946177512521798) (lf 3260743) (lf 3260743))) (node (node (lf 102814874558611) (lf 85769423945756) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 126450683084864) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 91269531746326) (lf 61029808136231) (lf 61029808136231)) (lf 900803497418096664))) (node (node (node (lf 1105927) (lf 112159246352448) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 7516979240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044949476249747592) (lf 117655261151318) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023543) (lf 7674737335355692335136) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 702645107438092312) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 981879284820557868) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 1044931879700398088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195163) (lf 107763951239216) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 85769423487004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 8633995063081749282874) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410617757850) (lf 1071984264059142156) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359063) (lf 15570960464) (lf 3359063) (lf 3359063))) (node (node (lf 1279039888305635340) (lf 963864884028997672) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1044942875756363798) (lf 135805726941383) (lf 135805726941383)) (lf 85770966990876))) (node (node (node (lf 110511187435657) (lf 981894678989979720) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875298467) (lf 8633895976193365557292) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 1026940569861783642) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023663) (lf 7305676355290286866468) (lf 2023663) (lf 2023663))) (node (node (lf 14026940557) (lf 8633850929201975492632) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 837769590544482358) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 130851011411976) (lf 14698586323) (lf 14698586323)) (node (lf 3457321) (lf 127556637884486) (lf 3457321) (lf 3457321))) (node (node (lf 7896026205551422750854) (lf 8412535038512355262492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 8634103149472806371386) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818464) (lf 7305703368091958116372) (lf 193520556818464) (lf 193520556818464)) (lf 3309935)) (node (node (lf 4228112411) (lf 100063611633704) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 109959216758856) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638233288) (lf 7674566195271317061658) (lf 15638233288) (lf 15638233288)) (lf 94567060045864)))) (node (node (node (node (lf 1204359) (lf 963864884028997639) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 8053588008) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023060679) (lf 1035940071998275660) (lf 127008023060679) (lf 127008023060679)) (node (lf 827469) (lf 7453376403172240179226) (lf 827469) (lf 827469))) (node (node (lf 81000834017453136398098442) (lf 1026937272333533268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 94566053576748) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1053968764158951526) (lf 1695823) (lf 1695823)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 8412634115505134338072) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 8412679167994082541622) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 84671790792716) (lf 1761367) (lf 1761367)) (node (lf 3408193) (lf 1044943978355015748) (lf 3408193) (lf 3408193))) (node (node (lf 828746454143238280) (lf 918820093944234012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325103) (lf 116555749425216) (lf 12819325103) (lf 12819325103)) (node (lf 6778806341) (lf 1044919786011836438) (lf 6778806341) (lf 6778806341)) (lf 117656804573195))) (node (node (node (lf 4630618117) (lf 100063074762763) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 981902372551442472) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1026937270790029396) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792661942320) (lf 1044928582776078368) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187979) (lf 9060614240) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 828750301493461000) (lf 14966972619) (lf 14966972619)) (node (lf 3178773) (lf 1044949474168406058) (lf 3178773) (lf 3178773))) (node (node (lf 10537345173) (lf 1053925883742339096) (lf 10537345173) (lf 10537345173)) (node (lf 12416491669) (lf 1035927977907241014) (lf 12416491669) (lf 12416491669)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 1044949476047454278) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 1026906484464451612) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 1035953265466703936) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 1044928582104989718) (lf 131407277777123) (lf 131407277777123)) (lf 963853892201398296))) (node (node (node (lf 581639) (lf 119855827861568) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 125352379449384) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1026938370838528086) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 7674755349754201849888) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 8633778871607937433624) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 94565516967980) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199944) (lf 7453367386077380771848) (lf 114912791199944) (lf 114912791199944)) (node (lf 3440925) (lf 1044943977012838448) (lf 3440925) (lf 3440925))) (node (node (lf 100615582834835) (lf 774704902110019612) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 8486457139288823463994) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034767) (lf 6125012668180596998164) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440987) (lf 130856782774366) (lf 3440987) (lf 3440987))) (node (node (lf 86322065875085) (lf 1053936877918584872) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 8412697192288196706376) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394310) (lf 7674755344256643710998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 837755296490422283))) (node (node (node (lf 900803497552822404) (lf 1026930675263766600) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035927981061849222) (lf 7527109346167288709164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448843) (lf 1053962167626055770) (lf 5436448843) (lf 5436448843)) (node (lf 1958079) (lf 96768029491236) (lf 1958079) (lf 1958079))) (node (node (lf 11879587985) (lf 8633895965198249279512) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1026920777310011446) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7231790286609372577804) (lf 14430134467) (lf 14430134467)) (node (lf 3260715) (lf 1071971072872398928) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768329) (lf 7527109337371195686940) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 1035930176930496570) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 12349243412) (lf 6913040483) (lf 6913040483)) (lf 3391859)) (node (node (lf 6375858207) (lf 954865381221548072) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 8634031101774372962380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962059) (lf 7305649328194964455450) (lf 131407411962059) (lf 131407411962059)) (lf 109960223064104))))) (node (node (node (node (node (lf 155659) (lf 126452897726504) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 1053944574500093992) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 963882477960216652) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 8191120065332397817882) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 352267) (lf 109958679560199) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 837764096207568940) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 125352379449440) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040845503) (lf 108862657576996) (lf 16040845503) (lf 16040845503))) (node (node (lf 1543675923) (lf 83569326686232) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 900819988549009462) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 7231799293808627335180) (lf 1744981) (lf 1744981)) (node (lf 3408183) (lf 130857454469230) (lf 3408183) (lf 3408183))) (node (node (lf 101715094462613) (lf 8633913981795782049820) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 109958679560256) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7674728321559367811092) (lf 15504023779) (lf 15504023779)) (lf 3408249))) (node (node (node (lf 1597579) (lf 1053936879865249836) (lf 1597579) (lf 1597579)) (node (lf 88521357631641) (lf 954875276826345512) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466154191170060422) (lf 8634040113371674230868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856897103) (lf 111061009776666) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293049477) (lf 117656804655190) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 7822338316140471222316) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 7674476113383164837896) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 7305703380186586021930) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 8634031073187070640152) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 981884781841825846) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 7453205258689818394636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178821) (lf 1044949475913236548) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 954848890963263516) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 117655261069376) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 7305631311597431685142) (lf 125909316706469) (lf 125909316706469)) (lf 83571943735320))) (node (node (node (lf 13221568645) (lf 954865384644313146) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 119853210615848) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 1053958869091172436) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 127555698163744) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 125353386180708) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 8634040091381441675308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1044925282630533128) (lf 1712209) (lf 1712209)) (node (lf 3227927) (lf 936849889374634032) (lf 3227927) (lf 3227927))) (node (node (lf 10537312389) (lf 85766202261532) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1026922976333267002) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 108861046964236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244369) (lf 114362765934666) (lf 3244369) (lf 3244369))) (node (node (lf 8043618172539877081226) (lf 1053928082765594652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 126451891093568) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8781442895090918227990) (lf 131407277777063) (lf 131407277777063)) (lf 1026904286984699928))) (node (node (node (lf 1122313) (lf 128651921014848) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 819749694476828716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 117655798153302) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023607) (lf 122056528871456) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 83569326489624) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1026915281094344748) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1044943974328483848) (lf 5839167571) (lf 5839167571)) (node (lf 3277089) (lf 15570698288) (lf 3277089) (lf 3277089))) (node (node (lf 100615985488019) (lf 774704904257503260) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 963872582355566650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099679) (lf 7010483405318030360596) (lf 122610245099679) (lf 122610245099679)) (lf 3440993)) (node (node (lf 87971467526284) (lf 900819985864507432) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111747322053) (lf 8486529204579442917448) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 122055857782806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 963856091224653852)))) (node (node (node (node (lf 548899) (lf 94567060209708) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 116553870213160) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1053954470105055308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 925803) (lf 855785094605422618) (lf 925803) (lf 925803))) (node (node (lf 1400971) (lf 954875280248963148) (lf 1400971) (lf 1400971)) (node (lf 1333091880732508168) (lf 963864884029161516) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 112713566560397) (lf 128650914381920) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 7305703377987562766374) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 83570937298968) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 918834387058524214) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 186922681532436) (lf 1044917586317459468) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391803) (lf 1044943977952362558) (lf 3391803) (lf 3391803))) (node (node (lf 88520954912905) (lf 1053928081825726492) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356211759) (lf 1053954470104891456) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 7674755343157132083220) (lf 15772475619) (lf 15772475619)) (lf 3506553))) (node (node (node (lf 7158066364012550996100) (lf 954863185621057590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521290514576) (lf 112157702848552) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 981901274516242516) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 130852219371546) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 117656804851798) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 8412634126500250615852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 1044916486537379848) (lf 7449731143) (lf 7449731143)) (node (lf 3326221) (lf 1044942877098541098) (lf 3326221) (lf 3326221))) (node (node (lf 10182981044251920580612) (lf 1053925882802733080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388643) (lf 100063075106870) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951430) (lf 1044925282898968588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162439) (lf 7674755370644922777670) (lf 3162439) (lf 3162439))) (node (node (lf 87421711769747) (lf 1026906483659112476) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 119854284357696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909249589412) (lf 8781370837496880168982) (lf 125909249589412) (lf 125909249589412)) (lf 837753102634795032))) (node (node (node (lf 11074183301) (lf 102262098051079) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 125351037239336) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 981902374564741206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859763) (lf 7453367399271520305184) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 128651921064042) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 8486484153190006341676) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192781) (lf 93467615510536) (lf 62128917192781) (lf 62128917192781)) (node (lf 3490073) (lf 7305766433879904206896) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 85768349745180) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 900822187572265018) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244874) (lf 1044949472155140108) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424597) (lf 15570911306) (lf 3424597) (lf 3424597))) (node (node (lf 15944730714125) (lf 94562295316520) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8412634141893413404744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 1044939577221431318) (lf 131407143526599) (lf 131407143526599)) (lf 1053925885017407512))) (node (node (node (lf 79791760605864921497911300) (lf 918844284206678088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 819749696624312364) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 119854821277786) (lf 129207314768067) (lf 129207314768067)) (node (lf 25233924214) (lf 7305658340891777351716) (lf 25233924214) (lf 25233924214))) (node (node (lf 9731940489) (lf 7379472332187444281368) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1053936878321745964) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1044949471886704648) (lf 6107619411) (lf 6107619411)) (node (lf 3211559) (lf 127556503666756) (lf 3211559) (lf 3211559))) (node (node (lf 7895918115861830975622) (lf 774704905868115996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 1053944574500405306) (lf 12416639129) (lf 12416639129)) (node (lf 1004422578034032798) (lf 1044923084412551188) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408231)) (node (node (lf 4228128799) (lf 1026920777309929512) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 1035937872975020104) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 6125039693076896153626) (lf 128108541542600) (lf 128108541542600)) (lf 85769423388683)))) (node (node (node (node (lf 1204357) (lf 900814492802809900) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 125351036977192) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 8634103159368411021388) (lf 127007083520195) (lf 127007083520195)) (node (lf 925797) (lf 104463939911706) (lf 925797) (lf 925797))) (node (node (lf 80999653353768227677749252) (lf 1053954472319729740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1035922479140831276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968260748) (lf 1053967664647323748) (lf 114362968260748) (lf 114362968260748)) (node (lf 3482023) (lf 12349390886) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 7822338305145354944536) (lf 10403111059) (lf 10403111059)) (node (lf 11879694480) (lf 8634031089679745056822) (lf 11879694480) (lf 11879694480)) (node (lf 117112082825364) (lf 7305604284502109274124) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309887) (lf 7674737355146901635140) (lf 3309887) (lf 3309887))) (node (node (lf 6789122479188201341064) (lf 8412616103305648078876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732412989545260630046) (lf 1026937269984591936) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 5903651740395191353366) (lf 15772442787) (lf 15772442787)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 100064618610742) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 1053958868151468072) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154308) (lf 116555749523540) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7584211025) (lf 91270202834976) (lf 7584211025) (lf 7584211025))) (node (node (lf 385041) (lf 126452897726560) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 918828890037256236) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1044917586049024008) (lf 14966989007) (lf 14966989007)) (node (lf 3260687) (lf 1044943976610185258) (lf 3260687) (lf 3260687))) (node (node (lf 10537312403) (lf 1026904285441196056) (lf 10537312403) (lf 10537312403)) (node (lf 12416606373) (lf 1026920778115612726) (lf 12416606373) (lf 12416606373)) (node (lf 1108007568553853078) (lf 828759097855049740) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293511) (lf 8781560015069509140550) (lf 3293511) (lf 3293511))) (node (node (lf 120407060603027) (lf 85769960816668) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 128649974775872) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 1044926383081701398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 918817895927611416))) (node (node (node (lf 73735) (lf 116557292929088) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8053850152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044949476249731208) (lf 117655798022230) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121147495) (lf 108862389141536) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 6862891440528599253016) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1026915279752134700) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 12349145096) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244315) (lf 7453376415266868084784) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279848181766) (lf 85769960357916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 918836586081779770) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 6493929535256949604372) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490135) (lf 130855843250256) (lf 3490135) (lf 3490135))) (node (node (lf 1279039888305586188) (lf 981879282806915112) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681079912863791333380) (lf 954873079682203720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 7674737329858134196246) (lf 135805726941351) (lf 135805726941351)) (lf 819740903148535836))) (node (node (node (lf 684626317392527492) (lf 981894679258415176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875364007) (lf 819749697698054188) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1035947768579670106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023647) (lf 93469494558756) (lf 2023647) (lf 2023647))) (node (node (lf 10805715081) (lf 774702706307989528) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 837769593765707830) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1071984263790706696) (lf 14295916739) (lf 14295916739)) (node (lf 3162411) (lf 127556906319946) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 8633895967397272535068) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629418) (lf 1026922977138868282) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 96766955749396) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457393)) (node (node (lf 6375596059) (lf 102258876825640) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 7896161338824648720460) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 87971265249306) (lf 1925227) (lf 1925227)) (lf 94567328481320)))) (node (node (node (node (lf 1335431) (lf 963864887317676076) (lf 1335431) (lf 1335431)) (node (lf 53330676293649) (lf 1026930672914726952) (lf 53330676293649) (lf 53330676293649)) (node (lf 127008023044291) (lf 1035940072535146572) (lf 127008023044291) (lf 127008023044291)) (node (lf 827437) (lf 7674737332057157451802) (lf 827437) (lf 827437))) (node (node (lf 112709673787525) (lf 1035944471588290644) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 8412616112101741101100) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 126451891175526) (lf 5436465227) (lf 5436465227)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 8633995044390051610648) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 8486466144289054965814) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 6125039685380314759180) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440961) (lf 8781541999571487998020) (lf 3440961) (lf 3440961))) (node (node (lf 828750302635278472) (lf 7896161312436369653788) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325087) (lf 981902372551442496) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 8781343815899115896854) (lf 6778560549) (lf 6778560549)) (lf 9060483083))) (node (node (node (lf 4630683653) (lf 100064618807350) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 117654187327528) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 1026937271326900308) (lf 128107132035271) (lf 128107132035271)) (node (lf 974931) (lf 7305703374689027883040) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 7516979211) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8634031084182186917932) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 87970057289736) (lf 16040714443) (lf 16040714443)) (node (lf 3195157) (lf 15570649130) (lf 3195157) (lf 3195157))) (node (node (lf 117108525703317) (lf 83570937692184) (lf 117108525703317) (lf 117108525703317)) (node (lf 12349489316) (lf 1053942375879884854) (lf 12349489316) (lf 12349489316)) (node (lf 1558297154224275530) (lf 12349177868) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244363) (lf 122059079008326) (lf 3244363) (lf 3244363))) (node (node (lf 6862900449933387776138) (lf 1026906485001322524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 1053967664244621376) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 8781415873493153955862) (lf 128108608643271) (lf 128108608643271)) (lf 981868290710913048))) (node (node (node (lf 1122439) (lf 9060483136) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 126451891093544) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 1035945569556414550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 111061412429856) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 702645112269930520) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 94566053838892) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 7674728314962298044424) (lf 114912791199888) (lf 114912791199888)) (node (lf 3522845) (lf 111062486171696) (lf 3522845) (lf 3522845))) (node (node (lf 118207768879251) (lf 7527046286976412385308) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 8634031091878768312378) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034719) (lf 7010456383720266088468) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490139) (lf 15973810286) (lf 3490139) (lf 3490139))) (node (node (lf 720662262378037388) (lf 94565516541992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 981894677446475848) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 111060741341206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 837755301926486044))) (node (node (node (lf 900803498022609030) (lf 1026930672914726923) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035927981531652230) (lf 7822257251347178405932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 119854821408858) (lf 44535388921869) (lf 44535388921869)) (node (lf 1827007) (lf 1044931881579446308) (lf 1827007) (lf 1827007))) (node (node (lf 14027071633) (lf 837753100017549336) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 1053942375476887606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 7453151215494289850380) (lf 14430134419) (lf 14430134419)) (node (lf 3309867) (lf 14899675230) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 7896044218846057807900) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 1053944574903140410) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 127555698065428) (lf 7181475939) (lf 7181475939)) (lf 3424627)) (node (node (lf 10805829787) (lf 963872580610506792) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 954875278705459276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962027) (lf 7305658335394219212826) (lf 131407411962027) (lf 131407411962027)) (lf 112159246352424))))))
set_option maxRecDepth 524288 in
private def p28315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xace04782b28557023c15542ad811e0ab2157c08f055d3dd60478f748563023c158442580ca10920b6c06102d905ce030817282eb01840ba407980be01e203fc05f00fd02c604580b0815f022c057417180c205c20b7c06102dd01ee02f807a9ed702347b541c1811a07020dfc08d037d071604681c4884f0194213442980ca10a2211c06508453e060c38f809f3b0f147ce4f87808a3e1a7c7c0fb1f1d088637282208e830184100818b02d9060e10080610306401239bc595005d1b8631782fe8d7f039c35f87368d97039c39b45618ac205641cbc6cb0e2e0e5a2b0c5610dc20e5a215c06508551c5e3b087168e331c643a04fa9808a3ea2369c7930da54156083817902a5414e0158402a0a308ec133504f82c614d2826c41d0a693dde0478f768d6f017c022807a81771adc05d504b808a3e4a824c4b701b1300e2908c028d1b1a3404d50478c721352822c72f0d3d3ff616f8ffc8e7b1e5439e5043811e0bac06c5015817640540aa4477812211da138c34904e14106018809a8d471a8c37d46b58d6a02ea3a1c74309a91ad635a86a300dd1aee35d80baa07f0cf41b4501b80ae05f40aa44d78ae2135a801c3e30b5d1ac635880ba8dc31b8405d477d8f2e1df43224ff580ae0a0c01a806a8e2b05f4072828505b209c2378c36f06d11a9606980cd1fe909c602b86a50ec21bc4138800b0006400a352c0570d4a1b2c80d46e18d6e1dcc38a422581761b8411250078d8e1b5a37fc7610dfd1cae3c1872a9f03043c80347398e321ce2346c68d01751ace35980ba89af02ec26b8f810d6140f6019805701ca072c03686bf8d7e04aa81dd02b0761403e11d900ea073015c06e809700da40de35186aa852f0dd414b503589de156c2a0502780c6409a819c087052d40c6145902f8dea1e323a4c30507611c3e3cb870e8d5f1d2438c86aea05b1bfc3b086ac8ddf022c07982c90ddd40ae3c4871e8deb1de437a50198182033480c502989d23fba34cc6990ea1409e1768ff48f17138c2ba475b8f2e1d6a38dc6c70df51c3638687990e351e263c587888d731ae405d474d8f2e1d32812c13d06811a761d4869d0e191afe35f87950d4101de07b818900ed408e25c80d89ff303040638ff8a00f0184106835502d91be614c80bb200e1be237bc7930ded1a8e3c186a28e6f016c14287368e031be4380830e8e6f00cc03546a98f2a1aa2377c04b015d1bb637786938f2a1be2346c6b10f261a9a002c6ed0de21a34349869f0e6e0012810c6b501750016002806ea03f02ec20786b50e671e0c399501d8216404a80dc06b0002054a7c7c0451f1d0c4618880ba8e031e543805019808601da80bc09109660362809d01301751b1e3c186c6a02b1b1c3c186b4a0271adc364815286231ae418887038d261c0a002c005081d1b0e3c986c2a023016401a80e502fa01ac7fdc0bb1ff61a7a807c2f900c60d4c13c46d98ee61b62806c1f302a5402e3c986eca013017c03b46d58f2a1b52397c7930e5d401e3ca86b28dc33fec37041c3811a070a802c10f02d9400e0a9806b0d861e4c34f46e382561b8c800c7950d7d3ffe0478ffe9f3702447cd4fff85ea0aba0e3c08d038d3ff611c8270838f045c0e34ffb8f261ac27fcc049015d3fde03182f91feb08ec13c407d80be01f23bbc06305f208ec13d46978d2e1dda223c047088d3fce26384929fe302340e3470b87ce144a34dc69b0e15091612282470ca53fbe28586718ea219c434cc6990f1d1c6e38d83aa9fdb05941b54feb8146126a7f4c6570cdd3f9e0d381d29fcb08a40f34fc79f8e1c3234ac7890d2a1c7c1d44fe38cba101c2924fe1864a0d027efc7690d321c841d54fdd848200ba34ec69d0e353f6e11e804b04cd3f662798fd7829214527eac3ab069a3f4e38d87058f321c127e8c4cf1f9f09bc74f4fcd89e63f2e09f85149f930c9c0a283408ebf05441a646dd8dba1d3e3c5874e8d9f1a6436747138ebe1dac38947598f321d627e3c7990f093f160d389688eff1504322875d0f161dfa7e1c74b0eab1e643aa4fc1805200ac2cc4fbf84960bdc1564fbd8cc205442934fbb85ea0aaa7dcc2f305593ede1f984929f6b11a42494fb38cde3ec62b984e38f121e2c3b344dd89ba03142714faf89ce14227d6c01700560ff211fc23f047a0e127d5c381070a023c11e82f505593ea602f80f900ed3df61e28f7c9f4f0304062856f0cca14d2296c4c1041e14b42b74fa19f2a3e8429a4fa58e6a1b263b986c88b9316fc2e486529f470c9c19f4fa18cca3e527cfc0cb01a200ba120c23f0482194a298c6690a62019425d84249f3b019425d84229f3712f423b4f99822a14127cbc6470c9a14ca7cac2050add3e4e07b805f032a01da7c8c10f029908ce05f80cd045d08b611980c104593e3e02f844b00f53e3625b84e09f170c5c7c4c0d3045d3e1e02f80f900f53e1602f844900f53e0e07e83169f031e4c3a14f7f826609640174f7d812212ec23845378a6e1924298444780be03ec223807a9ef713f427f8651067e3de6132825d005d3dde17b82ae9eeb090c155476d8f2e1db27b9c6510c92081c10483689ee318c42ee4f6f822a047c0f04f6d8cb219c27b5c11f03813da632d86709ecf13dc27c802e9ecb0c741c483769ec7156c277853e886f132c21b4f6184de0a2a609c4cd09a2304a21bc407086d) (q (ReplayFast.packedGroup 6 0x2252416c82d11a2186c414482d8c1e1854416471f87521c7c3c4c7890ce51fa6045808d19f634523ecc0c7004605d481b81830fbe053c42187d9106a1fa418e884b070e44c2425c84b1a4244cc8944d218116023c1ba8d33039e35ca425c08b109636040e78d4299f733ec6b381cf1a41212e0468e168fc31c3c38347d99086060c3ef87e1018e02f411787d88fc3196c18e814f10961f841c4912e9097008c0d3884b2251345668a8df0a267008c425c74110951f663ec81a72253022c04691291ac144c632d912f869a19bc895c69b0f2144a66fb81d11a39210e06380c9074a210a893c4e1092d210e01180c702da061c42187dea06f024404691288e4b00c403690370e49210e047808d1c263ab41ba8eea8307022c046884303060792421c023018e05b4045808d027a077a3efc8430fbe008c063816d027a210c3ef8d5f811602340f248439086357c045808d1c2634fc0e68e449abf210c0c1884b8116023489348438046031c0b681870316210c895821b109534566af81d11a2933ee0e581cd19f544ae045912b1ada44b60e78d2aa25702346fb512989f615942ab51279afa384c0e78d3ea24b0bcc121827aa247013405942498492092c32951218ca6092c1c2511f9ec6156c3ad87650ae91ae604382d70d71447611d827aa2370f0427984030bd20ff288cc08909521ac2295c52b078e10aa88bc20906fa06fa88ac4c30851444e11e82aaa22300ac87d8f670299410607b9040a21f1054017510980c24422886c4fb2175442e88180d9011a0e1267ec47f08f633f2884c0650a6d441e15c8097205a40ca882c5fb08bd06a60f9810b0351440e04782f501b1440617c8278a02b016480a46a38d4640ca87fc239206543f6029802ea1f7164487cc66b0ca543de06b80c504f6006403d50f5840e045c0ba50df8976437a879c20906fa43c617a83a486330df47dd43138632030c18950ef815a079a876c4e70a1543ae27d8550a1d304440df50e78db61d92872c4f50e15438e27a8512a1c303d426f50df878a1092202c0ff04610fee1fd801b08094376026848f21b70efc1fe50d98c9e16ba86bc4f50a29435627a8518a1a709841a150d1864e0d0a867c0ad03720792866c3f30a31432e3368538a19319b41b450c787da146a862c4f30a29430e1f985aea1830a8c1c250bf8b12181285ec4690a9d42ee0dc8550a173138c33750b78b1a00ba85ac78f0cdd18fe3b287670e9a1e24285863f0cdd42ce2c6858b005d42c6285850902460f440f3849b0426131c2bc50af88d213d42a7502ba0560eaa856c149068542ae1518606a1530a8c853c32706fd429611e82aca147021404181d584360752850d035213e1d72388c37b0e22427e3c4866ea13b13a42a2509b8cca1a2284cc04d0161425e07f822ea08b1aa4398406f881e41140375049840a03fc82450938072016406f90930ee6425636186a6a127074404b47178b1e18121cac2db074e1ae438b83949c9f0384241803d0d19349e69384871c9d0bbe177907aa123010405845638ac6423e27d854ea11b081c08b81bea11715247b54f85808e3e12844c1f90692054a843c0e3007a121c04d4f7f837e070c08f854e9e931aa43498f7e8e6f165c39b4f339e66128c2568f2e9e673d242508f328bab173c2ea8652a10b16643295083a00a077a1e4c3c9078e194a840c3c307f941fe25a8424a0fb0c9419f507b82020c5a83cc4c1085541de25186b0a0eb083c0b6507381f2415a838c5890b55415e0219056a0df0dd40fa81a8a0db0534089833ea0d7163c305506989e61c2a833c3b508194196087817486cb0f0c200435d86ca0d7432950638b12182a35ec6bd0255418625a842280231b24008505f81e2138282ec3bd07f9416e01683fea0b3090413346bd8d861af23a1c6b10e85415e0c990088dc71b8c111500782aa401c0d55055864e0e12820c045201140f61da840ea07312d4215501b841a043c0b6470185ae1c0414c5011877a10ec2004f8b8b5210027bfc09700060a623ccc0970d561b0409547978d3619123cac0f5092202ca3c9c72307550f0e1e183c10ca5063e07b818f008640222b0c1fd0ac11a36041868c800b0174002478383da4042298c5310a651e060a08f7e852f021c14b477b821240f23bcc08320711dd607e8f8a8ee707b482a476b83da406a38ac1ed0e291c96041904080df015c037406b80ae01aa036c05700d906a604281a88137020c04d4299810e0a620d5c085035506b604281ac881f017420740978106025a22fc08908bd103602e840c88270174209441180ba1042139c05b04e5056602c815882ab01640aa415780b2055a0a9c05902a502660418098813b020c04e46db8f2e1b6a347c7830d1d1b063c186c08d631e4c358468b8f261a2a391c7250e451b7e39286de8da31c9436847698ed61da23abc76b0ead1d463b587508ee31de43b8473b8ef21cea348c7990d211d863b087748dd71d8437546e78ee61b9a394c7950e511ba63ca86e88c8b1e0432246918ef61912008c69100211a3e34780108d171a2c0084ffd80b63ff2806c10b00b24032802c0ef0082402203bc05f00ed3efe0478fbe9f73023c7dc4fbb811e3eea238c09108e102d604580b48167022c059427980c609e2239c09108e511d6048847484fb018c13e427b80c609ea13fc06304fd) (ReplayFast.packedGroup 6 0xfcc45a489b880e01bc45345e5a2e210b406880bf00be179444d8ce1085e1384676489b8992230444d83d10ce61e1c3a6850e8bcb13248b8842d01a202fc21991750bca034405f80630826138474f916da2da3a228bac431086610b406880bf09c23c928b9c0cd017e232a8b8c4c922de3a74032805f19ca3bcc19e916d1d0d3a7603280631d3945be0328d8b22c610b48ad8d91886636428b6c28310051a463488784a2c7017c656515d8426066289bc5a30b1e22d430888b8800f1cd439986c92042001c0aa50cd80be335a788c5870b59335632686470a69333666a8ccc8993034405f842d0992138478847f18fe2086c4354fe381a2033402f851309e613d42b78cf09e23003c02f8cec8aef17d42f984d38b0e16ba264c4d30992003c2168fe30ce61e3c3b48577067a039406880cf017e018c030915d09c2378c74f8e8902fa00d4141823500d61a7c8058f11062e3b82788c0631d3e01846f182d90e2a3c441394fe389a61324007842d01a202fc03184e11d3e0cf4744828310193f0e0308de3019a02fc0bb817d046239827d0c66922c93e2e0328f409e1b10b406880bf0bcb13847aa45e18bca191c2f044d3801e10b48ad8d908993003c21680d1017e138477c44138042004c7c5400f80ca104c779841309a620e4264800f1e1a3e82692cfc31be6073c6924fc383a2072c68b4f0d82ee10d421680d1019a019403180610042004c7478f411e32376474e8d8b0ade041c86b84010b523a1c7fa869f0d86422433f8f0c9f43003c2648839086a104c06880cd00ca01847478dd91b1615bc0bd90d70fa61ef43dd8e6f8ce61a647d7400f819a02fc00788cb832208c2007c4c9107239bc747842d09a2132c20980651e8210d478c8fa11cae048c01080131196100409f87ed0436003a465c06500c6168c1f986770cf6228c2f388ca9f4301940318e9d0042004c1ff85a91d0e0a0c3ff4e6f9072134473787d0899320e426481771cde369e06680bf046135660be8d5899eb01940308da702f635a2264c839086a104c26584d3085a01940108013099233d47d08fc308023c627d0c0d100ca018402f84f31d1e066486b8fa09f873f0c21a80651e313f0e0328f410b3614742d4806500c6018402f80131bb23a746c581991d0e00cc083823505063fd434f86a10d861aa4374815504a607cc15a8e21226e08cc6a381c9013133d626887d0996b13cc866476b88d21812264c839086a104c26484d309a210b43b587d091631eec0a487a28ed714740328021002606447a08f191cae1dac20088b107fd1dae03080651bb207b40318e9d003e166c2d48e87050600d47fa82350d3e1a8436186e90ed6055c129800702160d2415a87831c423c3416f83191d6922c68b283f30cd217c241cc41309db017c0328ce489d702b424d441389921344219842f11a619cc3c3878f0e9a1da441c8cf511463ebc28785090aea13b427584e9116232d40bc84130fa132d6456806100be159465a441382ee10b40f681550d9a1ce420985b30be533d641c84d1099622642178433085a017c67083f30be920e6219872980be33ca342c06300be332c0308cb30cce1a04331868519ea20e466d406f8cca4592007c85f09a221a2001c00f000601ba036c03700da0f5c39486a09197232c45684e71fc63f0c8764f3fa2c6200241cc34910713a3e032805f19e210cc79f4e6f80ca01842198dd902fa395a664c06500c6017c6648e6f050e3a3a8b5c2810506334a67ac06500be33d42da8ce49e2301940308de31e720d242da8f110d0e3d5a6d9cdb3198a05f4718516980c6018402f8ccb22cf36d40be8e36a2cb019403084f30a69458e44f826f105d458602f8cf0a2bf0a14772515d81a202fc2708f52a2b702fc06884e099ab0a0466a4d5b82fa05fc6ad5159819e02fc18b515780c601841cd832d06d9455613090d9067d454e0318061064a0daa8a8c06500c6453e2c385e2a29b180430185dc800b00141394fd583e607d47ea514b9fa60eaa8a4c64d0ca209328a3c2b3228b0cb41c04079808203bc03c472b8e561cfa8a1c58f0c1945062e6911ca27f123c89ec3bf08e144ee2a48ff0a273091413c510785ae441a0acc1f30216056289bc0f103b602ba89ac4fd22670f34329446188c2158a897c1f30216072c0bc9006a25303bc03d50db843a41ae81586728bfb12fc2fe83cd08e5414e0b7836ca09b018c13d802501b11dfe18e81a70efd40e62798ec38cda194a746c4532072115a70bc04300f9383e1b78fe09ba711a424c4cfb8b0e33ea6e0c5ad0b56014c86d4d818cda14ba6b9c32b02760d0a6b3c0ad059d350e1ef83f1005d348600b90529a2b0244047906a9a17370474683491d85341e09390ec99f717a42d548d18b5a193c19f48b3812202342a9486d90da342c23d8d0690db11fc2418dd2908719441a047e98c421fa2411c091011e208a414c63f0ae9208e30e86131046418c41448418116023c4214835811602340a481e48fe719a482647e98122023c30a861f10691f66048808d0fb11d7e330875e8fbf13a428547d989ea15520c1c8410fb2060c3ef8023018e05b40ba80c9074a21b43f487f2912f16f4329486d8fe6023481b88b3034e383a3f4c18b030e1fa2420c7d90fbe21041c4886c912b023c425c08b059e02f418b484384c20b4241ac89720c6))) (q (q (ReplayFast.packedGroup 6 0x3262461c8c30c1e184446348c39186185c4674e7b81c2441a351c4c70d45232e01d88ca918323047a0429785c20a5a3bdc17f0ef51de601887789ceb00e47d04e35840a425a3b9c0590ee51ba610586e8904718844114e1f827a383a704c041225137fe105908a9bfb17fc7df4dd785e63dd2001c5b5000536c60dc85529b4f06e46cdc5510ca20e12692c4cf0ae534760dc86a099eb08ec13c4ce9865a0d9a664c23b04f9229e2c485ac913719441b54839864e0e02002c4bf05ee180431a40038006001241bc66509f6159429747c38aca43aa3cfc7650f3e186430b8c168f3f1d9464b861d18411d9630786130c2230623abcabf0c36311202ac055225a37da351c4330d451ca633585870bb91c8607c83168def33cc377c89b1e811ba608f913a8d9703bc84846c3922e2fe410c899a8d7f08f413346a189ea1542349c20b21d117be2c9802e8bcb090c7dc4523823e15347f844ed8b2a119c302443985460b32209c2ed04f50c6602680ae8027137c227400f81a202fc030842d0026003c18c843309c2378a18cc06100be32ca139c325068509c60ed80b084ab13a428442538eca15e211ac66322a104be0f680e920290266282865280ab07440e58d1c801f004c02a800f087205ec2198033020e048c06680bf00c6018402f87d3033233a474f822f0392456435f8ee080ab10b406880bf09c2003c0098433086210b403280610e523c9402a85370ab201bc04c8fb10ce502660318e9f082645b202ac013001e10cc2188f2500c63a7c3948439024610b406880cd00aa14842918f530cde15bc3c790d70ed2104c74482830ae6200a02ac439001e05ec00984330246018402f88a70f7a19cc0cc878f04261da42bc400f81320154216915b00be10e40918061033232fc676800f0f8501560098ce904aa10e4083809900be33b425080d1019e033405f8055045e0724097825319b608d41388347074a0dcc13980bb202a1b6428e852122c206a47ca81b9197109ce02f8439020e02640098ce919da12841298cdb03f619fc74742719e1a004c674805f19da10e40838099094208d406680bf045e04bc118825500aa404c0fd883906de20da12ac06300be332c06782d91f06334a11ac05f0469094e02f80cd017e08bc097806319960154172834903f2404c11ac0ed22b2334a097c083010a32a40ed8cb8825b1da4390409980be10e40bc8cbf004305dc6d3401d8d8e0552009c01d00ca1a4c76d842d04e210e4276803300ca008400985e502f6041c04c8f8b1d3a0a1416c86cb0d3e1a8480590010dd204bc743823504e616cc09684010b360952096c12d07e617ba096c0bf0042004c05883fd039204b204cc0651e821794083817b01ce00cc21680651d3a0a14365869f0d421b0c35490010dd204bc7438d47046a00840098099057e11e4129859b07fd0266032801f0132026c0e788cb056a0ae43778dfd063239d2097c4130a0e04ba377c06500c236c47418107211109c6276806519d209c2371c30907611a8e78e84351e791a4e0678f8284e33c6421a8f38803b019400e827122b238fa138c43909da0074032812300c638d41428cf500be01840cc87a6825b141c096401d84e2003c276801d087205fc07280330bca041c0f686e28bcb01940308dd884e333a40328f38803b33a4276843902fe039406680bf00ca018c030801d002607240e881cb0bca3a6c6eb8d451c3e07b405781bf056a0dcc13886ef058a3a147598ff5046a0b7c3514271803a03340df837300c201946eb80631d363b6434986cb050a09c434f8f0b0dee445c87f8eb28bcb01940308dd91d3a10e40e484ed086a1d5c0e880651a8e13b421c915919921a4c05f80130162033400e81c1037e0dcc21a8065091e152c78d857109461e7c2f24cc98d26033400e81ed037e0dcc0bf80e500ca33242f2849f1e61332604380891d623b5c1be828504e23c22349c065003a0b6417282df1d9e445c75345e5817e004c05782b503da041c0bf80e50066019402a86b10d66404c34f869300d61b2c2f2826b1f8640cc7534757839607240bf80e500ca02fc031806100aa004c6928dff1b36386405881ed091e38748ac8089093e382436582d91ff514962928757216917962f2806519920a0c73d400f8ae2003a7d0c1d11f413f0e05f8013058e02ba7d0c0df0131364632685189b1718ac2f34ca780ca018c33485e291970afc04d48b9852a3d9234cc6990ce51e0e10d8578887310e48ac8ce9194e362c3c184ed019a02fc46588b88f07329c6c880651d3a018479c8edb1bb2128c14282d9067a3a1c8b98e570ae21e7c3c14d918ab24424031806108663a7c6f18ee11f861e76256805503f614843ce800181ce0a1416c86b1202a1a7c000806a9b1701948b18d911b153c366538ce9885a456a653c065219a3bcc2198ef88e53226c39448c188623ca245cc5592212018402f8cbf19da32cc2b88521114d226e2198f548d0b202c18487fa8bcb0c041428cc88aff33a42418ca68a3f06e48a244c98cce455a21cd1710992019403185e5087210cc8ba889b116e3c3489b86630bce18ac45e860f117110e602f8cf30bca45c426488c122de018402f8cf119663f8c288889b116e3e84453851f0a461a1433783d100ca018c3c3878d0e7644dc21c85e70ca618ac18d88bd11721df4266857f1122) (ReplayFast.packedGroup 6 0xc5a1c1c5890546181c91b81b91b361a1c1c15237a46e1624151860b0122181c05682631ace119c16882f104b60c5c05f80fd005e06d40f152378b120a8c303860b097e11c41df923584c216ba919c6690bbd41d629a90750a5d48c622a9179201148be2fa8f00902b003c40a522d877a109a915c4e909ce313251ec4e7147948a60a88dc8a44f0e6488552258cd6177a911c3871e3548861a19209067d2e7e27484e7173d3e2e3128f8aa43f0e7c0d88380957313a455c521d89d213bc615521b8cd2194c2f7c5910bdd48668d4802ea42f06e41c0521587c21462909c1492415484627e8591233d483e27e90faa41b2b9c30a8c9895e3187c3088af0904f209c571520b86e20d02904c13d06e1481e05481e6a3cf0c248f34ae395c6183c30a861115c9448689091a495df0c3457752058b02197c312920384de16e2900c187031607828ffc3e723793a563128e94a3db15ac20c8536a3c712fc8998476a277136489d51d9805a14123a7c74f23c94636091850e982f463460b51d38ab615d268ec3c90855318e1378e90958f0bdc156486f805a3472413c82703720c9c7d58fa3068604f48d98370904f21bc3ab8ad123fe209c43acc8d0c362b6a413cc2123fe21d4413861b119d21d627491ff15660c9c43a91d323c647b47d5825d0346476485091f918c6186c56351ff90de1d5c56891ff237547b619383430b5e048c8f651ff95660c9c43a91d31842183c30a882b1536478c8ff88391f560e1c1a190db027a23da8ffc82b09d20c9c0d181b521422b248fc8f79068607748a850a18cb242828fec3051ec11e2627e8f788ebb1e243ae51fb8cc6105c2ee51f989fa45d27f9c4591fe547de27e8652a3eb051c1328342a387133c8e1474f8eba1d3c12a51f3899e132c5eb51f1809a07927dec4ef0ab63ef28f7cd430b5547b61e891c6a3d712f423951e9898e15642b9517d8b0e45f2345c68b0e4e0f5a8bec41d22f9479e10e83b0a3cb13a42a050f983c2079407880b2981f161c87c4aad981e184c30a8aac981f303c3108adaa3c716342c591d8a21b159488647578eae183c30a8ac08d231a447f451d3803602a41fb916ea38f1a6428651c5860a0ea2893c08b012202f406591268f6b003c3da511f9eaa39a42b88f5a9a3b00a428291c490eb023401291a490e703fc7f5486fa3c234741fc83ed07ca0fcc19381491abe0d0c12e91d323b2084c007886f110621e443a90c508ba447c4394d1d89ea34740dc8555097a471a101c20303c147860a4851aa3bf0e041c1808f23a14776046808f0705476e2799174a3b3474401781b52349475e062856ea3ab156c63351d39abe079c0f09123036a02fc01751d186660cd401751cf8452079c0778198a39b08c40f151cb83c207940788230a2df45bc24c51c986fe37f432951c787e60efc23951c5866616343294ab39566184c30a860f1569407602c901ca387132c5524ad195a231ec30a8ad295a3183c30d8ad09843308430a860f15e547068e086130c2a2ada8e0caf10c42308a8dfc6150c1e29da8dec13f0a3546ee307861515b946e62798512a36f178c2ef84c3084546d60d18544a3670cb41cd8380a3630cb41cd837e9843328430d8af095672acc610862115dd2ace30c861b15652b8e8d8861b0c2e2b8a8d8cc970c3e2bba8d7c049015d46b60b68538a3571e447b451a98cd6469e2c98652a343193432491a0a34b0e141c082f50559468e5498a911ec62a3a8d0c2750bcd467e3348652a33b13d4029804f0a312ae62778ab8a3230c048c84c4f89ce313a1e9c3d30a11466e0298400a33303c405750b78b6216b41fb90b6a32f19ac1b551958a9a194a8c9c0d30455075e04981d6a323084c1d8518f809602d2899c3cb22654636308918c982f305c30f861d1565305e5718621182d463630a8613155d462e272850aa313012c05846df86020b321d6c6df0e46086c1c2837f03460e1c0ea83ad01260c0416751878c26184460d518581ea02c28c1c3cd0b31460610d903aa2ff140c0de8550a2fb19a42ee517b878a12ec2395179889a011c22a5177801e21e28bac6650ca5433606180c5219945ce10d8217125945c633485e6a2df11dc259849a921324244c5516d8436237285cd0b90ae9458e2688578a2c30e2478d4853801e214a8adc02900560acc06b8476a2af034c06a90cca2a342c4339514580523fc289dc4db01b144de27e802ea07740ec337512d844e0362894c3cd08ed441e1cd9106a1631e1c3c7874d0ed242c2883c6670d1143fe33185870bcd439e33185e6a19b0acc0168476a16b13fc017509787d233ea848c3692117081c08b81c0a0670f442d7502b80ba1a32814c30d12a5402e137834ea003086c4e34ffb9f32194a7fac02f066a3f8e27f86529f8713fc0b490ca9f7f03b43a147638c222eca3acc7590ec53ee609390289f63107441b4fa18ce2143a00fc01f019e0aca271c4e30ce53e563b487230af218ec1d84f8b880e16da7bac67121d91e4e3c9875287d7136c1f5849a9e3b086c78dd02b1ed1098e1fb82630b5d3c363878f649e13183c64d4ed785d60c5a484c21912113b3e10d81d29d63196484f4ea7843615e487381d29d3f090c17982b29d3b10fc2f385ec9d37086c5e64e8f8c1e18444de4e898c1e18446424e878c1e184461e4e858c2e2712741cca10c2e)) (q (ReplayFast.packedGroup 6 0x498421148fb91f624c248dc329067d241e1308f108a1b24c428688fb8c32246a286c8fb09ca161c11a87c50bd2143449284f709f23de4861450d926624c433987870e9a143413088ff8c3623c2286c57707a21434091925491f724cc47389310b0e19cc3c887230cc6194c9848907064a0c9c47d91d111fd4c2618689069d270fcc2894e73a4c200ba6d8c5d3257108462348db08417082c1084dab8cc618ac2ef4ccd89f64a0a45bc26f116d331e6d58ccd198d36ae6d58285050639fa6d5ce73050e3a4a0fbc1f303d607dc6d5530793a60c3456052b58cb2156c7d9472b876e117c39583d68083010495a5195a32a0e12688c1d103963442880c465079d0d8611d83612201000e2578002a60b07bc07586ba9adb0bdc1594d638cbe09bc4104d5d896a10a234ecf6507121a7267ccd5d19f135866818d61039a35b26aecd5d039a358a375c6eb0d5901ae01a806a99a7335c0be8dc886b3370c0be8cd284ff09fc13d835904894c0e01383fea603092415552ff84120df47bf52fd84923eea6ccc1ef1b3101ae143806aa5f70ee4253840ea5f3186c30b8a9e9aaf046c0ba4cb1863a0de2655c20b037d30266ab8cb11955263660481511621236e4d888db043a263297bc0f7040208c2121c24305e609e297accf5008a030c80440f981f24bce1768316a5c3472c10081e0a51b045c94644bb81ee08c21e2c4bb078a10aa008c34f25c2016400852f188d21552977c18725db043c0b852eb85f609fa974c20d02e54b9e0b2819ea5cb127c26a529da4b600bc0998340a1c30dbc192929d21c14b8e0a28516a3d719342a88555079a47aa970c34b069e07e40aa52df897a11c296ec14921ad4b6e2318498a5b311bc2a752798bb2114a8efc053251143861b79278944b12348704a238aca423a389c7130a8128865108a230c4a289264cc06123be045c0174c2399321874611429b854e0a6c413504781da411a35ac0570d694b5e122827c8fef023c04582cb0fed4b568af8fbaa5a7023c17980d8a12b0abc155824b0c0939d673a90950ee5355e0bf817d1aad4b462c48606a2ef163c8554f279f5e22d42bc4cc180ca018429b883089e3041c2788526917b069c81a48b7863a0d2a45ac3d11123131c227487988623c9a42fc66500ca018427d85650a71200e0bd8179198108d611a880290430c741c4834a846b22dc41082350bd245da11ac235104322f442f80d1019e18d400788790c36186430b8821112222d41f485892469217e031806510be43fc45bd2d11169217e45e885f116e02fc0678317061a018c748830d00ca3b6c2da8ee8a5a3185c45e52cf8bb2495a966c36f06814a1e0bc92869e67156479952cb815a1262465c0e11195444601691108ac301642b0501380b2404a7eac1eb1fa90e560f78394800f0164003528783da4a1a964c0451fb93eb60288fad02994b1e2c88422a58b085c36e43fd80a20ff24f8c74913e11b7627481270a161b747f352c3843615d2960d2c11942186461152c18c1e184c6124047808e01f295fc6071bae179a8e6c08d0116473295ec08b0122126295dc08d01221552460c8c119e54ae60b48cd4a4c3496493052b782ba0daa8e8c389075105660d485210dae1b1c0ac4f49a3a200bc09881b509fe3d2295ac0ef01654ace2c583e50b554a560608229252932c60bf817919614ac6327864706d14abe2eb8652a55b19ac2f152ab89ea13e47f852a98b1a096c2d652a7822a0792952c1ff1fe14a8e0c58536a54300bc0da91de9e93057c09046b39e921aca8fbc66d23ed4a7e7458cf305063a8a933c26524cd4a7611d8feca5370c9487d529987ca13dc28c4d59847a35627f1c6691fc545168a282aaa52f3ab476482b91a7d473605e80c723994a567f881e2a51302449444fe5827a3f92108c211070139de0da813703c934ce6998ea91a720af473e4d339cee0adc15f8d329cef34b415c8e76a52704f41185291826e06dc0f25237836e48da761c4fb1d854a3e19e8f00a51b081c0b7528b847a0ac28afc327068105b6103811702d93a861048ff099e333c48af8ea0a5130efc0174d5981ae0aaa656ccb31ada35646565287820e0552659d287196605fc6d4528782f205ec65f4f3389523cca942c2f505654a0e1e58470a5030184106811b226e05d293fc36b06ce08340b7527da4e21e269308788a4f7335c76482851d2d49e60b28fed219249de17c827aa4eb130421247159cd233cc7738de90e2a3a8a939c1af03c208040905271864a3b0a937c46f217d487628181b7243a47ac2aa521d8a9e154423981b71f3d313e90e8c4f186149b60d98550a4cf3de492d9266a4d719ac92c8652a4d3496c3295267826e0d02932c36b24c7046c32952618cda3f8a92fc5ad0c9e162c2c6834324bb04dc017525b86520cac0175259865e49623cac04d0f294966198802ea4af0bec13d400180b6000291dd23b239549561a28343064a0dc2929cd7306860ca4017525182920d12927c1b3044e0782926ccd91d960a1474c41399ece00bc09c8514a497079c0f282271fe1492613082d29fdb19b47f65247815a125a922c13d0689490e77592419d920e9c722523f80a20ff419283c2a19705ac865411382260454329523d818a0354118512d845244b291dc20503c11de667987791aa148e608c8534a46f140c2a84d9b85e2) (ReplayFast.packedGroup 6 0x45b68b6890a9fe715cc7f9853e8f1715f42c2868a8d9f054436746c18cbe22da278d08d06d90a3e3c58f6c844309bc147412b89ce196433790b90f0e1e143c7874d0eaa1da48768faf0a4e13c42b9803f03da05e409580eb0d8208829d2c21d0ae94e8e13a824c8ebf0c743af50918cce46cc196839b21214e862c390c2a31b0f448c6539f8afa480a093c1271ee933966728f38a33b13d48ce9058a73b0dbc94e81411fc14e662349398a737262c30b8990a733182c304864d0cf6153a9cbc5690aa6153c10486490d113dfe2a9854f1efe192432691070d1243cc30645678ace49b29cac62b0e2d4e4e333927ea723163c2c982b2a71f098492a538d88d21a4c281814d00a201246e946f9810e1be29c5c2a9049909161b4836b05f209129c4c65109ee13e47bc932f0a220d0a93ec32524f94e1e7e9834aa1c3438483e5385870e1a22907d20f005d4e0e18e877ca703159427d90bca5d74cec32692f0a21f19647f7417d82fa32a2322c57d0cba1912810c58926764cbc6e9823d00960b1c81051058b8e4baa6c0c3e90b6133f667e8d8102d2443a66fc4ab2209337666f847f19b94dfe4368dd0998700c401d803d1985108e1e48422a6fb0064014814ca327030c8c9537b828e04dc2f753799efa113c9bbc4b308e14dd6027804b03c94dce05e80c7045d44de08a9136a6e316ac838858b22dd4866192929b243148d68599234a4a7098492951858222070272ec049230934a672e84831a5102c602480b0a6df0f2421350d9a1b20d0a9b6c5030a023de29b5c22d1c894da601682ab05620bdc27653678b2e4cea9b2c37d0dd14d8e014801704cd4d86022807c88eb0a8c16843cd879a11d29afc26521a134d60a38d34a6bb051c86850318cde0c34818502f8cde40bc146535ba4b60d0a9acc3f50a314326192833f2192097c0b4802ea6af048c8ae5355842e41aa367c67303021b3c3c7535386de41f29a8c591083e17729a7c04f008a06727f6c32506de3fb2865c41d229d34d612f90d09a5f15b486542bf857e34ec69782b71a694d36324865106d14d2e92b8606a693034c13d4ce599c210d4672533180c64cc2669ccd31c894d1e2798e92a68b0cac09b90d287cf0f9c28d53438552350c83853419d460d246f443d589ce0f54284533f802e04dc87c533d8546182a99dc4690c154ce612f814b0685408605780c301ea3ed41564eab805e3d9c90a4e7f817e21cc07f91df092d39e624984990d6303d405741fd894607f43584c0381d2408229ec53d18050afe15f8eab057a39fa15fc2bf057239e283bc0eb20ed44161db9104a66f03cc6cd5335811602a49505123891e448a999c0c304f14cc611d905aa1ef0cdc82d431585d60c52122c24504f53a6603d90f71d31408616e9020a07b1284217903ca65f16242d7511983e24462178c10105e1047608e811f23514abe1c082b2a353174c2ed8652a343174495750238d0617fc329443f887e4182197c32f234246a2206c4a505d24082178c2f12045001e003840ca0cf10bc833532d84920aca995c58f0c02177a035c0e700d54ca62e6827a88231b3439c841089871484208431585860c52215c4c308550836106817487730ee420753278c723efa931c11924c5135e25184d6a1fb110c2e690f70849416e1e190fc841f083c0b74897889601fa173c4bd20b505860b08368800703b417382850866000a2e1c5c3112d4b962f48576814302840f34ce1a5ca33842198f24a5cb10bc2188ceca02b0cfc7f08d8f809e05326c3c2871d15340616d874299ff238c0e24cfd8cda14ca3d0ccfd1b0d1ace3598d8f09063402359c48708f633fa040c08105c617ec25587a10d651abe071847f093e1abc04b4e9980361092170c08705c11d1602984028e4b0374392445f88f63a642fd87450e7a117a74cc47b25c9056e0ad81208d5f1abc26a4e81891a45ea4a7d015000e003420648e79d023a641418cd891c70e14104837e91ab2354471821d0432251a471ca15042e253a46ac8e711c6086c46a4ce3886610bc671506f839a41ba7f3c21b1fcd467e279919e9f8f04f46af4d61899e15e234ec3090d39344e27481270a1521367b48fc71ec9117614a80910116023c04680951a62344c22e81a71099015602a8d60a64b0fcc95e51b987da46e2991c08b011e0b3a990c14521894c7e045808f05a10b861709012a28702440479142a63b192c32785dca637449c1f492bc9a3f073c68f53058e724c1282ac08f011a4152492c6630b1e2492930c64b067d469e2c392609b230fcc6c890c2a087198c8d3401f85a20b4c00f904299571554655854ea633023c048906288730a8c21c931785a203cc058425b8b1a096c86150999f46457c027930c8e5f1cbc39340ef88a6115407784918922426298ac18b0a654c4e2c2801081df03d40778454a623108429b5233a46645c420e85f4a61f163c303530d85460aa413352038cbe480a985c58f261318ac30346df87123d941d482930dbd48e691c90749eeb19647ba52618486179a82dc3cb0a8e11da496c113005d1a4e2aa86930a9d23c632985e7048a23c2492c62b0bb923ee00c905a91e30be41ad82788f8b012405a450d8a1a24b430b89308a1b198c3e282350b0e24c428688fb212e16ac1f183f70c36183c478892f255236ac31592d10e2e00bc2ee824308c6)))) (q (q (ReplayFast.packedGroup 6 0x1806015811f24d102762d9802f07664a6c28083cb0382072425f809d1a1912fe436937f097e342224fc49f25ea0c9497a80452012030c88e866b017a017c1b486010bde04441a04601808a402497a80c3223a19ac06080bd208208ec02f86530682047c7b3892d029a14048a291b11fe1127e02290090186447407d8179093e171c2e8c5d90899127e22392f5008a4024061911d0b6603ec06d900502f210b402f90fd20a20ad41928fe1093e0ecc94d911107960724682809d10da4dfc25fc4871bb9027604e8de3072a1aac399840f1bb1127e97a80452012030c88e866b01f6036c06280bd200a3ea4820823b125a17042c78dd51bca37146878dad1b3a37b46ed849f007a07ac25282dd2055127e23c886d08e637442438d08888f4bd402290090186447433580bd0476017c2e9841724b224b41a04179889205e221ec14f03da07dc0fd8df8881b19ac11d85dd0b224e721dcc08701123ae21cac4a1094a127c79b42e194ca27841848a1c82f3111c0bc82e11bca111c6f88efa85c305e494782e105f633d47f08df11bd10b86947804504760e5417084bf085a10f49478179081a33241dc843d263a0d021dcccc90b6608ec13c82d51fee128402e904b1be236b46f08dcf01124c141dc44bfa51e08ec02283bf097e180412182791992035c2e89051261e11cc24782ce8ba30efc2e84601a51e08ec0228395872a0c422e8c3e925a211ca25fc3bf008a017c11d9289012210f492b82fb0bae174467a926b24b2140c25f91e307d24534736905085c3409c94782e0881b376c6f88ef482f305e4734904b1e010c46206827a82f34a3c21e842d008a017c6d78311068e05e489283950ba2364c3b986cd0e723d042d9808f1b2a130c1df860124d60b9c7ad4179885a10f46d78311251e05e4170ce0f1f5105e66fd911d085a10f46d78311072a19ac2d983470426053c94780450476017c7878dab07d20c948919009017a416c08284bf02f2403c7f0417981d607b46c981790ee63e94170512386de066a787c42d087a36bc188928f1cd90b866ca8eb71e1e3cd424f82e09b2b12846ca4e6d9c1e40141674395a51e0e526fdc42d087a36bc188928f008a10360618e0f20110c4607581ed00b208ec121902704f23fdc66480c305aa0bec2d98ee71e823afc7898f5f0942021c1d38639081a0c4439982b5057236548918d509b5f111c7aa4d9587723d3a6aac1cd0fc91ca60c2810f203205ba1cac729087a355433585dd0b1e111c0229051056a0d1c6fd8e0f1fc23ea4802900f1be20b3c74f83731cd236546f28ddb1b9e371468784a500ba020c1ca4d959b26424c6a84d55808a414415a83471b5e36546fd8e0f1fc239b48028df11aaa424c6f64dfb9c1e4102394c729087a33ea6f8c18d06ae4bd26d7c33d1e0d040683d80d7020136962888f989b333dac3294d97970e266410d8be285bf08e416f82988b2f165c150860683eb07d40f981ed03f237c20facd9703d607d46d24d979b32365a6cfcdfb1b5e07ac6cf4dfb83e607b46fd51e985460b3a25fc4bf24ae44f428191a0a1fb17a43945067837a3a6628181208b9b110c87e85cd005a3a64061827aa08b419c7dad045210d3cb606080d509c13c8e7da91e921793abe7968eaf0bf63c8a9dad3b51f2d36de02c805b1b6d4cce999807a925b017c021892ca79b13ec2995327894a4c9a3ccc03901c20ae408481cf0f311af608386bd20194f2e1928fe10ca614441b241018202138218cc4970632124a906c0ad22dd2bc6578920ca7930a8412653c79d26193486153c5914e4f0e1f485f2a70f4e1c1d540118b0a160c00846dd84321b72981c21b034e1c32943d14b1ac51f869d787e11ac547960c5822c8e1b0e2438693ae8eb347943ac92c281ef03dc35b5131802a4c0a897c5e91e2132c6622861317fd1b9674789c48d331a641e9412f87120c747b48f1b22621e1c3c8817903e2041c943870f0e461b1c7b28cb107521b9404382d7039644bc074812f0aba088a9e0c27b224a0bb416553bf8c262d5a9dec64f0c9a05a409053bb96ae18745bb53b98c2e18645a953b781f640229a6c66d26994ed693a8cd4a3df4aa48f74713834e13a43898cb0a69b14d444dd34d05f2226a9d9ce0d0c7238ba040c1cd03d6037c040489781f6225a9d8c1210bdd4ebe1c48cb09adf35bc4018daca6a32ff43078bfe976f28ac30b8a2e8ec71d8c5db52f789f615943e18665211a14ca74dcb370c222cfa6a5cbc10c222f224c7c98f126e184449d498f8c2e183c49a491d923a185c490492f931e2edc4d98217125d1496498890d0436237a244cc911d362722240c481090a12246a541438cb213bc2ad8524826b04d40a1802e898712b42614205840a08c2823c4a5208d0fae01483eaa0cf128483352d38cd24d427edc2c71fb536ae0229050944b163c6d5418983124bda259c4b314494b2603192d2838f081c0e3449181ea1242888c02722211e2619287889d3b3a742fa526580be4b2290ec33124c90e56074839487d7005c90e409f813e0faa138c0f104e13f760278fdca75b09f413d834705aa404a9d5c04d077e123c1ff514586fa03040618ea1228a044405053a98a963e6a672c2f70c02429244dc649113533866708ce51e314e9e323864f26dd45b61f484929f1f335c7c78ef8931f45b410c821d131d) (q (ReplayFast.packedGroup 6 0x8ec03b814f02b2060c66492770102064c958818f0826173413d934d1136035c06980c9068e4494311844b02ee05e421686670d1224b42b783cf0a76152c0df814f03ea3b1c7088059010a042c80686c50d8e1b540d682fb095e300c73042fb9d660dd478541bfa4ee053c0fa912500b212940df8e0d010a042c9d681ef81d639020dfd327010e0214700418382b201dc0a7823b0bae060c0ac8077029e08ec0bc849f04ee19ac0228081027a04cc0c98075031e017c1cd83a31b5e06fc0f7808b1dee38547778e471a8212640e684830fc907be2f7802f01b2105c7b84183808a0564040823b0266017c13c80c905f617bc8fd802e82b3020419e92f5008a4024061911d0cd603ec06d80c5017a0d1c0409019200a3ea40c78077029e05e4216823b00be11042e685e90b82171c0f7905106760da468488f1125a0f2c1d991110392171c2e085b30ade125416786051d3e0dcc1be843d088e0564044853d03063d5c2538f388a7b3cac78c84a785ba01720accf311e9a0564713418380b211ec25392fb1e860b740c144a78e621ccc36a87470352411c71744479db63b547728edf1dc2383423d853c8883011480480fb02f2111c22643b987363a7a188c0591db235147978e5505ba12ac0f68e4e83df19b429a8cd50ca21802040c23b0102332402283108103020411d817903de0ee42638337201e01dc0a7804500be129c0bc81ef08820ee4263844c8d4b0c141868af28883011403b814f0102403c11d849f2012031406080bd0cd60cdc02f92cf083a1102314c08701060224698409d9a120272071c0e301d634aa2edcf670a31129e13c86a50192035c17d8d05089a176c220c5d3094d0ee611d808102f207bc35c836f0c521104022827900ee0bec16a80d7201e090c8138075209616cc21684df212e414416784b31dce0ee47af8f131cd23d0479481f901d21d861da805c8d73011480480fb0c533d540f7c081201e011411d805f0b9617042e3833703de383c80480bd0182031468486ab0c0347dc73944b99a7239048498d7683df020411d8045066e171c2e085cb201e01dc0a7805f04f21a9406480d71a0a129a04ec6011fe102061a08081064a4bd2040c0810476171c22580771c1e090c81382791fee027208cc059030614847a98e2b1eba046477241839e7238847a18edb02330214993409d85aa16cc02c8ef91dd607e47818ec9094a18e407686291d5a1d8435c40818476011402f8341064a09e406482fb097101de11d804500be027403b8081030a37c40f7834122be0464192827903064a7406982fb25a605d20f7c18503dd020604e823b0102175e664927703ef199c37841ef9c1e3322040c077013a08ec022805f03ee020424f8279019207bc825818f068212e698e841724b507be11d809d02f201dc040849f0972409c13c82d5048607dc2d9842d1b5a07bc6e28ded01d237546ed8dbd076a021c02e41ef83de373a02ec05d095e407a25cc09d0476020424f805f008a09e40648d0501ae034c0fb85db0ba6105c92d84a79a121aaa040c1f7047605e403b809d008a017c8078ff706b60d0470f818f0102110420b929d011a022c0488495097e343c6d68d551b39020687e840d20a20234047808b0122450c15a8ded1a1e36b46f08dbd010236720fbc17900ee027403a804500be0bec67a832506de0d040c78cfb0bae1bc42ec844d05f6414483d844d097207dc1d180d883ef0ad4046808f011602446ce8dd51b8a343c6ed8de11b7a1a1c0fb805d094e0b5c727449f8cd61bc203bc0771992199c24f823b00ee49dc664809d0de30c94378449f80ee332404e835f830a383a134c4ef172901de1af8077047601142f4809d06de383c0a2818f0246387c82885c70b8217340bc824f04d2019c02f8d9501160b24163939d1a0a4c3c2e883cf09ca127c6e1939b1b7640a44e2449f9b7637346d4821b18a6323c24f8a529b9b373430b8bc89b9b2e8c5e1910f172d36ee6dd8dcd0bf6377a6cac23b013a0d7c02f8d951b5f02442e8939c9b2b0d7c03b80450bd202741b785cb064a0da413b90510b8e1c5c1cd87210ee73a7c167435f80ee011411d85c70b82172c02f82791fee032406980d71a0a0d7c19d8d951a121dca1afc5c71fee172c1af8d958ab21a221afc05f008a08ec04e807704f2032468280d701a6170403a85cb0ee60d7c117819b066e342632983518a060d42682c7f309fa42d23b9c56f1bcd0d7e11d82790192011403b85c1013a172c02f835f209637221afc19b03c20cdc0db865306a314040174077808a17a42e3809d089601dc1b081851be2383c1219027261e3be41a88f030c723b221a8d2431a9504765a18bcd07122e0a04ec09d25ea0d7c6f880452012030c88e80bd0476017c1a0810f241e1ca204ec09d008a4024061911d01f602f40bc823b00be0d4408e844c8ba30f2c94d411d882e04740174351813a011480480c3223a03ec0bc85d106a1127e32c902e86a3017c0229009017a030c88e92f5093e0d4419e809d201e19ac07d80c5018205e411d877290db19349d84773889a105c20e802f1d321aae2b78688813b4bd424f8351201e011480480c3223a03ec06d80c5018202f48028fa902f210b411d805f0b9a17a42e085c720a20cf415a809d0cd6194c16792af0e2e0f2c0178e9909364a0a04ec66b013a) (ReplayFast.packedGroup 6 0x44742d9800d00ee020c040809c816f23c49b291b10dd102762508177068e394c0f69013020e36240c98eec810340f404087310b361aa482882b5210d0206243803d085e0ed481e872f07ad01de02e8045001208ec99993611c1e064c6e4400d808a002403d80c3223a017c9b080bd04764ccc20685c100ee0204006808580be011411d8009266601ec061911d0cd602f41928d0926c2387c0608dd7010a194c7b583808103017c022823b001201ec061911d26c202f4999840d0b8201dc7c3814f093e0204042c045001201ec9b0823b26660dbc1928dab0186447433592d50bca10f485f407780ee00249b0804504764ccc70781931e0501de16e807700be0114004807b018644749b080bd04764ccc20682b50b8219ac1a38f8701ee3824042835b097210f41cd8152810b0b741748ed080ef00247c3807705d20b7404283611da102160048f871b8501de0048f8700ee371c6f88ecc80ef0b6c6f583611e29003600680771be23c0a040c08105c60b7475440819dd20b5c760407780123e1c0068dbf05ae371a02ec045001208ec999835f26c100360048f8705d20b8c16e8db906c23a92004c0450476017c216817900ee053c040815902ee01d40c981830896173400482d5223a33d42d985cb0bd217042e3834720a204f419d849f00ba0274006808b05920b1c365878108f2174405c80b7010a104476d82d71d69021639a87330d921d1c80693b309a9003602f8045047602040ac81930306173400482d5223a33d42e585c10b8e17a409e833b00ee053c24f809d085a05dc03a844b00ba414415a83470b6605e400680851e863cac6a98fb50821021617182dd010a4034366873908223b6c18a8eb4813b111c47840859c1a0c54702405d9eae0b8c16e8ebb062a3b82006c15900120b5488e8cf50476017c6d7400981f202740ac8081047601140c1800924ee17a409e8133028a41442e385c1032616cc7fb834706b60d8c225818f001a15642e68077029e14dc0fd817702f210b402f88f1087a111c07487810766017436584790232055c36286cd0e7a1ce426180851e5e0dd478b8cdf1d6501762e385b3068e07ec0bb842d0c5206fc0d6808501c601720dfcf330bd2414415a85b303f605dc02c842d06ea0b9c188810b0a420bea074c0270aa6141204ec081047601140c1800924ee17a482885c70b823fdc1ad836305f200342ac85cd0896056403a805f1fb60c5421e8153098a489a004c15900ee053c0049125093e090a004c183001a156400485cb0b8e1a22004c1590306173403b800d03f6112c040819302ee063c216823b0826332413d9257068e034c004809d09460214290800701da07ba042c08501da0ee2042c4a303f601640428e231c1a37cc7018639010e135a04ec1771dfa3b1c77884b103f6148400380e91cc100360ac8077047600346649277037d002609e809c800f253c004800683ef07b40fc8e4a837f053c0fb409da14e43a2006c183010205640c980450476017c2e585c1026604f419d8653001a02342238d0904863fdc1bf81c4801b027423c81bf0c460114216817900ee02040c7815902ee060c22585cd0b66172c2e0823b0bd204f419d86cb073212941db81ed088203ac828800d068e090c813838502a5003602c808508be1aec8098739001a103c70e847f1a2d117e04180891a310216042901c8883020411d8183067617042e5843c876f0edc693843d8122194c1e5892c876f11fc23d8d22873311e41cc8e511cc6194c13c8d28873335340f680df1e4a020c23c84830ec23cec79783958ca609e62a384bd250506fe04e84790306112c0ac808102f206fc2e3813d0d963d5c79584871aa507d678f84871a9106fe0408159032608ec0df409d8306112c0408159032608ec04e827903ea0dd492b8efc86eb171c7ab4279830602040ac819300ee053c022823b00be441413c8cc90192034c06b85cb0b82341419d8d090ade3c120fac09d01f2060c2e6808102b2064c0c78077008a08ec02f81ad037f495c78141ad868e05dc0a7842d047616cc2e585c10b8e04f419d86531b5e111c1ca8d9f1dd203b47a8808900b21aec809873902164bec71141538c0a1dca04ec1830b9a02040ac8193031e01dc0bc804500be06b42e585c102a60e6407c833b029e10b411d837504f23fdc06480d301ae429c6828d090ade02740df843d03e90dd609e85b302ee0d1c3298daf088e0dd41db8411a5f640f479043b78822387470c83b70881111e0468f731a124612220c4a51c1a380c70e8e190c7203b422f4411894a016404281f302164c9c80983b981d638fa1ccc23b030605642e0862300ee053c02f8243093e36bc30283b886eb1cd439986c90e8e40348238e0c82a7020411d8045030606b42f4833b02b204f40999051056a17042e585b30c461734225807502ee063c03b814f02f210b402f8153011e0c541218fdb125a0d1c24f8daf0c0a0ecc88b8e9f07324b2424e8311081e1cd4364900d1c510c461888f1685cf386c7058d1b1c9e38920a9c5b30c4608ec9878153011a342467f81c082a73d4c71481f300b2021408583751d663c5c72a865305ce3cbc2558cdf0e7e1c6436386bb02a603a41a390271db10dd62578f251d76194c1da82e7081e3d1c398873d19bd0bee208815483eb01649938ee4837f021c0428e06835b))) (q (q (ReplayFast.packedGroup 6 0x19447e58801061a228a032c021017201940978179027a434432d866f0f221c8c3c3870f02a6065c34287f90dbe1fd20cbc7910e461e1c3878153061a0c1442886df105505e60a98065017207240bb800f00be05e440583051056098446386110c3a233c44c80ad0ef2060c2f6417982a60c2418687f504c2185c402412f82f20192096c0ad05a5019609780b90042033c05f8317027a054c032806300c2017c0cc8213046a3b6c7488dc30a420d242ba812d075d04be0328061033e22bc66a8197119a04bc6534197833e065c010419f804202e40cf88ad0042196c0a9866f0f221c8c30b88a90c36183c40f83a911560e241c18848833f196c03280610a6e1564030805f046a42e409e915c817302e40108f690f221c8c0cf915902a6018c0308e911b860d241d4419f817200840a9819f046a054c0318061043608cc71b81f71b51067e3ea830d0fd902e601080b902f2065e06780bf00c6203418b8c6282f3234c0a9830d101902e646680b9025f17a44698617119102e6032805f08aa114c26383d100c2017c11a82330332048c287874d0fe2094a003c4ad01da1484003406fa07615e41d580ed0c76121468040218042018402f8199024601bc417808180be01840a2819880df01bc87687510f1e3db441f406f8042054c11a806100be33042ac8199024620fc0a2882f0c7e4b0c09e87d6804308d410980211982156441f84e30ae900860008191042608d441f806500be3db43c3878f0e9a1da48e9883321ae3c9c41740018042000404087bb00de033404080bf0462008400087bb0fa6054c3de8f6d0f0e05e438787ad017205240f0915f03464ebc3d740b9804202043e982350f7a3db43c787690cb2054c3d1821b032e4b0a040c0cd017e07b40cf4001800200843e9806100be020409e819c8103000401087d30466067a000c23502f2054c0d6812f0002020405c883103ea19bc3c88723032e04f48af8849037f0e241d541978042054c032806300c2017c1198da31c8638cc65e879d2075020603280610a6e02042ac81231051000609781ad02a6008406680bf00ca018c030805f0f3608c43d68da31c8638cc65e865b1ed20d2485c8791095a07ec3918001075d04be0d681530042084c10d8197033e1eb432d8f690f0e1d340df812322be1ebc09781ee837f00843ef885f0f7d065e030805f0f7a1f9c09e8196835b008406780cd00c2017c7b684e70f0e1d342858123037e084c0cb87ad22be37241d281ac837f3db43c3874d1f5e0f443c78769037e019402f88910af107d605c90b883df3ecc33787870f1e1d343ad876910be1efc274825507a212147f987b6804300840fa41bf83de06fa0fbc3491e3507d6030805f19a506fe030805f037d067e030805f033d07be06680bf03de08c20f9c149108614620f7c0cd017e07b6117813d010106fe0cf8cd30f6906b6775806306923a5a0bcc66722a5055e98690a682a721a43fd8157019e02fc18b815300c6017c678415782f2054c06880cd046a15bc435885b0cb219bc3c787691a4a21543c3874d10a6018402f90e510ae055c2738fef26ae42e20bcc86b02a6214c032805f0cca217c42e823522ca215c33987870f1e1d343b48255116a15ca0a9c86b10a6054c43281790bd2185c430418380ca018c2c7862b21cd05e60a9886502b3198c0328063144a453c4614153846a054c31288670c46156403280610a6e216c2ad885d02b21dac32690bc82b3186442a415790b6033405f82310f66018402f8857196643b20a9c55902a6442442d41538b66054c32b866f0f0e1d3411a80cf01a218d42ac86190ab6215442e90bd08d2193427a860b10ae3ebc1e88dd30c36185c4078861058e16ba0a9c55900ca018429b885b00ca01847a185211bd504661438cca81f3051486b40e980a247c206dc67d215502e632c865b1061027604e8cef10f23cf2040c05f010102de302860b05ee4c0204ec6a319c6339a040c061033901762c6823b0b5900361c488b722563fa2004c0450476002403d933326c2030c88e800d0cd602f402f832507924e72006c23b008a0024999807b01864474006805d01010216838930c81034d8433e849e80ef3ca47a0842f1ea901665d78bb90ab62e9a006c00926c2020400681931de5003604080091c12351c05c808100ee0034022800900f6030c88e805f26c202f411d9333081a17043358177068e036c07b808300b235a472d8107094a404c0f981f903f637cc72480b71cb1016605c808100ee016402280091c1208ec99993611f0e01ec061911d0cd6017c05e840d0b8202740068177068e036c0f680e91b1a360c6ba84a5090e00f434682b5057202146b840e983da020c0838e75202612940fa40b981020114004807b01f63ce2040c045001208ec999936106de0114004807b0186447402f9361017a08ec999840d1c1203ec33585c1013a020469e8045001201ec061911d00be4d8405e823b2666103407b80db01f60d1c33585c1001a027403b8081017205dc04180e91ad6399408384af202607cc0fd81f71bea02dc73140e9810600249b0817704760114999834700f603ec06d80e9095e3d5a074c1ed2026041c6bd40b980ce064c7c7409d8b52383c19e93ca81030114004936104764ccc70480811c1e064c69f408184760024022933326c203dc03d80db0186) (ReplayFast.packedGroup 6 0x3d2221ec001225910be000925e88270004944441180021e22207c00124cd1036000927c8273000409c43d78002496a1dcc00122750ede00090b6876b00046a143af800244421ccc00122050dde000910a86eb0004824436580021e0217cc0011ef10b9e0008f7a81b3000406c402f800200ba171c0011ecd00fe01f82f8852f16548fc40dba3664a341b4403f852e0b9c14b82e3052e036c01f83651b2e0dd458391b106c20a8c1b143759e360e1c1b090a906c50d9630b829781b600fc5f68beb170a2f844cb832725f2183c5f482a323620eb48d58b0481b70dd414b912706ee00fc886866506ca036c1b04365904e0c9c69a8365259644d49064375807e0a5c1bb910d17da2fac5f08bdd09d20dd21c9c1f521550e0e8e98eb10ecd0dde01f83770706185c1b08363170e2fd46cb82a323622c1c91190a687070a5c1bb803f17da2fac5c28bd917c2265c32c821b213e1d9c8e992f90c1e2f745f482a327310dde1bb83830c2e2f6a1c1c03f07060ddc273861706c20d8c5fa839317c5036e0568d35054639dc85381f501b50e4e05682a3216246c47b48b0687070ddc1bcc61d0c2e2f421bbc03f17da2fac5ec8be109ce09b45e78375a5f2183c0568be921620a8c7b491b116090d8e308861717e10d8630f861715490d6e7ce85e6864745ec41b410186aa4ba201fc101007e0b8a174c65909ce19bc3c3874d270616747d7403f86b62f5c1918101007e0ba42ac856517b6139c32c8be30cde42e430f8d97154a02b485842e986b600fc191810106c219645ed938105d10d86000835b17ae00fc0808323111a19bc3c3861f0c221d345528bf108d24e0485e939517b619342f58faf2676167c1508e8b04be0d421afc4e70cb202b4858866e86b7185c08043238202185c1368bd082032e1401f832317d6183c97c8be908d24e642fa8a1f053a0c347738101062e03cc24b432384da2f3a190c55b0eb10c560519294862302b496581e508b246d217dc58f257d00fe01f82f997ae185c5ea42e38c2e2fd2037c0ad05a100fe01f806f05c60ba63088bf085c700fc084c61700df2fac3078be8807f0a5c01f806f0c2e2f7a037c297007e042430b8b870c2e2fd430f8aa509d20b8c583806f17de00043158597272a119c2c7866717ea2234192939d0ca617d448a892517c6436c7ce8529270901be30b8887111613a432b8fe90f0e1e3c3c8874d0ed21c8c5f1850b04aa048c7f0836f122a436c10e93a5071a157403742e385c6196c5f7866f0c564c3c3c382931e190b9e30b8b868213185c5a7403f97ba2d345f68beb170a0b9c582803f17ce4be49ca845909d204242ac875d0a7d0426000862b0b2e4e54233866711021a245f0838721b64e74489403f97ba2d345f58bed09d221fc43d85f708f2195c7f7866f02461e1c97c861b0e9a1d6c08482550c4e00fc39585450346069c4cb80ad03c9042632b84e91fde19bc3c3878d0e1e1d343b88255007e0ba432085850b060f5c3c5872d02121bfc1bc837b07160a62174c77d0b6e0c8c19083b50d150b9e5f58bed063a196c1c4861b153e19bc3c387910e1e1c8c1bc83770752069c14983011ace265a171c6570afa0c74348429784da0a5a16dc02923b10af67be9394852f2f4430b8bce84db186430e8bea84a70ccc154837e846f0cd40af9066842342f4108864d08d24cec97f8552846b17cc2d642338be6370201bc0370d6907de000835125b200ba0fac0010e6d07be3159176832f34d40cb41ed8aca14ca0d6cfdf0af1067e14f80ad033e0f041e58498833f0004950802f06fa4a9a0cbc0011b4e42ec14f835083074a940f3417987c2144a04bc37d038500ee01d82bd046e025c816829682b3148482241538002051c92e412f81fa3b5a068c2752449033e087816e819b498c0b740bf99ba328a05cc5811f15020613088d080c7139c9c1406181020d0a02fc149215a00863288514801f0c741368393069500060a98063046a08740668021017e08c4007806100be32fc656916900020a0c7184001867a0002031c02100c61f1c30b87d080c7008400087b500c60dc426487af0fa6217c3df8153046a02e49c78261024644bc3e58fe90f0e1b6c3a68fe70fbe22c205cc0210f52186c3e8406380421f4c01087bd02a60004007806300c23db41b88791064a199c391836d070e0ea418687d08103194428c400f801e02e40678081100e17a43fe40cf82b2201c05cc80d001e1ff401087a722b2195c405866f0f221c8c05c80810fea09843078809265e0fa430c87fe8103020440240b982a6018402f830906b21b8a040c617101501962f68cc6804300041b78021001e222406780bf00c6017c3fe83170102019466385f30c1e060c4414081801e222430b887c80cb098430d88148043019401080b904c204bc1f680d1010104be451861b103502e60108001067a02e41f3812f1132187446340d1a37a08ca05cc06502f1008605c802100ca02044518619111d02e606780bf062e02e4010806502a6034403183e9212e4cbc31a80811146200479f889f11420c3474a40b980ca02e40bcc8a30c2e2272010c021046504be30b8619112502e601080cd017e018402f8145045e0662010c065004204f41a188a50ca23f2a010c0b900ca00840a9813d21a20d0c3288fcb108e3da41c48694817301940a9813d0686)) (q (ReplayFast.packedGroup 6 0x4e0c3c34857974643b45cb45918b22105c1ed85012201215633185b290a713dc17c47ff8a3209943ff41d78cde40ec3c383010db6075c169485192f227144b6899111722622424cdff0ca51b8e4e986e3141d211e3098c068f0732143c189bc9087196432d8b208fe30cfc3f8834287df0fbc027851a836320e485381b10536036241fcfa324124342419c65b0cae2cca418cb690ab62d8a417c45508ae105c201480b84be05048684365864e0d948af4163883a202c3288163041614da415c95313ba0254516482999f2344468f8dee9003195c400481f829207cc1a083ef07ba0f5a40dc56709f648dc8d648158ca248e2407c33f068a051c1eb480d82a60f5c1a0480b8cd210748274809864e3e8c852837e8b9b0ca42e648078cd2432a402c21b0e91200632c865b163d1d7e3af82cc8fff097417147fd82924a6402f85150ff713e417c47d7992e2cdc5728b770fae2f023fcc3e506520cb23fad0d11f461fc60a2837082b706ec0ad47ed89fe0be23f3c827191a2ee45978add0fae2dc23f2c7e517e2185455247e58c1e186c55147d7852a21323eac4bb0082079a3e9c3e30b5505861d181608fa30b4416680f301611f2e96890630f8f18b4238478ba24a1e2a37fc667073646c489286fe8f7f044c0a647bda6a2186465847bb8096013c0f347b7887a079a3d3c94713ee069c50947898cae1e9c3c447b580ea06623d9c3f30b551ebe17185128f5b186c30c8ab0826304c436447a99722188454d47a78c1e186c57447a39276185447b479d82223eaa3cdc16903351e2e13d82ed05991e2664e861515d51e0606180d709bd14f6196853c8ee744949a546b5a51a1ad23b3c16906d91d8622b8e3503311d7e8c482ce833b335c6be817f1c89066e17c858b081903de0ce80f703351d762c593b484ff0bb413f422f818a035411747599f82044a3a8c00908a51d1e016801b04cd1a8635084bd0d25159e27d85668d2713d4349473f85c6194a39ec4f50ca5121617184848e73105c28291a8875f006c1d74719a51a20e22f0c6f7007d0cb60a58718826b13dc171813507ea146a06dc32d01b513062f085df09824b1a2eec64d0a52177239bc15303cd1cd632685d30a711cce20d85e08e634144354472f82220712396c3c908a51c6609d802e86630cc495b46ff865a1b341c046d5865a46cc1cd86cda51a0db228fc39b0a3d1b260db8e988d8b0d4425646bb87924ab235ccfc309891ad608780548d53487493f46a384360e0a348c3251c1e0dbc1b2c365067d1a2e27e84c28d0b04440a6466d85c605e22bac4671cf10e4e1938d35218206d41c943ffa1d613ec1ff908e8a6311bc30243ff82da14dc298841f21bd03a607480ad07fd0d6e1ad87168717156c3bf43798ab613bc3bf43638afa1a421b0c05305c509b60d390a0827f0dbc1c54109843a458201fc37906c609b409f803f064e3f241b7810917d62fd44cc8b070cb618443378bf106c21e4415183ad17c5042630b813f007e09b41b18fc906de15d41938bed160a196c337879117c2042497c82a3075915d630b899686c709b409f822d0cda15d46cb836106c607bc2f5c5eb1cd109b61368379970e185c5c2428f89e6130a136c13f007e15d45a78beb17ea365c5f1828f04da2f6a147c28f06c60de42ac855b215e2f7a2bac13f0c2e19b22afc663098a194a1c5c1451fc109b609f86730f1e1e443b4872304da0d8c1bc86172702222c4438d9717c62f7c2ba906b076215e42af855d07163efa336cbed17d62e144cb8be10ce6086c3c78f950f2119060909359005d018628c806109f213dc12f8259005d15fe0618f88893b198c315868888f715ac06c43ffa1ae145427c8182817f02fc2bf847b090e32920c1c18303c903a686b85150a3613e427b83ff01d201340c1413f827e1a1409f92f8840702b40f281b51abe34d48688259093904fe1018641007e04fc6af8d3521a23f2c12c82e28c831904336868586c22faa336c64125f119ae0a4915e8c83080c01f8835064e052469a90ad24260964333839b088e0f0c000435986b2390231fc389043a452c3af4203807e20d410140e981d20ffa314d0ef232204b2113cf771ffe1a220d0c1a1033a089c0ba46278c563dda312c0ad249517be31a8688840700fc0a482030bde199c70f832524aa145427984f90a364cc41b68601a51a4b822f7c03f0bae05242f7864d0ca213d427c84f7215a492c7ed804b005e096428d93ab0c162b8a2f7c03f1f96175e0a485d685fb05b49704203807e0bf40a482031c3e17ba17ec03f0292080c1d282fd05ea3f5c326865109f213dc9558607215a4dd4017825915c517be8e592ab0a29176e066836c8407082410145d78a2a194490545cda6fa0d0a2e5c1c1230a4d8c86845b7879220da000c0010bb516ce0008d0886a300041a8459f800221b22c2c0010c01160e0008dae8b0300047ee4135800204d22a5c00123dd151e00093888a7f00049a1453d8002494a29dc00126b5138e000936c89af000491a44d580024322264c001226d131600085ee8987000490d44b980024dea258c00119f912be0009268895b000490c44ab80024cd2253c001202d1296000905a8943000487b449f8002477a178c00105e112760008eaa890b00049354483800242ca23fc0011fe9117e000929c888f000495044418002) (ReplayFast.packedGroup 6 0x3f2c28d86490c9a4cc43eb85f50172186c8db8ae081d305141f3820301d10f7641a800f028a0f7460b806111f6017c7e5825f05c50f7641a8145237a3f2c02f83dd00a613e40178577182d1b9e06192ae8d8f267c4d08407132919ae130884122aa0cfc1ef83f107ad146687683d1024614642d745b1878a113a134cb9f04d115de12c853a80d3228c034860f174d0a66130880b21a2048c111c1330a1e0f4426b40699186098403482230c1e2e7473783d10531146632790d28447003c0a282010c2a22ac40983f3278e222c3fd851884032104130887b21a64a641fc83d680d3230c32d800f0cde1e343b8857704022e9c44e8261142244bc03442018cb619bc3c687710f0e1d34451884104c20804869864f0656088a100c123028204cc87682008aef230c0078145218d0cce199829f0a970e14471918488b70f8c1eb43b78fa60be41db42998aee16c2135c84104c24d14869864f04470ca41da85ae84032164241854b173a283c2f49205173106ae056915082e709841f6887a80d348145d2400f80d2003c57f88fd0ce61e44391878f0ed22cb410e8579076218ec59f400f80d20dc432d866f0f221c8c0b9890b11d2003c47a8305238a0e1c1c489011f4622c440490a710720bac0b68d0a801f0dc40348173121623a410082b50f9a196c33787910e461e1438287870eb61c3c0e4866b12020c741c493af22c22084426800f069a0ea47ea826b05260a64085830106161bec37e8d670df21b1c36c86e7123e05540d5822308b63d8a335c7cf0cb619bc3c3874d0cd6249c7d1915f1a6a098412c8123101a24d43ef861d1256247c0dc850108ca1552423c04f0d7d05ce034817304030dc4497936a82e705cc100806911590c268e28aef075107ce4ee8a61140e0c248e841738402196c33787910e461e1c3a6870f00d20dc40b981f304c24e3c8aa8fa30dbe048c1e883c18a1e2d7a0b9c0690402196c43c8173061a185c81d821d190505ce034820102e61e7c1e080ad191a22bc8a8884709d231ea43cca590c2e29821e0c65b146e3114186903b043a30d20b9c83502e61e7a100c06907822a64189837100d228641008bc8878301a432d866f0f0e1d341b8819703e64e3c8aa918d1735065e5e48617177d05ce0a48867242501a60b98069237d05ce1b88197078205ca0cbc06906e219cc3c3874d02e607cc420938f22aa103c09183d107c60f7c26e850f1df22c4c8f98b0882e721f4034c37100d2065c18988a30c1e23ac0b988f680d3183c43c80690fce0dc49b548938b0e467a3f7c8bf21461fba43cc8a3032f01a40cb837107830f043fcc261271e21e48aa47e7842e223a1e0c84104c24e3c1ded1550ff20cfa100c3071d9101a63078069032e196c33787870e1e0dc4486820111ee22e441389028403243432d866f0f221c8c3c3870f04c23e8c36f890282e70c1476440698402065c034860f0fcd01a632d866f0f221c8c3c3870f06e22104130938f22aa4d142078fa3067e1b7c0a383bd07820f7c325807d20ea335c0b989ff00d22d2a100c893032e080445148c98cd2107c83a48a584ba4882100c371040221041309155081e0cfc1de88a48403196c1b881731726098410048c7825a04be097806e9127065c1b881f2900f17cc78041f383e620d41f2840e832f0dc40cb822d0c22224a17ec22d11aa39120cbc98f15c60bf4461865b0cde18443b2860f015a1e3c3b48c3d190a42c410e93a509d245842ac8c73032e2dda17ec37124a20524403936105fa17d466c8dcb02f635fa461c6110c1e2f0245bc61d172122d61f283d691633fdc12190a6912313ac2099246831322449d7417386e248a40b990f525da062484148ad8cb619bc3c88723104e22bc45683890c3623d486d8ada915f24ec5bf8109191922b6542890123ce2dba3acc759029922ae30a861315151f9e41387e70c2a1e8c0848a869153183c5ce48a58c962052451c60f0c2a2a6a450c60f0c262e4223dc56d08f5211e19381970cfe485a217cf690f0e1d343078faf108d0676420819c84030d148aa812307a23e820cec5ad0c9e47d42174173a45205cc97682010339227e56288b916c5227630a8a8e91332b2445c8b6691272184722489183964582447c991043a26d243dcd7309ae16bc32793388a7b210495992a90b620fe429e486190f645cc4848bb2866b1944430415b866a056a3aec5870eb90e4e82a83928407052410147358c8e1cd22eec6690bb9065e4598196801b195c00643b78fa60eda40fc5e922f9201e41a881e8ffb17a44034209906a1ff2068c59301a1025e1048096911b0f046d2420581fe08121f5c02b07d51f4e2c587d2911713dc90a4889814639fa443c3252029220e16e932688231934208453f811e14fa440c1f120ed21fe8ee8c988a8f4c642a344d79082135a05cc65d0171103e207880e90fb3a6c30b860f16691d8e497861110f645cc484876290f7262c46c821d135d21e6028906c8d4302ac028916e88e71a4c23980d521d21a82436c3c310d70144201473f8cc61cfa1fec653078614441fe43a79cd20e9c789473f898a1cfa434c17b1bd1130e81b84fb0985219e328921510c12196277938290c30ca4196935907ad1dee7168d931cd21dec6794377873e0e741bb426984d22e4a42fc453276e1132188c3d1062121768c5865290b7))))) (q (q (q (ReplayFast.packedGroup 6 0xeb204dc65b0cde1e1438287870e1e26ec4d18987063a0e249d78f6510420ba41a68fd502160b7c38d815480c3196c33787910e461e1438287870e1e05141f3803f0356026c44588bb16de018419a831d07124ebc36f83f5069a068c12c814f05c6190204dc65b0cde1e3c3b4821b22c215e42688b7e80af065c034810d01da06ac30a865b0cde1e4439187870db6086c85183b11e360e1c1c788390346074c0ea8123007243441278057061a21e202bc479056a038404d86ad0e061a9c337878f0ed21e3437a830f0af242e40fe805b00ae0a320d5ce851375065e0348196821b01a432d800f021a19bc3c387910e1e1d3439181ab0f3e098436f81d717fa1f5c5aa41d7801e01a4076865b021a19bc3c3874d03561e7c38787910e46098436f82990c322dfc130866f0f0e1d3486881230446075c10d8c348533268c14c8986877f061c0f6c4fb0cca07b20d5c0930f3d04be3388518821b01a45c78619179103b6034865b001e043433787870f221c3c391813d025e02b487781e50426068c13180e9275e18a478d825904be0e1c07681ab075b2dd430b8b7e835743bc11480ad03ca357c0da915f036222443a084b5096e14da076d0ef042602b40f2878f0ed20eb40768263015a433c1df81ab0c2b323430b8c8281db2d940768b6e877f31b40768c4a875b309c61a91d316be06e4616412f801e01a432d866f0f0e1d341d6879f077e3f345fe8261025e1be460543bf8f3e01a4086865b0cde1e1c3c887230e1e1864130883f0dbe2dfa1d6c3ad0f3e0434034800f0cb619bc3c887230f0e1d3438782610532146436f8b64875b003c3cf80930f790436034800f179218645c78617075a2efa076c4e7216101a6086800f00d20efc3c180ed0cb61bf433787910e461e1c38787cd0c2a183c4288a87037e2b723e6d3470c1e1d5c32d866f0f221c8c3c787690f0e1d3430a91bb12da086c3eb92c3075609742ac8387214e2b1c84d410d877e003c0348783268e03b437e851d02ee1d5c30788270392196c33787850e0a1e1c30a810d150d1e0e57180ed8cb61bf433787910e461e1c3a6870f077e01a400780ed268e098c34682610dbe088c3078b608bf3003c1d6c13d04c503b637e83ad0bf20eb41df86fd0f9a0ad432d866f0f221c8c3c787690f0e1b6c23c86110c1e3a2474787ef118a086c961878307560ec40768387071e07f441c86a703463b3c0ea812901351f36034800f26423a1a1d6c3bf00d2196c37e866f0f0e1c3c0078611015a0eb409e81e503464ebc3078b76875b02b409e90551cee0c9c40590d104b2199401784a5226a4b2a0f5ca8115b2358c4ec41bf843606fa086c70f07124ebc8b081eb0e1e196c18e93af075a0d3408684e9200d1d96274885a8dfb228c0078069077e4c8446182630cb619bc3c3874d044622a2131c2610686098c32790028447048c0a0822284c7098442083430a76193c13146f98fbe095409183d121b106ae27481aa885f4a0429b43bf956622847b487910e461e1c3a6870f0cb6003c1df876504c2024c36f860f0c2610bc37c821b03ae048c8688b568df32fe43eb8b50885f25f43eb899a877f22847b487910e461e1c387879f04c21b7c41f86fc86bf2e2412a8b8a825f098409e83430c9e16bc194826b248a21047e68a230aca45ec1df90dd25461cda05cc1450df1024e0a2820080d302e4034800f085e04bc1af87cd0126196c33787870c1e18543f587fb0fe2086c8b08a868fe3185456187f115011fee30a895b12c61fc627383ac8fd729fc4b082031575024e193800f00d202e4217812f06be1f3423c865b0cde1e1c3a6860f0c2a2b043eb8fab03461fac7d783d112da024c8dd47eb8cb619bc3c787690f0e1b6c40e896315863b3c10d92c303aa04a4835903b0af215de25180e1072215da049c65b0cde1e3c3b487870db6086c0ea85790126131c24d47d7a0aa434409181410266143c24190328f9b196c33787910e461e1c3a6870f04c21b7c346860f16c22d9c28cc2610a311a361308841064e202c868813309ae120c1f1802f053e0b34168824d01e64bca1afcae306be17e6308860f1d1e3a241018b76875b196c2fc435f864e196c337878f0ed21e1c3a6879106be1844743860f1d1e3a2462d8783075a3ebc26382c707a2126a1afc65b0cde1e1c3a690d102463a1c87686110c1e316a188c58710a904be0078069017210bc09788270cb619bc3c3870f0c1e18543ab8a870d1a2262097c13d0cb619bc3c787690f0e1d6c3a690ef0c2202b4109916106220d7c130812f24910d7e5ad8b6d06be2d8a188c0ad064e34d441f90cf1cee434c12c8891098e43bc10985791866314463484e706223eba217c00f00d202e43cf8ab30cb619bc3c887230f0e1c3c13086df085e1bf630793be8a3314647d7442f84c2202c8688133085e135a346c4e70bf321342fc9382885f0f4421787bc8173003c0a280b90d1a1be69e3932507e61ffa346c00f00d202e4104814504021a3430a8613155a257c1018a7c8d1b003c05c814520aa1fd49af825d07b915de1c7868c87bb0b8c28a42038436458205cc00f01721e7c57181451116184428d851507ea194427c87f104b200bc046808b0fd64dcc02a40b9801e051432d80690cde1e343b887870e1e20d430883dd11160f9c19a90ad01d2209c9b1889f007e) (q (ReplayFast.packedGroup 6 0x21d62798179065a4312438d1a50bbe4612415c1f50e792026487882b1325177e06982ad11c513360d38c76897f163c3038dd70bbd02fe26680bf02f612fa3c1c939187e31d45bc89bf258a2f0a0a8c151127d1ab63c18af30c2e2b9a01accc31a5a00d465446158d5a185465748058c3e185c56e47198e32202440247af82961eba434d133005d1c6e38d861711e50fe61fc88b490bb185c30f896c90b70f247cf8d1c90b322cc1a8855090ab060c059885181823fc21e7c6490c8e0f3a0fec65103f921167f881832526078a411c8251046326a41fcfc7239901e603c86f6906f16543fdd3690ff5133e61c8c49099e3002411c6170c3a309240cd31705991fa63f48823103110c630584310c0918e6609863888274cbc20980b6804300841a0482b8432085c5dd41cd845a391469f8e13039a223a412c6190c2e306a0a8cb4302a2319a40ec91d0c32187449b4817864e0f5c9b4880287c30f842ba4815805611bc655481382da406c1c0480d88de1a4a0e9c1d3187d202630d861711e62a0c55e8acd15ae1b744b447198e321c6a402c8f712da2a1c5608add0dba2b4a401c64f0ff60f5a3ffcca10c22326a389cc491686272463f871317051fee233860a8fe316543064751882e0f0c3a885e28fdb4ddc7be844c8fd711b42b147e38e6a19023ebc4df105d1f363e6861b0c32185c55747cd8f9a2b943108c188f9b187430f8ab48f431c6c47b47838c36187c64d471b8c36187c49b47198c36187c4de8c8516ee30f436e8c728a6b0f2429a4709901e096412f880c8e0700ac46446fd9a2a19a237dc4f3027609041c7932504cd17ee89381f4825f0c943df8197025d0ce62f984dd0672353c75e8f4b1eb217ec41546f9850a3a8a375cd9310d233ca36fcf7d005641d2071caa104de29a201dccb919b633b46548ccf198a32fc07181cd00750a0e6d9828322cd0a3e0a5828e8d67123c167860322b51ab66ad8d6e8d1745d48fc87ec8ce31bdc82e84348cd3163c320465984ba161c320cfe30d1600ba266c6b30f423612265c58f233d0d8624990df01390ce619c84cb09a228ba19cca55099a28a202fc3fb226223ec0a4805f06c2145212bc6eb04ad05f6686817d1a55094e1298826849b04dc0a3833908460ba406b82af049918e65fa8bd3099e2f92314c8ef0c42244230ac803196d075e47681d713e9184e78993410e290c3e79488c1061e33ca2fcc435007d174e2f883ac8aef3e7488a90be8a6f090c88292d0886b3ca467984351ea9128e064911c83e70f5c0f941f187c2449c19640df9eb6447c6a88ee71eaa3a8c73481f10946020c16c805b01bd146635f809088b73e742e290be8203040438c443185ee0aaa048c6070c1202440fa44078c564b4208cc11922d633141428e7c82333a4408c8e70880301443df43f580a210021e0c8c1007d00c66c98ebf1cd233cc6a88ea31dce08e40e880311cf50eb61a2803e871f013c12086530b02162c1334225910a21c442288170fc6117443b40df81be08921a6c93b0c3623d21a2cf2919e6230421a8d5d1ea90cd6015801b02990c3e21a90611ea90a66091833910b9056694b8dc91dfe34fc7798ef902b23bb2146c2991d5e10c4146430981ae15ba174c3c91f3e108a018c0330062340a160c05100a60d1214ccceb19a217ec67b428d9e8a3cd42fd8eb684b7385c9b0834480ff03ec03f42239ebe3b9c31c8f5483fb193c1e741f3865a0d020ebc1511489075649981511661074e4df8b7916721c4c63a41bf80a640420d5cc8918aa101c5f141a598522d8445e8c2e832f0cfc1a0804f1f21055620e8669102a14d419f834109fe363a097c5d306d501a661080692581043637a870881db288c86f88368003435c6c8932507e64a648b7804b0002096c05780c501ea11dc7db40619316069c5d64057825a01bc175932c803b288c3e18465036e00ba007c01d00ae2bfc0708977001e2cb410d80ed00c202e458b86730f0e1e443a68723021a27c453a410d8446098a076c01d00ae2bfc0708977165a086c58686730f1e1da46b08b3e81c3007402b8b3f01da018402b801d01c217e458640ed8c3629d2070c01d00ae186459f409b8cb204ba034c263108209848aa833f0282116a02bc01d001e015c03091bf0172098c09181330282135c1e886730f0e183c3a6850f1631018600e887c80af00743078613161d007600e806901c2015c32d800f01da026c33787870f221c3c391810d02aa2dbc56d838900c23d920aac65b0cde1e4439181550c36271410d874922c2281a0aaca85037e25aa086c875064e02e432d866f0f221c8c3c3874d0db611e408687d71f56068c0aa861b138a086c0ea82c10761055632d866f0f221c8c3c787690f0e1b6c412896b04363b3c96181d507623c6c2bc81290aed04364d18abf100a28da076c01d1565038600e8069104e196c04d866f0f221c8c0f9830907122a1430d8b7e813700740348a990c362f22030c2bb0751015e571801d80d2196c007810d003a098404982630d1a048c099814109ae0f4402b866f0f0e1e44387874d0e461b7c1e0405781262e6c3388222803b043407682b500d2003c0bb819700ae018404d865b0cde1e4439187850e0a1e1c3a6870f01c230d45b7831d07124ebc7b28821069a0eac7ea81a505be072c37d90ed0039038610d8f1b0712) (ReplayFast.packedGroup 6 0x3a8c745929f050241cc7734969944e186451c4967800e0cf430f932f114e17cc1f4853706260b5448b49658f421ab24b1c5f306260b8477347ad8f5a186c30c8a6b14fa0034545493d947239bc5214917922e277c3108a2e927718bc28c48ad929e299233acb3119161f845b94007800e1ab445687cc800f001c30fc00f1841001e30f8589000e15fe23490210d264f122a8c5f3114d001e461920b0c3e24ec07c8313000e15442bf824f0cea1a764c8861b12b919d6400866f0f1a1bd43c3870f127a24d22bfc8a70a6e0b522a8c9550c362502003c8010c3e482c49d80f9000e15443d4866f0f0e1c3c49e45518cde1e4439185510436244c3a483ab14ee0e2454345518cde1e4439187870e1e24f447a42d5a65e112408c4007900210b498c858902ee19bc3c7876912c615641a1825d04ca1a4c27185b3078a154433a867921ea4b44149911305aa15fc3c089650d3a086c81d8da91cc2393472b81f9000d25965068621139d1a7652a89d913da1a74501496392c6283450d8d251429258e9618a550c3228a249dc5890c3e17cc453869321ae37021c5c57d0715187e49d861f0d5921761838bcc8c3f24ec3d042bb8cde1e1c3c8888f0e1e1c8c15d861f10ba4ebc53b42bb85762cda49dd20b068624ec05c818912bf257c389cc7f0e264754648495f92be258630d8a9c92bf253c30d893794f22bb4544896f126e2b520c4c24f001e20042c4869308b219bc3c3875b0312468c30d8ba717723d8c5d74189900219bc3c887230f1a1bd43c3875b031224d4495895311ea086c7b18749159123d656e88f52389254e5938ad323fa31da495ca4314963d8c52a4189900219bc3c3870f0e9a1d6c30d892b1002254c4899031043624b455d8a6f150206243ef495393b2275c4ea88bd139924ee49d88c2929f186c4f04947861a3b8a49dc00f1002162434984591276247633787870e1e1d6c49e89190c42247456e8a9b043625b249ec61b0c322a2c5358a7d15522a9c4af81891ee924ee2c486930a8e24e483892b3227a35643e549398b524b8a49bc1a70fc124d64bc89c112da47f44aa4933a002323a28cd3630a3124b6536826f159d249e3a689270eb61d3468981a5834a30da495c96712c63d8c4b248c391862adc30c8af2924f31346178d0713552486310861b1241249656986191555247e0fa87c6923b24643108ac915a60e0c56e4919982230347b18c06922f186c30c89d0922b4a643a34913861a40ea371c6e314710f1e315853086bb163c315835d21ce0f1c282491189ea435c3ec9043065918fe5c0893d179631945a0863f191d22a644f8a24900b2014454490f8fce1492486c21b1311228e4518b6c92174154868935d026e054c12982a90cfa0242484ce830c223c223cbc90306851a6e18e87968c8b1a6c32249038ca2192c327832b102e02dc0548469030505863338160920344cc24c41d398ea31740e9855b190d23f604c85ae91e3270c6308c79117a322a0e9cbc311e2074a434ce79257a21a21fbc64f07ae0fdc2d7487b90f62a7247dcbcb138e2e0463e8c47258a24f247bcd5f0aca07da47acb7117720e2459748f3968e2db410d898291e32de41c48b388d27182c302862f222511ce23991330d2523be4b9838912f91f1e04887c70c1523b68bd881a884b00fc21288c091d700fc26e842500ed23364668bcc8c1b0df4341860c90f729e443d8ade91d3420426b48d39082120a43cc8791785191e32386750c090f961f28fac8dd33a84374868891a32e0c49f8bcd1686319c31f8c90919f0aac7dd80d301ae18bc35548cd8c2e2f0a464c2ab1f7637f406980d70d55231633d860690f321e46434713823a1c4a461c6210c36309223ac56924d911ae235862d0c0910e621c804908e912d625a84de917f2064305860700361f1a0bdcc091aca32ec0bd8da08137245c04d8918917723dc30788f48633138418c43e587ca0cb245cc3f923b5000e7308e571c6e39040018cbe81330f0c04c46818d024b7c30248b580920532336c14b0cda0cb2459c45307811fee0fa87fb005d14c6048808f03ea14c401747af8276052c01783c30f5d20363ec90d7101a0cb21eacc1d18be0f5462048af83ea10c4329802d1f3110c60fa802f226610c210bc21d042d20ae3ec882a91573b0c8c18a22803b40dc00e4887a12246cc0de888690bb217430b861f034e2b4a15dc84d07124ebc1d482bb1f8a2b3244fcdd72615223e45586170c3e2a1a3d0c8b3111e19bc3c3879110fa1c3c3d08723115222bc44f48b390fa1e8445548ad900219bc3c387910e1e1d6c39188ad10fa1e8445488ab115e25d459288bd163922be1c48f6522c20ea410d82bb12d122b6387800f10fa1e84455889f10ef4ebc43b8f6491572a0c30d8b769153321430d8ad691470e2459548a196da260c9618b46913f29c430d8b36913b200430b8b01175e2f145d38363863a13bc1b141098e3621f444e861b16ee32140848b36913b2a0c56b810914e1226630e8b568f43185c30f87a1150e458453b488f8cae196c59986570cb6185c59d488b9782221630c8b8c836322240d843e1a0aa052c1f0832c8f43217410d8804842f085c4b3471b8e361e8243ec87d0c36187c5e0487d9536185c54a42118cfe084243dca8911f218fc565487992722ce45bc863f18b921de14981a325d5))) (q (q (ReplayFast.packedGroup 6 0x54658a86171631018e04d831d1002001c033814f00ba19bc3c3870f02a2018c9cc8293034a068c1bd41a588d24bc42a9864d0cf61daa031c66f0f0e1d340d281d50c3a0f54603857d00c5075633787850e0a0de46498d631781069633787850e0a185c1bc8619182a358c5c641518cde1e1c387815110ee2e5c0c0c617173905460a88c3d0c3a2ffa0a8c6170c322fea04dc801000e019c0a7805d0136054457b409b80ce001c0a7880100ba19bc3c3878d0f1e1d343b88769013606045048b7116ce2dec5bb826f1f5e15f444c85b907a211a43118f230c9a18120c0c00700ce053c02e880102a3185c10a409b900219bc3c687710bda2d6c4fe8b5d04de15f42dc86230b2e09f4751405d908209842c4805d08124cbc45383d10be60fc433583df088a112440c853b07ae0a74150812325de0ed42d981330caa026c0d282210a1e1d2c3a987050da205444ab89b7138625ec4e48fd1133905460a88b430c322c420a8c31d03aa094430c893f02a208640c042519462307c491826f131a36d20eaca571916315c0ea900a8443310c58d84cf1f9e28ea0d2cb7d14162be45b98b831fa22d6204dc66f0f0e1d34287878d0dea09844b481191f06026c58486191631026e13081190602026c30c8c4112520a0c110409b81362fdc36186ce829f019c00384e7029e074c0d481a5189e094430b89c884a30944383876f043e1974136834f0716185c633438b8cba09b40d3855b0efe16743a7434f863a295c6458c5704de15f42dd834f0a421dfa136c61718fd094632e875b11e215f49c18b23165222f459841a58cba313c6218c39134e2c6c615838b1861053e003806709ce094413688010cde1e1c3ad874d1002069430b922b0a1216749c18b2f164e053c4bc41a58c2e06944d244e788120e0a205cb5b16da2da45b1898309ce20c485c8fef03964282128c00704a21024136861716d62dc44c488171691102613093c5265d09460038251070721041308589265e229c45f85f305420ed41f8866b07be0dc4099853a86f3296c30c8a2a86c7187430b8b0e86972cdc18fc61916150a2630e861701762e440068c1c84a309445a9861916ed094630b889881f30ed42f9406781f20ca44068066835306a45bc40f9800e019c27a87d9102a094407c837084a34ce419f825903e508565bb8b47140a23cc4894067800e15fc03381430352085410fc6171685085610a865d063a087c1448251132626a44e184ef0c8a358a128c65d042a087c0d382dd178e09445d442dd84361c32144ca5f148a255c128c57d06f1087e18e8c79135a2ec4526826f0712086c9c34215977631bc52b89b7034e19d20d4c6171705050e63a8a5d16f226fc64a8b39034e042e3f08bc280cf001c033834a817718745db4067856a019c05d88010cde1e1c3ad810b0c2e25e40a18afb117a2bd20a1c143029f22f45904143902e25c2085c617164d02ee30b8b2e80cf20042fb83630d46019c44e9161001a185c10d89c080cf2004351870100ce185c5a44067900219bc3c287550f1a1dc437a8787102e1f743ed897f130a13bc2ad83832142050c7de857d04de1df42938213043e085408581a90816102446b9203063e053c36b86d9028a066434780bb00ce094416e8288902f086c30b838316cd1c065a289810436244c5b546a3900219bc3c387850e1e1c143518701102e2ed45d0857d10c9205e9d78d63034e26c2380cbab1ac631aa351c61716e10d8e1b18239847228044fb89ff0d46251211cc8170cde1e143c887050e4622bc1c4884d22c220841d486170472087c38048af8f4e428450848179426080c4a64363948e280c51f836314a10d2e003857f04db2004136881711420d2c18e8b4711e63c6a450cafd115e2caa1a5c8a10cde1e14382834b04de2ef478e89b891432ecc640800d16d9205e400881711422bf4457c975164a1a8c58e48a18cde1e1438288af11422e8c1c48b6291431e3c3b487870eb6156c81a88a107120182457cc7116d2358c5d6481791462eca330c3711e0109b65248951140a29041368a4e8aff024c13083710afe0cfa32ec6611646197459e46618cbe1984630464b801e2bc2003c965000e192c3ab82650c3e4c6440b47578c9e16b62d68651a78616ba325c61f0c96001c195864f26321a4c17c845908de19444af880112391946003864b00430cec19b80208c97001c4b6841386560ca4327864b0ca2229c997841307e217ca2bfd31907f24cba0ebc66f0f0e1d3456887df0ead001e4b2800703ae22bc61085890afd22be0eb88c280bb09f429b805c83af003c2c4857f1002245c3d680690f5107363108b9080d31eb433787850f221c14391896f0e92471447a862100d1062611688d503ae368a034c21b11dd001e4b281cd12ce001c0c4814102662484457800f00d122be98c8837115e0be493049219186001c0c48133028207344b3800f1002162498c88af24c21a4c22c891c8313062443dc87b0c3623420c4c00712ce073419a8f99001e1624329818924c1201e23890be839b259c0e6866d8bda3c020e6c007039a4f1c992825d0cd907360038967100e0fb40a2813b0e5e1f144b6858926324cbc34982f92266195446182fd12e624843d681cc926f24dc54e49738cde1e1438287ad12df2a6c5438aeb1ac629da4b6c00f2381259e4b3896492d7) (ReplayFast.packedGroup 6 0x6603d80190022042484b81ac84db161c8618cb50676467a084c07b25820066008858700f6001c332862b0286207c96890bf0bce01a411c82f5074a030418b825b0032253a03dc011000e1994007858f0c56050c2f392330ffa4b4485f8069021208e417a83a501820c5c12d80198556444c00c807b0231096e13085af091e492211cc41f0c56450c2c78665093a14a48ba84af04ca0fda084c00f0c564b44332858f0286179c85f806927020a4c08489e513ee196c18e87a70e21050e3158243261d04263158665103e4b4485f8293234e01a49c0810913da27ac4f1894313ce069c2688ea70246186c13189ca8213196c33787870f1e1c3c3b48f65140625144fc821b22c501a6210858f199a3df48ba85650656127488b87c280230044084801100d208e40a781431211053e0928151029d050e0038069047200449c084090c2e050a11cc011104a08e4960412584c205cc2f9853c802301a4003800f0022049413684792702102412d8283178a2c045a48bc1175e2e7432b8fe90afa1d92141c28316762bdc41d8979107a2cbc59b8b271632195c7f4821b09d21a6481d906b0f1e42e41858303071a1da42ae87430af10a0e32d866f0f0e1e14387870505060a246b193af099a2702144c65b0cde1e1c36d87ef0f221c8c3c787690f1a1dc43a68b7116f626244278b6116d6086c9cf84e907a63c6c1d885790722220a141cc93001a2dda136c1250022003c11c81d3042b2c045a482891781074e0e9865b0cde44ac9dd8d630512324a0e9c363166d0496008800f000e286c50489f312aa04949c08a552606292a092c011001e08e405d8a5a8023003c03480070a3a074c10a826d2702102412d8617273620cc5a38bad15fa218c5de8b971f720c74337826f09d23fbc3c387850efa04a409287050021096e20485ed0cca4c84279906906e24b5c12d9127249a239c12f8259058607cc401829684db08540078239013508560e9800f00d20854204830d0c2e20cc33787910e460ea41d888a311e6086c1c48974847301a400392f7070508560e9800f00d2001c97b83830407186430b93b9182a003458541d3801e01a40e98619141a102430b8a1683a7003c034800703a64e042048617140a27bc5248a4f260625420e9c61913f628a44a4820313d1026e30c8617171901a630f80690136042608e8c9f16862e0c5328bcd09124a1a04dc069000e253c461861b270224da034c00700d24e0404d810903a608545e2887d173a2c045d7899116923fa40d3831d0f0e1c3c3ad837b213a0a4c22c9062842b085459d8a7712f22cbc32b83052301085632d866f0f0a1e44382872312de23d48e28749071224320e9c00700421e82034c09b0212073403487a8839b29dc3108b0e80d3196c03441099436282452a89f30406255204dc00725ee026c003851d0c36185c08481cd14de29cc53389590436195c48941cd8cb63da43c387850f221d343ad87050e46073453d8a9115262a3454b881112ba0c740d386dd09d21f7c137909d0efa04a409283bb2625073618683b107520e24540821b12b5042699080210211026e30d809a804313cc2c49319117245d4010932e8137273c4a089cb139a080c4ec40618cde1e143c887050e4625bc8e281cc800f01840e98007013624242c7862b0ed6208a04dc06101360854003890704c20a5497282bb07a206b46338c49179a047424487931f5d06b611c860f16822f2c6478bf312660e2426881ac84732e0c3078b8083a7001c10a806101361c4c11c861703a508e633189071082161c1308295029e4b9415d92c104c60f8c09983f711f9026e0308007042a09b404d4061801e001c10a80610c56163c303831b0ed60a4c11c8283116e2264426836285072f045bb884d166d08e630b831f277221344424061801e001c33182150b1e18ac303831b0486289474e835b0bce10ec9ca8f7d0696110c14985f705060ad41a780611086296c52a823913e50d3e12181191fb6126a030c61700c10d2e162849a80c32284339865b0f0e102c387884d063a01841bd431b920e0a5400782bb8c56087c29b90fe852b17a44834283842a001c007826d8cc6163c68a862b272a181c2cb8243144a0d6c2f3843b082e438c19683e71ef9094696890bf0bd2090c9954215842a187a110c2951d51085600382150cc6163c315889f1152179c10f85e90d5908662c786632612233c15293010052141210ac663001e163c315889f115208543b58218843f116c2fa42198b1e1f342f4835a842b198c007862b113e22a410a83130c56198c2c785e70c0e0d6c467823d0886046210ac00f0b1e08543b58916842b003c2c7891706b6425c100887d10860aea100c61b0c2e276a0eac7d90b0e0fe439e406794ba1844531405d89d228f2003c05d001e019c0038909001e053c0a892c08353003c96041519082098c0a0813309ae4f0c1db414f86e21fe2033c05d00ce001c04dc0631211024e13e8cc91235019e02e800e80c72104100809304c20dc41de405d8136018c003814f00ce01740a8821f1671054641181a50346042c30b8a65193e1f845e6410b94ba042c64a409b800e053c033806300ba06a2031c00700ce053c02e809b00c6200433787870e9a1c3c0a881d52732069414981a306f6190c18d85090a160f440918dd31fb60d0a0eac3630695)) (q (ReplayFast.packedGroup 6 0x288c27d8665027a357c92787eb08de029c2f6804d048223dc3dd8229087a02dc34482f50c0e193c812818b03d90136006800700be159491b8081144613ec332813d1abe488492283d701da14cc039874103ce01342598456814f162417c841322e9017e0ce8283000e003404080e903c204f46af81d300be48849ca862b065211b49878531053a029c3db41e1827a357c015832b036e1c24900813080bf001c04080e9033a00342f6805f027a357c927817503a6473c91080b70c9e0ca430386050a620a741e284a722f1074e12c825f01c1017e0ce80070bda017c26e803f00ee10a421393a708d50676003808101d204f4130826b035a067415d81a881d303a44b64109861a04220a1c31314c6278450582e1044103a607487cc82174dd487c40e981d2001c00681510216026c0a14151836e4cfa0a1c589000e0034040813d1abe493c0ba91cf016e49bc85f853105f208cc1f8932e816f18bc31680d881370ca44524081801a001c040801b016e026a08ec25904be0cdc2d9409b8102006c04d800f043d006e003800d239a0dc4384802d0056006c070c1f70cf614c204dc007001a02049a28261244249541b88329028e01a433583c709ba003c46886391df1020600680070102026c2b28567016e1274878930a81371f3404d808102160384003410b8cc618ac9ca82511f3a0bea074c00725ba003205bc6651446159447640818102208c04dc00706e2003441f840f10f619942b2881b082a0ffa040c00706e2003441f800f010201ee2c4840f08de140432380b680c31a2c1a1402980522ffc3108ac08053186c30c8aa6801b001c03d813d001a01843318029013603a4056862503ca0cac08f86530b1e2422074c029001a1ab204dc029001a208a014c00d000e01ec09e809b04c63084003807b027a026c6af826300c2425c2c382010f2e050c0148a248137003403085872582198c04d4061801a001c03d81d300c22334074810b17062d0c5328c7f193e312464d8d630cbe13a42be869a821704f435680ad03ca068c30b8b7902162ce2074c5ed01d207845784061800e01ec0e9800d02a20184086c961179901860a8813d00c2253c08e830d1abe308430d8797151229e41278d63021a3d820e9c00d10460034003807b027a230c0d6d0d304c209ac3278234823b186c576406197062d0c532811d193e2bcc8e28fd30d810036003807b027a003c0308d5f04020d0c00686630b1e18ac0a18a250bce181c11e81d3035a17d474e88cf087613aa0e9c58f212e00a634582ba801b001c03d800f00c2074c00685ed03c200a2100c13d1abe0cac3128902805321f405680290c2e2e745d78215177100a65cb8bb3042a2eb2006c00700f6003c03081d30bda078409e8d5f02ee07241008203056a02b4877862503ca084c014801700560cac0e3811f04fa117c7c9800d0472096c8ba93b5085a1de212dc80119e61be481d42399472292c10ac4e922a1003652a8c89165e00345b84203800e01ec007806103a617b409e8d5f0f2e20149b1818301523f6c49d81f50a32182c462862d091a10f488f42018c2e20cc33787850f1e1e4438287690e460804877821307620eac31d85791145080630d8617111e08045388d6315c1078609e8d5f23fe219c074803f06864d8c18a81830d6e02a47ed81f50c161234247836083a7001c03d813d00c2357c00781c902a2162405c87971206093c349868b08b2200433787870eb6074c8d1861b02572e745dc8ba700b204aa0e9c8010cde1e4439187850e0a1e3437a87870eb6074c0f0892b12de254c1828f630516317c1378b2083c3200430d81eb2062244c4968213157246d40f041eb93aa3d8c4eb41d383a6186c47a892a83a707ac5374061801e0184331858f013718ac0a182bd0bcd018603081d30176026c10a41d38176026c0e94061800e01ec09e800f0406018448b87ad0f510186003807b027a003c10189170f5a073432d806107122d5c3108a8684070984135855082e3461c611407b80f6001c07081710406069c484421f8c7e184443c41a7800e0dc484b9127081e0f8c0d3915510f5080e003807b01c24b020d3c2e70e0505c6040800700f603841b88069184101ee03d866506e2001c0b8858f0c56050c0d685e72286107c207417186e205c4336409b8406026a05dc0bb06f105c6003807b0cca0dc42c4931905ce01a420781710dbe02da03dc0070bae0dc403d86630b1e18ac0a18a252286179c10f84170e1208620acc069010101ee003837102b201ec41f808102e3102441b840e82b3020400383710126162498c8069081e0c4c016802b003611ac93d8171200a01f48048f0107be030c06080fb08860aac2b7815880f701ec040c5ed0cc101ee1b8891700d319ac2f98080803301d4227401190d61d141a14007800e00441448019000e01a45a18b83139201ec5e64069800e0044034826d0b0e0064332800f0c56050c9ca92d1144a179c11c867305ea0e943c380c10e9a0c5c12d911326024cbc27283d11f0a142408c8a3880d300640088007034e2f3400780690359069e0088007034e0a260d68283801e24220d3c0190022001c034800f16862e0c4e4807b99220b740d181a70f8631fa034c5870cca18ac0a192d1217e01a42f340198022001c03d8019121206b62c7862b028648ca084c3071539) (ReplayFast.packedGroup 6 0x1afc09a9358801b001c006806d03de06a2049c32720aa4ce409d873e80c709842c38063022623f2036c00d000e0c9c036854b010a00b64238007064e152c121866320aa3e8c3fa83710266050426286531f3200b41e48d8b10e102163318007064e161c00e86530fea2234437932f10e101b6006800721a2001c4588327003a4d8c3a3804d047a1afc02f8a2500da17d202fc32700be4692036c6630b1e194c1f78504803b001c4588663064e161c12e8653003a18ac5128251057500768d285df1ed50036006806d003a001c193854b0546003c199880b20aa04cc01781710107098426b88d307be08d203dc42b0c1101b6003801d001a06a4868880b064e434c15190c102ae422c1ce806d0eea1c840cc406d859e1b2c138819880bf177c2e5405b95da09bc53c401d800e003400e88c3064e152c12187c5028204cc0a281230626415400782a9005e0ecc48b807b067a1afc780859b049e0c4c0bb85f30b5210b402d805f0f51016e400866f0f0e1e343a686f500da00a40e690ed00b62b22036c30d1d8a34dc14880dd0c3201b203dd055026605040fa8fa30326331c2f685f307be16ba02ec9d521da274a00ec7cd003a2aca026c327070a238c2e5403d813a114401f401d800e017402688c30b1216ac1e890d1231e33241278327100200f41c3839f0cf219f432990bf09ca3dac22c9283045e007202ec04d0b1216ac1e88007001a0c9c2a383ed2566194c2bb86810caa43448c78cc9049e457c4618313122e017426e817701be3a8c7738195050a33ca02ec66f0f1a1cec37a84dd062601640e6805b15ba2ad45648aeb086e2a9202dc62123fa307202cc30d2062186c4a38edd052210cc071403da1a2463c12783731072068c845803d00be2e444c88a9b012a354201ec059062600f40148e6f180e1884564403d8cde1e3437a87870eb60c34818803d0c3637146bc8d3b1da60a4449680891572041c172834901ba15842a040598cde24f43c3874d0c3627547d789d2809b001c86883270bda169412e805b0ca601342ef8f6b1f5501360039055064e17b49af90d104ba169402d865305c613948c78cc9049e01641c3839f0cfa3dac85f8459250608bc461801d900219bc0268787003a1d6c02e91a30d3a186c4148b0104de2f1202ec8010cde1e44391878d0dea1e1c3a691c507520eac983830d0a16072c49a4059800e4154193800d0bda17cc868935f04ba169402d86530bee0b8c272842d0b36463c12781771072068c7b5811f1bfe030406a82f90d12137c89983b30c46230c400866f0f0e1d6c02e805f175e01642a0405f8c361864545405d900219bc3c3878d122e1bd43ad874d009a017449a89530a8212a4014850b04aa04a4240872a80bb2004337878d0d2e1bd43c3874d0c360c3431e82910052249430c891301d601b412a405b8bda001c868824f001a192449c867910722acc0d186550c8e1164461804d8cde1e1c3c6875b0dea0074026891900b62ebc02c854280b7254c2a286211571013601e861b234500f6818861b125a2ae42a2401d8f0e1d6c495861b03d62762006c00706e2457c193854b1f46003413082a30f3d003600383711f460c9c8af854b047a013c35f88710b1200343df85470ca5003600383711f46457c193854b009e1afc11e8871001a007429f81110079007600383711f460c9c8af804f003a1a1401ec67907010076003832706e2457c2a58fa3009e1afc2d4823d10e2003421685890b3602d404990550a0e0cb41d9846b045a0c4c17e927b1c8a3bb474b8d3f1d92225c80c803d07b2016c04182d91df215bc39388811dfd006e00d805d1fdd006e4a588e526aa283a006c23d009e41542f983e50109001e003805f027a003400d8565246e0134511846508c240dc27d866500f603a4120801d093e481c054822909363ec427040e9827a488492283d7240e062c9e6407b801a013400d9381001e001c2b292371446119481b84fb0cca4b5c03d824124ca0be4040801d0bda0cdc12f8313249a22b203dc00700be04f4026800d0036288c23290370aca13ec3329221248a0f5c98a920680bf013400680070036288c2329381206e0dc4384861e8037001c026800d01d2198c00d813d249e357c02f81e121de05d4463825904be1314017811d0b2203da02fc05f0c3d006e0748007009a003403d801b239a0dc40078709034e16442fa866081d3001c026800d01d202b4948883f01da04f47f290ef118e096412f889106a200bc23292cb0a9e0f6c7c640ed81d20dc40ac40e980f6017c074864b000e003409e8d5f009a026c07683b70fa60cac0db86c92402103a076c265000e013400685f30b521694098902501da43d49004131827a357c195833707ae0684232844303f903b6132813d1abe138c09885b305f219dc232854e81d3017c0078007009a48843ab86ac81030904842407b80be003c43d405f809a001c0068469106e4e640d28647107e06dc02f8371027a1e5c481823d05f23f6c039c4a51ba5017e41f9399106e01ec40786bf1fb60b046e9404d801a017c51185650f860134191930b21e61272026c05f001a288c191805f001a001c0408073027a06b42f68565246e288c6af846f03a60132039c00d00be159451184fb0cca01cc191930b25fa1272039c05f001a288c191800d000e017c2b292370102)))) (q (q (q (ReplayFast.packedGroup 6 0x4344029804b1ba501b601687cc80b3001c1939055261a07d41bf860b01221a0c8ca402d801a001c1939055005a098413280591f5606f417c806d08ca0f8c73c406d805a098402c896c80c716d446d4059800e00b4006832720aa138c2c4865304ca0974070867722fd00b6003800d064e41547d190d106e204cc0a0802d0d1a206414f8311010600ba016c00720aa43447d18371028204cc2418327005a187a020c6a502122f32016c8a7265e14dc9c5804101f100360068007064e48840168059050609640038d35064e4154860839302ae06d4341802f03ea44cc99e4059805a001c193800d244201640a3806c80b3001c8af8371001a209c0168327244222c482a831300c6016403692070152014c96d843c80db209c13385190cfa094a02cc007064e0034016922126c6209c3a388b100b21414008806b0bda02d403d806d000e0c9c1bf83850e8e4d8c82a826703ea09043f6860c80f71d1c35f806d808a0172035c58f0c5628942e490e680bb17b474680b480b31d1c9b1905500b21afc48f405980a64782016c007064e00349108261013622c490f9055062600b441385890082018c02c85f30f660172031c39d054e1b8202ec589064e47d482a85f3076e1f4c2d58e77088e437433e90be80b30fa41dc84931fd6118c06c402d800e0c9c006922104c222c40168041104d00b60039055064e00348fa802d026e120c04d815324420cf40a4813d04c222c490f882708d615bc83288c302460c4c400805d24f63c04802818f00fa112c22484431dda39146e48d3f1dfe3be47798521090e15c4602402d800e0c9c006922104c222c44138041005a0dfc96887cb20c61a0c89940418b12198c315825106b500b6003800d064e488413088c3001a001c193922104c2457c1b8809b122e0c4c02c800722be200433787870e9a00340e48327244209841b89055013647d401688270b12245c134812b00c601042d583d10c320d7a031c3130be616ac77383d1060e14245464059800e200433787910e461e3437a87870eb609844138589064e47d4127905500b201042d583df088e0e1c031404185360984413858922be0c9c8fa921f20aa16a4035837d00da01040ca81de80db01b40cc81df1aae0834059902300560314403406d8b1208a421e80b708d64de485f406b864e487c82a8839088e43d4235843d0f6a0362031d1c5124a0ea41868ac915ba2ad495a847d1ec5016640084dd0aee17cc02c8ee71e823d540d5830523862ad2016c9150271006e0998141005d00660368808801b006c003800d003207bc1414019801a006c0038327003200b42a5400d8036001c00c800d064e152c02fc2a30505003600d8007064e00642a5800d15c6007618985ed0486001c82a82a921320dc419e81870322064c0bb8133028236dc01784ed08ce3a2c7348ee719e6184c7518f4f01ca01ac34382d90d3e44647ad401b8032001c193801b0cc6018c042401b801a053c00d810d001a053c00d8007064e00642a5801d047a21c419e804f20aa017c18992ed03121a94764401b801a001c0a78019064e152c00e823d10e20f840918801003609a433787870e9a142c546861b1739006e0038019001a053c193854b003a08f4438880107c20cf4027812320aa006c02fc45f07c615d202ec66f0f0e1d3402e861b14721f7c525401b862608b49208ec91c8a006c186890e803b41547d18371026605041db84830ca1006600c800722be0dc4006801d03de1a34141405b8c621cca00ec663000e43444588327003a01349b18747047a017c2c7862b0ca60d6c1f385048033003400c814f00b60a0a036c30d0ffd016e003800d0032053c2f690d104be0c9c82a82a32182055c471805b03460e1c1ce8f6b0af6165403d809501be01b405c824f07a20374379871d01d20b3c0718301178e3d8458140e9814a123c05b860881c70b3c18083a880db01b450e40df800e0064151832711c643047b5851481bb1db43ad85a1190e317481a8c74812b01ec1c385ed049e145404a83d1017302d41dc844c80f70f1403d40b5807e109c1d6807701f61ada04ac8010cde1e1c3a6876d0b42025404e80b504d214245cb40b5861a1a5204ecc5b1f5e30f204aca3504aa292200cc00721a2006402685ed0e8e1afc02980451d1a0eb200cc0190c3d01b651d8957149a29141908a5680b7238c0368d98803300342c4805b0b5617cc003915f06e216249af90d1064e025432980191ed637fc1cf88e30d12339473c4019a0aa0c9c1c28381054e0e7c1dc809d005602e485f8463078a00641bb409d84ba216c17c80b509d902562c490d1064e4154324806d054e025404e802b02b60ee405c90bf08c60f1400c80d8817310ac05ac019016d027684585890b560be40e0846703fe0f3c2218198812b0c9c2c4806d054e457c82a8381012a0e7c341818d077216c485f40958c92434419390550702048434184ed05f101b61bf86830c0d016e006800700da0c4c86888b122be0dc41f485a9012a258c7518ee700b61a9442e4095a1a241541f182f9020a0fa491685a907a2162412e935f02ee22c419388010cde3a8c6c98f411dce1e1c16c874d012a19e41cf86531ed6139471685090d8e073c0e58d51233239a204ac37310fe3c4c6f4834903f20e5c844406d800e43448af8371001a415405c804d047a) (ReplayFast.packedGroup 6 0x12942e385d9116500661cd83250cce0db437f86530abe46848d485c1037606f4883856f1f4e12dc91885e080070034003832506860b0c12f823d049e434c7ed808f0cce006494282b31d3e35b434480c301a6035c8c9836d0ab240242b7908d019a05bc1a8857b1f821ad4001809b0981000e00383250bea172448486730f0e1e3c3b687690006113c263801d803a1844742401d8ae626ba001c3d1088a168443080031cd500660068007064a0d0c12f823d21a63f6c04780190c9a00743159395045a1744017811f023601540188cad001201f4512844321cd00c646c861711bd00b68738e9d1efa06fc24d401d800e0c940068343047a0a7413d825f0032193416190d31fb60ad433383470bda08b47348ea31b26354477388d521260a146f48cf3019a03048044019801a0a74003832506860b0c12f823d21a63f6c7f082b5011e199c32993910bfe180c2ca81f504f600649cb822d1efe17b483c8e691d46364c6a88f5f1e82074403140198cce00641aa91e502ce17b4344856f1b26354429680c5096e3d3c35a803920121bdc11186af1ea900661b68097024100360038667064a003437f839b23664a341b685e5001f163c424849c801b00349459254801b375c0038667064a00343269255047a444c7dd80d30bb500366eb866725fa194c124836d1192180c8468554800f001c82a8327001a19940078019027a4094910801d070a0dfc0da839d006234d412c844109fa0f2429a802d0e82028423d4031800e0c9c00e837f001e209c018864d0cfa181a018c00720aa0c9c006800f003204f48128827016a0a5c00e837f073a0e140da92210cca194c120926503ea1294018804b00990076006800f0032001c1939025244204f43329055047a007469a82c7088200ac27e804d0a6900760078007001a006419390250536488411e813d0cca415400e88270c9a13f427f80b508fe12947ed8045006201363a081e680630664114843d08f647b49888094803b0c9c812813d0cca4154329829b104e16247ed81e7045211ec98a4019801a001c0078665064e41540268147102648841b8801904b21c2426485348033001c0078327003248840268371026e00343329055071e19341738827261219b200cc085001e001c82a800d0cca01340a3829f09920c9c0a983c9026e41d2007c00d0cca001c19390550062003c27d856500320e140de8059003a0efc29783c906c9007640590d104b2007202cc32720aa0dc40b68fa322be14e41e485808033001c0068665001e159427d8031064e415414f80191016007429783c900350076332832720aa08dc2db802e80330c9c329837122be204c7cb400f800e0c9c018800f0a96434c1418007001e0c9c2a5915f06e20e1401888e3001a19947b5865306fe0e74845905503de0074299819908f61dd407891e8801f00c40068665000e0c9c82a829f00b2003c405801b09920f24297820b230a19fc1c0400f800e0164193881300620a7c151800d06e2003c7d18261058600640498155245d006611685ed1d96019c00c8e4680b3001c193803121a6017a026c00706e2457a018c00d0cca001c1939055012201641c2804d09f606f401883bf071e3e8a018c007064e0034332804d09f6194c02c8385037a00c40078af120aa4d7c241404d800e0244193805906fe0e744718385001a199482a854b009a422c7b590d126be018432c85a50b4e01ec00ec1c10056422c332801d276a01d423d407b8eba1d842994031800e0c9c02c837f073a0e14048800d0cca41541b9829700f613ec0de93812272194c03581f50b1205048af90d124ca463c2b284fb0cca0c4c2f685330e8200c203dc32720aa152c05a804c80e314a48734059801a1994003832700b20df403884fb0aca155c3298603224101c630f805900f61a1c1218091001a001c193905505520a5c00d80b500e2163c9194071800e0c9c00682970552415402c839d00f611ec048866521a202d49b18267094a01c404a85ed08ae114c71a852d033102562f98094816b1624030407b8c3e090c048800d000e0c9c82a82a900f6163c3158669246605049af407b800e0c9c006829705520164048866520aa01ec32684ff08fe05049af90d10bda1294022809508ae114c20c852b06ee03fc0cc4095807e0254460407b800e4154193800d0122199403d8059052e0df432985330a5e16240af81870e8206342f681f521a2014c04a809b885a1dea04ad07f0bf101660068665000e0c9c02c84fb0aca47243444059800e20e40068665064e0164105856b1bfe46140e085cb0ca6434400b85890b4e44a40078e79118501660038839211602440068665064e1a2417b8dfd23923dac06080d503fe016400791e30c6a058c18c88c280b30034003832723f2199482a82a908fe050402c90d0812300343328007064e4154042838506e23e8c8af804f0a96044434284f5071d02160068665000e0dc403dc32720aa3e8c8af804f047a132435f8653071e16243ce402d885e14ba00ecf6b211614ca006c007064e003400e9221242e06e411f93750cfe216200ec02d003a0a0a036c2cd05a2029418b40658626019202cc04503310076016800d000e0c9c00e82a321820dfc0de821100da097c02c406d8872434200ec02d001a001c82a806d042211a40d290a7272a06f4154801d01c2)) (q (ReplayFast.packedGroup 6 0x144c385817903e217ec040824b01d3199c192907d059a0b4413f80f3062e034c1d09052813b000402380550276001c333832500f2027400383250cce0004023805500f2037e0a58819015f023c12487ae813b0cf49c98245223a01fe06980ce80f7401483982ca80ab052c09d80070cce0c9409288d304c205cc26b93a107f9011e000814b000e199c1928055008e01ec03f864d013a0cf4398409d800e199c1928001008e0ebc03d8911015e027403f85110c9a052c09d93a310d102be003800100aa011c03d807f0c9a4c246eb83250cce04ec28883af0c5612fc17d843f09363fe40b7836d070e17d4221814b0a322444397822d0626046446a86ad1bee41ac3d3407f800e0c9428990430e1607c203dc007008e0154333807b09ea01fc571409d855e089c069830880ff1934315930b1bae233c87382a51efa425203dc04700aa03a2023c055000e08b418980010296199c2f6807920b21f34289870b008e17ac7738cf31b0e235203cc5ed0296001c333832509ee14440068e17012900360068e8c80ab001c11680010276199c192807900aa0ebc607858709ea144400e807b067a0be435480c7001205bc66987b90f561f3c3d287c108ba1ec203dc0010276001c192807900aa303c28884d280f33a4c9e3932510a50156000814b0276001c333832500aa20ac2394055800204ec0038667064a015432984f700f20cf417c84a30d5101e60008007064a199c02a8653111a16ba02ac5891565007698c82f9265d000e15f8cc70fed000600380032362001c000822d064a0d0c12c825f000601ec7f090d3003a193433380df2612015403c8cad131d01e632680cd02360d5c06385e3079200ba02ac003003a193400383250002434c1a1807b01be4c244c78007064a000486985f500060074326807f1fc20d0c03d825f04b2015406f9309045a199c65680cd0236083c1aa80c70d12047425085c5089e131c04e867300f21e3c3b480f10c2224bc2bc89b2813b1e0c30888fa80f319cc3c3878f124e1da43b1860f0c2e15e4641405587ce449c17140018006007403c864d26122b8c00e807f24aa027403c8003003a193403f9309000e4954132909726c208b433383250002047c08d8cad0a1a03e402a80af0d6203140338423223e4d842d481088003000c00e864d00fe01e49848001000e4954132825d212e4d8433383250a0a02640e282e90ba20414358810999c21f92082c07900060074326807f2612001c92a909726c208b43338055092a3cb40668cad01f3237430788de80f308b403f801d0c9a000c07c80790bda39a4430871926761844497407980fe007432685ad00f2027698d84e280f30074326807f0b5a099407c80070006199c1928105021200ac08f809d015e1ac40628d1d08ee39e48b685a900f21f9204ec5ad062645bc11685a90139042632685ad04ca001c33383250a0a02648998e78820b007407c80910c9a01fc2d6826504ba001c0018667064a4b443b98431023619f41b640f9800e08b4189807f003a000c333832509ea13e428d83e7038a0fcc02385f126de00fc04e87950ded024601180270a0901fe003832500fe434c001809126161e7a07bd361012d03be9858ab28123001c192807f21a6024203fc07f0f9903b67468039808a00e204ecee71b263afc7168e691aa201543cc82b9042e2572049c273000d01fe00e807f24aa1fa4271407f80060074559906307961f2a03bc5f1007e01dc03f834480ef0fec2f88077007d016632683250d52226c13d40539a42026200ec00324aa03b4049807b056a001c02c8053064a199c329858f21f608b423c801d01de025c22b842d08a6136426d91a90b9e03e407b8e81013903be00e800324aa03b4049807b056a1454003805900a60c9487d822d08f20d1c8cd842d0ef6027484682c901de46a438a409d9aa239a46c98cf302fe1c9200ec00700b2024c02983250cce194c2c79255000603b403d825f0a2a08b4127857b0b82170c2e485f5013a113c26384d909b603e495d80f7095a12cc16782ef0d120db42ac86b5121219cc3c78769003903e612f832521f6199c329858f08ee126495e82c9095a03e406c81018746059c1b640f987420bfa04ec3d1088a242411686730f0e1db43a685a110c2027473086371cd503de333854f0aaa19fc27840f19d1e26ea076c05900a603a6003832501d103ae107836c81d3199c329858f15c50396333816f0772038e1d0836c80a70164003866700064954120805300f6037e11685ed1cd233cc6c9886102fe185c29240538e8e099c022805300b90376116811911aa01d47188e3b056e390205cc5ed062602d67458ebf1dce3a8c15b828100e9026e656808b00aa1e92049c059000e0c9433386530126163c3cf4097807e17d4187409380b2024611685ed1cd2218440e861d0c2e1f9c5c8407ba00a01ea03ec07d0ba50216229809480f73ea4167407593a625044ea88e1024e2782033c0c123ad018e3c0907a80c308b446a8e391c7a3ff437682de80bf468492b4059800e0c94333865321a6162c2c48c0f24aa16942d3826500723a349b7804d91821f9201cd361001b402406280fb001900c646a8e688033145c2d39254801b34742264003800e199c192808f001a3f848698343047a097c00186ff073646cc080836d001200646ff811f220e) (ReplayFast.packedGroup 6 0x1c62018c00700160084000866724aa0cd49be807904f649dc92b80c3213646bc2b28f9b1566125c8b783e91f19002e01091250002001c1929039048e09ec06480c305da00c400588750ebd002e0038001064a40e4123800b20a2052c862400b800e000419290390b160cb40054031800e199c19280012072091c13d80c90f5e4952010c0650002001c3338325068e008415a8031009e0cf412c826106ce0dac2f683a102d2065c81c8035250a16648c1802707920f0c02a8e17007e1bdc83d867d249a0a34030405589e612c4229844d01f611ea01ac89503e900c601080650002001c333832500d600c419a937d006a1d642cc8ec30d4201940038667006201ac01a875900864df419a802101121e0403182b3059900d6032803126fa01ac0108007263e0004333832525ee1cbc02a85ad00fe01dc16880ab014a120c0b4803480ff4df41929249059a02ac9428767090501569be80550fa201de94282eb255d01569be9249059a02c494286e68063001c010907d00ca00043338325207213cc02a85ed015e00c483481790a260b3470b803f05a24ed405284911f02366c37b9275213500c600383250cce019400084f301be00860328001000e199c19283130062013c19e836706d60e840b48197207213cc37d9059071e00842d285a7017a032c80484df0c6a493421a845714423c1a018c00125ee01dc03285ed00623c0203bc06b00fe01940918077184101fe035800700ca0004333832520724bdc279813b02964f1c2c6858b079a02bc0178f9f0f8a02f406486352012144c8dc85a3044a4a7c19c406b800e0194035803120f901de3c481d680d700040038667004201e2032c065000e0c941a1825f21a6000433385ed00d60f241e1885f00db4d841e0406b864a4bdc1a1825904be008e00c802f00461612032c03700ca000497b871880cb4954003800100ca07b481b879a80cb001c000925500ca4c640039255000220b4032c3250336008c2064037a18a0002011c667277a05a40e183a306d9006605e80c9062e4c8a005c00109e6001c19280192071000600386670002002c82a83250dfe0ebc1cd91b3251a0db413a832d06d20cf40328111005e01440218097003a441c6ff865323521704229401d8b8e49e2005c001000e199c1928037066a002c00e804f067a05343df812f032e008c2c392b1232e0e8c1d080090b8201ac03683f5012d01b61dc845480d70cd43a28453012d007600580370002001c3338325003a01ac13b80771d3e01b40038667000200dc005801d00ca0c945718077866a163c9c68ffa80d70074003800b000200dc9be8667064a01ac03f8077059a0b4405580a5029a0c5c08780e280ef001c1928667000200dc9be800b003a01ac03f831301ba385c84b8ae280d70cd49c68f9900d50076003800b000200dc3338325003a019483e83530f3e01d62c79395072a127200ec0070016000401b8667003a1e7c032c587007710042d7401d800e007483e800b000200dc33383250b1e18ac0358a2508021efc38b92e5009209e4169849d06020e1c01b8001000e199c41181230ce61c7c3c3874d0532060442b401d800e002c000803726fa199c19280ef05563eec03b400b806e00040038667064a002c027833d029a065c08a82448017000401b937d000e199c192801d001641f43c58031081216b403f864d059a03a4168810f014a00d61b683a1062d00c611685ed12d600c2005c01d000e000401b937d066a199c19280651bae09ec92b92770186034c06b91930d12033c8748d1d0ade0da49c69057235e002c2f6875900a20212005c5ad001619342aa400b8b5a166c18984791a6601d401d848b006a22ec6d9817d06b20254465800b04ad02566d9817d06b2232c14386a71972333c65f8cdb0da641ba01dcd33093600ec2d183e90dde088c552406586260074000803726fa019415880dd0172401470b8d8107d2225c24d4065803a001c000803726fa0cd43338325271a233c7cc86530b1202e200ec001006e4df400e806504f64f0406180b080cb001c00e8001006e4df4333832500ca01fc3e8408990d617b422b809480ff4a14159807780fe0db2032c00720fa000419a8667064a01dc16982d105d641cc83d8317018a347403280798b121004997407780020cd40038667064a401472e80b1009203143df8d1d0b12019643585ed08ae01da023c2cd01e60b4200ec001006e4df400e8dd724ae1f349688ab2803b2acc00386670002007408a8325021e0db497e8113062600dc2c485ed016900760008037029a010c00e8065017500760008037029a0144021831326fa0cd400e82b101b900de0008007064a04ec0a5804700f20ebc01b833d04b24e4c0f98277112900de02380f10002001c0a5813b00f24c7c2568511064a0ebc48884c5090a09d49e4916f014a4e8c162900520fa08b402a866701f203347c0820f03d2455c2498f2d085a08b408c88d51cbe393471b8cbf1ca63904733808909520b94073803681f3199c1a3836d0e2a0e8c33e85f50732106c2f340f1800e0c940008079075e011c02a814b027603c419e8259272607cc00480bd018e34540b7822b19a61f2430887ce81e3001c192800100f20ebc0238055029604ec98f84c5090a09d404ed3c90f3d01e6000804700aa052c09d80070cce0c9404e80790ca6))) (q (q (ReplayFast.packedGroup 6 0xe06380028043001c0008e1f064a42b41a18147026e0cfc33386530132141403e83c908a6113407d9056803f162447e4003811e02f406480cb209a4024001401b8f221c8c3c3874d05321b8a000c0070cce00041b7801b20aa0e6c8d98fa322be42448d88ce9037a08ec0a086c52249006e003800106de0c94018801b1fda484400f8691067e4dcc00492e6803f0004018801b000e3fb40b2827506de007c010934f04cd007e00383250062000400d8fed06de303c9a9800908224dcc973401b8062001c00080210036007c707825904be04cc00c86c4803f001c33380010062008400d803506de0c9401b801f0246050482880470d7e0d9c8cb84e526160e1c0c28313009a49ec0a14037800e00c4010801b064a303c12e826509c6140c1e3882c806b05148ce81d521a9006e0108031000e00043338325006a383c12c826104be05140998583006e006c13b8009272a0acc02488b310964cc2024c73905d1006e0038e0f0266097c12c836f0cce0c941b38a2507424a1442584c50d76006a01bc001000e00d470781450042098401882590b0604cc192836f02c2199c2fa803704ee00249ca91410b820124329404d809a1b946a5906b04363a24646404d8c2e183c62c910f187500de0008007006a383c09981450042097c12c803106de199c1928367232e0e841ae9285009a212c01b404d8002001c01a8e0f028a199c192836f06ce04cc018919706ba06141d0802104c217d40b085bd0b861714024c0990122113c1dc879e806f04cc262801b0792439a01ac007064a000401080310cce00dc024801f028a04cc0a0803520a1012601b80070062375c13a8001064a199c2e085c70ca604fc70781411f3222342c187f11cf22aca01bc021006200040038667003e05140a08047006e3e62023c3250087303c82c40378062001c192800106de199c1b3802107921d1c33e90fe806b161c00585aa8063001c000836f21c2001c0008667064a00c401a85ed00421ddc11d8009223a1bc406480d702ba129468e88b2806b00c4003832500020dbc0b0866700421ddc12e911d04ca1bc492b80c901ae057434482f9090615bc28086528063000401885ed000e0dbc7804031800e199c192800106de0dac00f818502820cc4018802104ba216c780825d000e199c19285a50be616a42d9844f017a032c98d84de8063001c000836f00d2199c192836b003e06140a081450662008412e800b10b600c48388453009900c6000801f0282001c1b7866706620c94010825d10b60514005806906ce0e841b5818502c216942f98653089e001404883b91565008600393530001007e0038325259a0002007c4830b65002e2d38098800b4c6421840018016001c8d8905523660e6c0008667064a007c0888005001e0a3c443814d067a012401082f306ae179401881c11d86159439a403181820c5c1694021803e002c00391b3022200041929055000a0a3c0a680510092010c443833d0cce0e6c1b6908b040e3b0c27d85650b0e441c03091c90b9e16f422882f105a500168d891b30736199c192912506da422c7618565220e0bdc2ff80050ac618d200fc0070016415400091b323620e6c333832521a208f400f836d224a0bcc908800f055a097c23f8db1005d007e8d891b30736199c192908b022e13ec2b291072392097c51184c30009002e00f8007064a00040058275006200d412f86fd1d3e008419e8667006e1efc0a6812f257100de13a8277064a4844425832c806b00c400380010016007c0108035064a4c7c83e8357006e019413a82770fc6011c23d4037800e41f41a9931f04ea09dc333832505664e443158669093a01d493885dd08f6027c2fa4031800e0004005801f004200c401ac667064a161c44987bf080209942d74021800e002c00f827500020c940108fe124aa0d5c12f80370fc6159401a4037803e001c92a8fe1045a00241ab808d013500d613a87e30b0a167c2b681c280430084005801f0063375c011d30b15c50086003801f001600041928c0f21a6375c2039255105a104200fc01f0016001c192803100420cf40cb91968043007c010825f001600040038325006a10740118ec30aca40dc35c40238002002c0038021003e096412f83252422008a01ac0010016008400f8261006a08b42fa87631cd100c6000800b003e008412c8007064a484401b801906590086000800b009e0004005801f000e0c941328659263220b200fc00700aa41f492a80310b9a00840058001064a00d4030801f00f60b340358001083a001c3339233080218cc83d844e80d7107495c814d00cb0124168401f8cce4a14159836d0186034c06b8169116a007a030c22d1c2e17d4734929f11a90156000800b0042013e01a8ae2807701c493840358b1e18ac9194031800e002c00083252072164c01893391ae64c7c39f4031800e000400583250996008457140038116000a010c001000e0c9400588930b0e199c01d80928017000400386670042002c018823b223a1ddc92b80c901a6426c2b281c3006a1c64027833d066a1352027c02100624474064823b0002001c192800b0eee495c84d85650cce034c0e180350e32097c2c2864d06824ef41ab8535005d00d6192819b081a05a481f93bc8063002c01080310b9a1e2a018c03100160084000925526fa49dc92b909b0aca) (ReplayFast.packedGroup 6 0x1c70f931b003204dc00d4019801a0004003800304c20c4c12e8667000a387c1928fe1007200ac02080492396047c08b81b70ca616942d3937103b6006430a804d00620db488e805f01ae426c23b85590926131c339878f0ed215cc47f8930809b000c00380011c3e199c192834701da1c547738345120a0d4c1d3404181a6447401440398002001c7f08003001a4c6c12e832523ea001470f8667076e066c17c8483001e17cc899865322da136401c911d06a6495c06986aa8073136433380e501a600de1d1863506da1ba497040298cce0402006c0070002387c001800d0052199c192803704b20cf400291cd0072054c28088ab048a11d40674039800200a40a48003006e096400680070cce0c94436833d028e17b470f91cd02a601041e4864d048a071c01c8d2f009a04dc42281e301fe063c01e40398e5222ca01bc00d000a305a019cd9319e638b46f486eb00661af2014c0030052096412f8007001a17b400280011c3e473401c83eb1f8200dc02040398002001c70f91cd000600a412c825f001a17b43338325005e12941e49133009e288c01c88b2809f00040038e1f239a00a40018259064a199c252825f005e0f2400685ed0306013680288b2808b3fc48e540298006001c333800d064a00143a380810c9a4d8c0008e1f0216007c76181b3233a0124008805c801b000c00380011c3e003409b91cd00370cf412e82610cce0c940cd838f27264d2401440198626006c0bd88f90c3624fa006c001000e000c130825d0cce0c948fa8e1f021600640d7811f022e194c006804d008a02ca026c66703ce08c4022c0c3223a0db4018c67f1f2d00360018007064a199c00091f504c2097400c810b023e194c2d385a51c3e06bc3ea802b022e082400684dd0ce21bac3144029819e016200cc01f1abe003a002c003000e000470f8667064a001482a839b2366487c8d886ff055206d414b84a50336111c0a985ed1fb601140f3923d0462006404f8424803348f4118803111d5001600380010006001470f8667064a00a409b8147067a00648e6804d04b202b438484a51201013633390510a32009633e8366803300040148147029204dc0038003000a17b4333832510da0094026801903a5013600180070cce1d1c82c84fb0099009601280190006009412c80010052051c0a48137000e00142f681f5008100960038001000600140148147026e1d1c35f8267004a247a014c0070002000c0028e1f0cce0c9401491cd006a4e640d2823d1fb606dc03940359c3e199c192803521de02b40c181e5035e047c118865310e603f407f86b3248d00d68e6866726c6060c051804b20a2146433e80b706da081c9704029800e00040018e1f064a00a400c803503a606dc97086c8809b000c00380011c3e199c19280ed00f900d6003800100060014014803704b2097c2f68e1f064a4734020864d0b2a07d400892732396012441181c70bda199c01a4049a00a12ec0f34035903a1854109923d0462076c07f8471018602fc88e836d070e00d483586171721010600180070002387c33383250b0a014c03e800d00721cb201bc00304b2097c000883507b900d6835888a805300040038003000a17b470f8667064a1d1c9b180291abe4674085801103661f5402e8ec30fd607d447587bb046200c607f84568053001c0008003000a00869b1801f8216060c0258854800b387c333832523ea098412e8589000a1dcc329813702360db408f83a32395000e0038667064a00041a180032366076482a81dd2362387c37f801f104e0a7c39b83c30792051c09b833f05a6020c83985ed1165007e82a82a9052e1cda001c0210006001c00086670062007c463812d00ae01bc05682eb03c641ec2a69246803f000401880290bda00840018007064a0d0c856833f0cce21b400f91eb03ba0b4c839806311660f24044401f800e199c19286531d86140400f40318052008400180010f3e04b403782eb062e41ec8669246804300040018029000e0c941a18147026e42b4333931f0bda07d4329802101c23b0c28082a1273221b400f40218002001c1928343026e051c001931f03ea00a42f68021052e1614150806f0f8d00a60018001000e0c941a18147026e199c46984d710820f0c01785ad00524b0400383250002000c1a18147026e234c420866709ae0f0c0178029215a16b432984e507a2048c8e387bc8053165c15082d1266e0b3200dc04105c1000e0018ae3000e00041928343028e04dc70f801b239a120a00dc5ad1566000e0008007064a0d0c0a38137215a387c3338003239a07d43298ec30b66140400d85ed003e100c9b3876b034a449433e86cc803f001c0008e1f064a0d0c0a38667001a01f200dc001000e0c948568e1f068604dc0a391cd03ea199c32984e5024616b4461932f07a2471c0144003800e0c4c00083250686051c70f801b0bda000c00d86ad0036001c1928001068604dc0a381f50ce61e1c3c8874d0e46001c000832506860cfc8568e1f0cce21f4402871b0532087437187491582185c55e401b8b1216b44618007064a0c4c00f829700020d0c09b85890b5a051c98c891f224a42b405384e50cce4cbc1fe833f1c3e229c99783d10b120c4c09191c705aa19cc4728a0f1466087400d401f8002001c1928343028e04dc8568e1f0cce007c2f6802103ea)) (q (ReplayFast.packedGroup 6 0x5400780090cce0e6c70f80db23660c941a181dd0019003e45985f50b8e113c88384b70add002e8d981b50a3e0e6c82a882704a64e5424e85d1097a4b7c25587370362242a002c0070002387c8e68001000a000c0038667064a002c056800f026e051c2af8013118e04b4037801103c60bac18b84c310a1004e09b832504b2054c25285d12595004605688c7025a01bc0f182eb20f613ac923854d1119003e0028001001602b40038e1f0cce0c9492a90d321de079412c81ff0462030c44480fd2522047c6b380352659002e00080070006199c192800b2422005c00781470972054c2af82750022066c19e8025246500462728007000609d40008005064a005c0a384c30292048c1898e1f0cce4524313803b246645c484d8227212e10841d1932f0e2e385c1cc83d1227e122c08c8103042622b433991c70f221c8c371400f8016005c0018007064a484400080051c3e199c7f092550336003c27d8ec3144615942b384c32086499424f8f97240e0d54118868901fe007a007c6670306011402583a302d60042005c0050006001c0008e1f0cce0c94005800f026e051c25c86c50abe09d493f833d2292189c3b582271ffe03aa007c0070002387c92a800f200a41040f3400f800e000470f8005064a199c005801b24aa000c30086c9001e1d1c0098fe100320d4c6eb905126620074344930b26ea02a490393a9040a125200cc0070002387c19286670016495400186010d92003c1b683a12226008a009d19b01ed002e0008005000e000c70f8667064a002c09b8149028e12e42af809905b63e643fd85d100320cf41339393212e00242498f2d00261e8c307834c80330004002800b026e051c0a48003000e0c942af82db0ff6199c25c88fd15c5002e00380011c3e199c19292550c02002c9b18183008a012c1d18011a0a20db2005c001000e387c002860124aa000c0e48667064a0d1c1048c0f212e4d84005802b023e3dbc0f2923d20be086423b84930b5200ca005d0970412387c192804505f2002c79685d10925001600380011c3e4734002400da0e60b4a002c00700060004002800d002204dc0a386c504ea0c943338149002a096425c809c802b0a544744011800e000c0008e1f0cce3f8492a811d04be13142c783ea801b001c0008e1f239a00340018001002a12e4003800500220c94908815304ea1c2419e809c802b001c1928001000600140068fd90022484470f925504be0964017864109fe05a495c87f30b924d8401f84dd0ce1004619291f504c20062006c0050006001c0008e1f0cce0c940068015004e02f4065883510820244008900909be194c04b882f0b7e113a006c0050006001c000802104c2096400681530ba24e543cf401382de1014669400d800e000470f8031000a008412f82610006199c1928fe1002600ac69080f7001a00b4014835300121a24459882f00ce12d2014c02900b601243eb882f01fe0282016c0070002000c00280210062387c00982611a4200ac07b800d1fc209643338325005a09dc1a985c100124ca43448653089e0dd47b7402d800a00841308031000e000470f80131a4200ac07b8003001a1e7c1308003000e199c2c7930b1fb600b438b400d9fc2097c1308e1f064a18c43198037001a030480487d6801b098469080d92396028408f904b001900de2e185c7023e00a48e540138002001c7f0800504b2097c13080031c3e199c19284c50abe00bc25283c9006e004c37490e706a648ec34440138c62004a01bc3c90ea201b2009c5f5008a060c0609005002500c6002802104b2097c000814907b9008600380050006000470f8667064a0cfc8568343026e051c25c855f01320b6c28284d70ba20f2401086e921ce09dc1a99395228e1a2403383170599008631886330c5635b403d88b30bea113c83d84df01ea0b2a002c001000a054401080010006001c19284c31d86288c2b281470bfa426c7cb83551fc100860038001000a000c0a88e1f239a1f34007c667064a47d46078587001e14042718275081e0d0c9d18627065e03442f4845b0499006e85682092339001600380011c3e47340024019981e161c2d7911b1e21001600d8005002f001c00180011c3e199c1928017026e13fc0219254800b001c0018325003648440008005003212e40a987cd04ea0c94908866705f21ff491f85ae803f170c2ea803c8037001c1928001000a000c00d8137028e157c2828007000617449ca8ab28037001c00180011c3e199c92a8019002e011c08f933e8033001c0008e1f003e4952006c5c30baa114a002c149215a08240104003800e000470f8667064a000c002800d20aa0e6c8d9921f23621bfc0da9125047a066c1b384a5104e0cf469a802f079217b402488b2801b000c00380011c3e199c192800d003604dc00c8259239a054c25291332595006600c800515c5006e000800d000a000c0038e1f0036096405690ef03ca07fc11880c301fa0acc6b3401b800e000400c85ed000a000c70f8667064a1d1c18993632516020400d803109f6011406980d5074615b42f740318cce14147738ebf010e0b5c01880d301aa0e8c2b485ee8063364c2828347239605bc2a485231bd23d6c7a78107095207ec0248cf30dd6039c809401ba6c6199c8ce81830096414400d80d301aa00da00dd2ab23950066000800d0006) (ReplayFast.packedGroup 1 0x7064a199c0008e1f0006001482a839b2366487c28f91b1036a002c69a829f088e13142af873f0c82067c1e483c30daa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28315 : (runProg 6 (evenMask 217) (s28315,get4 s28315 0) p28315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h54 h64 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s28315 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R Z5107 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,(R Z5715 u124 124),Z1762,Z1762⟩,⟨Z2761,(R Z7333 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z194,Z4492,Z194,Z194⟩,⟨Z971,(R Z5228 u112 112),Z971,Z971⟩,⟨(R u54 Z1930 54),(R Z5838 u112 112),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z3254 127),(R (R Z7529 u28 28) u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4822,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5440 u96 96) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3546,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4971,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5582 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z7141 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4226 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,(R Z5133 u84 84),Z779,Z779⟩,⟨Z1808,(R Z5747 u120 120),Z1808,Z1808⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7379 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z287,Z4574,Z287,Z287⟩,⟨Z1056,Z5253,Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R (R Z5869 u120 120) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3352,(R (R Z7627 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z4856 u120 120),Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z5478 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6937,Z2207,Z2207⟩,⟨Z3618,(R (R Z7804 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z598 u108 108),Z5016,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u127 Z1597 127),(R (R Z5618 u96 96) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7191,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4364 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z5159 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1851,(R Z5780 u120 120),Z1851,Z1851⟩,⟨(R u57 Z2946 57),(R (R Z7440 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4666 u112 112) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1092 54),(R Z5274 u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2021 71),(R Z6791 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3415,(R (R Z7684 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u90 Z480 90),(R Z4904 u84 84),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5504 u124 124),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6999 u28 28) u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3670,(R (R (R Z7828 u44 44) u52 52) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z647,(R Z5048 u120 120),Z647,Z647⟩,⟨(R u65 Z1694 65),(R (R Z5640 u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,(R Z7238 u28 28),Z2643,Z2643⟩,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4446 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z908 90),(R (R Z5187 u84 84) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1899,(R Z5809 u124 124),Z1899,Z1899⟩,⟨(R u57 Z3034 57),(R (R Z7479 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4751 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5298,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z6859 u44 44) u108 108),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3469,(R (R Z7723 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z525,Z4927,Z525,Z525⟩,⟨Z1384,(R Z5548 u120 120),Z1384,Z1384⟩,⟨Z2412,(R (R Z7064 u44 44) u108 108),Z2412,Z2412⟩,Z3756⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5071 u84 84) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1743,(R Z5687 u112 112),Z1743,Z1743⟩,⟨Z2662,(R Z7281 u52 52),Z2662,Z2662⟩,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4174 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R (R Z5112 u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,(R Z5723 u124 124),Z1779,Z1779⟩,⟨(R (R Z2769 u118 118) u125 125),Z7346,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4502 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z991 u28 28),(R Z5233 u124 124),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u54 Z1943 54),(R (R Z5844 u112 112) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7557 u44 44) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4832 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,Z5454,Z1197,Z1197⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6911,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3577,Z7776,Z3577,Z3577⟩⟩,⟨⟨Z577,(R Z4976 u120 120),Z577,Z577⟩,⟨Z1554,(R Z5598 u96 96),Z1554,Z1554⟩,⟨(R u121 Z2538 121),(R (R Z7148 u44 44) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4240,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R (R Z5141 u84 84) u112 112),Z795,Z795⟩,⟨Z1816,(R Z5758 u120 120),Z1816,Z1816⟩,⟨(R Z2850 u63 63),(R (R Z7388 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z291,Z4598,Z291,Z291⟩,⟨Z1067,Z5259,Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R (R Z6727 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,(R (R Z7639 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z458,(R Z4865 u120 120),Z458,Z458⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5486 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2226,Z6941,Z2226,Z2226⟩,⟨Z3633,(R (R (R Z7813 u44 44) u52 52) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z620,(R Z5027 u124 124),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5623 u96 96) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R (R Z7198 u44 44) u108 108),Z2602,Z2602⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4386,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z5166 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,(R (R Z5786 u120 120) u124 124),Z1860,Z1860⟩,⟨(R u121 Z2956 121),Z7454,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4686 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R Z5282 u120 120),Z1114,Z1114⟩,⟨Z2035,Z6811,Z2035,Z2035⟩,⟨Z3427,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z485 90),(R Z4910 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1358,(R (R Z5518 u96 96) u120 120),Z1358,Z1358⟩,⟨Z2334,Z7021,Z2334,Z2334⟩,⟨Z3696,Z7834,Z3696,Z3696⟩⟩,⟨⟨Z652,(R (R Z5054 u120 120) u124 124),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R Z5647 u96 96) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2647,Z2647⟩,Z4028⟩⟩,⟨⟨⟨Z161,(R (R Z4458 u96 96) u120 120),Z161,Z161⟩,⟨Z917,Z5210,Z917,Z917⟩,⟨Z1905,(R Z5817 u112 112),Z1905,Z1905⟩,⟨(R u121 Z3058 121),(R (R (R Z7484 u44 44) u52 52) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4764 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5303,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3489,(R (R Z7729 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z535,Z4931,Z535,Z535⟩,⟨Z1390,Z5560,Z1390,Z1390⟩,⟨(R u127 Z2443 127),Z7075,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3762⟩,⟨⟨Z705,(R Z5091 u84 84),Z705,Z705⟩,⟨Z1750,Z5694,Z1750,Z1750⟩,⟨Z2695,(R (R (R Z7288 u44 44) u52 52) u108 108),Z2695,Z2695⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4203 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R (R Z5118 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R (R Z5735 u112 112) u120 120),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7357 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4526 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5239 u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1963,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1963,Z1963⟩,⟨Z3323,(R (R Z7584 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),Z4838,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R Z5462 u124 124),Z1206,Z1206⟩,⟨Z2171,Z6919,Z2171,Z2171⟩,⟨Z3593,(R (R Z7787 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z584,(R (R Z4988 u96 96) u120 120),Z584,Z584⟩,⟨Z1559,(R (R Z5605 u96 96) u120 120),Z1559,Z1559⟩,⟨(R u121 Z2547 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5146 u84 84) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1822,(R Z5766 u124 124),Z1822,Z1822⟩,⟨(R u127 Z2868 127),(R (R Z7407 u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z295,(R Z4638 u120 120),Z295,Z295⟩,⟨Z1074,Z5263,Z1074,Z1074⟩,⟨(R u7 Z1997 7),Z6753,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3382,Z7667,Z3382,Z3382⟩⟩,⟨⟨Z467,(R (R Z4886 u112 112) u120 120),Z467,Z467⟩,⟨(R u121 Z1277 121),(R (R Z5492 u112 112) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u108 108),Z6976,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3644,(R (R Z7819 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z628,(R Z5037 u112 112),Z628,Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5630 u96 96) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7208,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4410 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z880,(R (R Z5173 u84 84) u112 112),Z880,Z880⟩,⟨Z1867,(R Z5796 u112 112),Z1867,Z1867⟩,⟨(R u121 Z2963 121),Z7463,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4712 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5288,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2047,(R Z6827 u52 52),Z2047,Z2047⟩,⟨Z3439,(R (R Z7701 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z503,(R Z4915 u84 84),Z503,Z503⟩,⟨Z1369,(R Z5535 u112 112),Z1369,Z1369⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z7032 u44 44) u52 52) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3713,(R (R Z7839 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z663,(R Z5062 u84 84),Z663,Z663⟩,⟨Z1712,(R Z5660 u120 120),Z1712,Z1712⟩,⟨Z2652,Z7266,Z2652,Z2652⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨Z178,Z4472,Z178,Z178⟩,⟨Z938,Z5216,Z938,Z938⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7497 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4777 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5308 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z543,Z4952,Z543,Z543⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5569 u112 112) u120 120),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2463,Z7111,Z2463,Z2463⟩,Z3789⟩,⟨⟨(R u7 Z714 7),(R Z5098 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z5702 u120 120),Z1754,Z1754⟩,⟨(R (R Z2716 u84 84) u124 124),Z7298,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,(R (R Z5123 u84 84) u96 96),Z771,Z771⟩,⟨Z1796,(R Z5740 u120 120),Z1796,Z1796⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7370,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z269,(R Z4542 u120 120),Z269,Z269⟩,⟨Z1046,(R Z5243 u96 96),Z1046,Z1046⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5858 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3337,(R (R Z7595 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4850,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5470 u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6926,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3613,(R (R Z7799 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z594 u108 108),(R Z4999 u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1591,(R Z5612 u96 96),Z1591,Z1591⟩,⟨Z2556,Z7179,Z2556,Z2556⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R (R Z5154 u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5772 u112 112) u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2888,(R Z7421 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),(R Z4658 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5268,Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z6775 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3388,(R (R Z7674 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z473,(R Z4892 u124 124),Z473,Z473⟩,⟨(R u90 Z1317 90),(R Z5497 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2241,(R (R Z6988 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3651,(R (R Z7823 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z635,Z5042,Z635,Z635⟩,⟨(R u1 Z1672 1),(R (R (R Z5635 u96 96) u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z7227,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4432 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z895 90),(R Z5179 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨(R u57 Z3021 57),Z7471,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4745,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5293 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,(R (R Z6846 u28 28) u52 52),Z2057,Z2057⟩,⟨Z3446,Z7713,Z3446,Z3446⟩⟩,⟨⟨Z519,Z4922,Z519,Z519⟩,⟨Z1376,(R Z5540 u124 124),Z1376,Z1376⟩,⟨Z2401,(R (R Z7049 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3733,(R Z7848 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z679,(R (R Z5066 u84 84) u112 112),Z679,Z679⟩,⟨Z1736,Z5674,Z1736,Z1736⟩,⟨Z2658,(R (R Z7274 u44 44) u108 108),Z2658,Z2658⟩,Z4064⟩⟩,⟨⟨⟨Z189,(R Z4486 u112 112),Z189,Z189⟩,⟨(R Z964 u84 84),(R Z5220 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z5830 u124 124),Z1924,Z1924⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7510 u52 52),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4782 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5429 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6888,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3519,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z547,(R Z4963 u120 120),Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5575 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7126 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u7 Z722 7),(R Z5103 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5710 u112 112),Z1758,Z1758⟩,⟨(R u54 Z2726 54),Z7304,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4134 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4162 u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R Z5108 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z5717,Z1763,Z1763⟩,⟨Z2764,Z7336,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4498,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z5229,Z973,Z973⟩,⟨Z1931,(R Z5839 u112 112),Z1931,Z1931⟩,⟨(R u127 Z3255 127),Z7532,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z386,(R Z4823 u120 120),Z386,Z386⟩,⟨Z1187,(R (R Z5441 u96 96) u124 124),Z1187,Z1187⟩,⟨(R u121 Z2128 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3550,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z573,Z4973,Z573,Z573⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5584 u120 120) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z7145,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4232,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z780,(R Z5134 u84 84),Z780,Z780⟩,⟨Z1813,(R Z5748 u124 124),Z1813,Z1813⟩,⟨Z2825,Z7382,Z2825,Z2825⟩⟩,⟨⟨Z288,(R Z4578 u120 120),Z288,Z288⟩,⟨Z1058,Z5254,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z6723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3353,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4857 u124 124),Z440,Z440⟩,⟨(R u57 Z1254 57),(R Z5479 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2209,Z6938,Z2209,Z2209⟩,⟨Z3619,(R Z7806 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z599,Z5017,Z599,Z599⟩,⟨(R u127 Z1598 127),(R Z5619 u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2589,(R Z7192 u28 28),Z2589,Z2589⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4372 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R (R Z5162 u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,(R Z5781 u124 124),Z1854,Z1854⟩,⟨(R u57 Z2947 57),(R Z7446 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4678,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5278 u112 112),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6798,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3422,(R Z7688 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z481,(R Z4906 u84 84),Z481,Z481⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5506 u120 120) u124 124),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7005 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3689,(R (R Z7829 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z649,(R Z5049 u124 124),Z649,Z649⟩,⟨(R u65 Z1695 65),(R (R Z5641 u96 96) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,(R (R Z7244 u44 44) u108 108),Z2644,Z2644⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4447 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R Z5188 u84 84) u124 124),Z909,Z909⟩,⟨Z1900,(R Z5811 u120 120),Z1900,Z1900⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7480,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4755 u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6861 u52 52),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3470,(R Z7725 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z526,Z4928,Z526,Z526⟩,⟨Z1385,Z5553,Z1385,Z1385⟩,⟨Z2438,Z7069,Z2438,Z2438⟩,Z3758⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5088 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1744,(R (R Z5690 u112 112) u120 120),Z1744,Z1744⟩,⟨Z2663,(R (R Z7283 u44 44) u108 108),Z2663,Z2663⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4178 u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R (R Z5113 u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1782,Z5728,Z1782,Z1782⟩,⟨(R (R Z2770 u118 118) u125 125),Z7348,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4503 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5236 u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1951,(R (R Z5845 u112 112) u124 124),Z1951,Z1951⟩,⟨Z3317,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4834 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1199,Z5458,Z1199,Z1199⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6912,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3579,Z7777,Z3579,Z3579⟩⟩,⟨⟨Z578,(R Z4985 u96 96),Z578,Z578⟩,⟨Z1555,(R Z5600 u96 96),Z1555,Z1555⟩,⟨(R u121 Z2541 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4242 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z805 u96 96),(R Z5142 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1817,(R Z5759 u124 124),Z1817,Z1817⟩,⟨(R u127 Z2862 127),(R (R Z7392 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z292,Z4606,Z292,Z292⟩,⟨Z1070,Z5260,Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6737,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,(R Z7641 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z461 u26 26),Z4879,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5488 u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2230,(R (R Z6942 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3635,(R (R Z7814 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z621,(R Z5033 u120 120),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5625 u96 96) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7199,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R (R Z5169 u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1863,Z5792,Z1863,Z1863⟩,⟨(R u121 Z2957 121),Z7456,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4698 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R Z5283 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,(R (R Z6814 u44 44) u108 108),Z2041,Z2041⟩,⟨Z3428,(R (R Z7695 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u90 Z486 90),(R Z4911 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1363 u28 28),Z5523,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z7022,Z2336,Z2336⟩,⟨Z3707,(R Z7835 u52 52),Z3707,Z3707⟩⟩,⟨⟨Z653,(R Z5058 u84 84),Z653,Z653⟩,⟨(R u65 Z1703 65),(R (R Z5648 u96 96) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R (R Z7255 u28 28) u52 52),Z2648,Z2648⟩,Z4030⟩⟩,⟨⟨⟨Z162,(R (R Z4462 u96 96) u124 124),Z162,Z162⟩,⟨Z919,Z5211,Z919,Z919⟩,⟨Z1909,(R Z5818 u112 112),Z1909,Z1909⟩,⟨(R u121 Z3059 121),(R (R Z7485 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4765 u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z5304 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R Z6872 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3495,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z538,Z4933,Z538,Z538⟩,⟨Z1391,(R Z5563 u120 120),Z1391,Z1391⟩,⟨(R u127 Z2444 127),Z7077,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3763⟩,⟨⟨(R u7 Z707 7),(R Z5094 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z5695 u120 120),Z1751,Z1751⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7289 u44 44) u108 108),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4204 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z5119 u84 84) u96 96),Z758,Z758⟩,⟨Z1791,(R (R Z5736 u112 112) u124 124),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨Z1023,(R (R Z5240 u96 96) u112 112),Z1023,Z1023⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5854 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3326,(R Z7586 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4843,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5466 u112 112),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6920,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3595,(R (R (R Z7792 u44 44) u52 52) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z586,(R (R Z4989 u96 96) u124 124),Z586,Z586⟩,⟨Z1564,(R Z5608 u96 96),Z1564,Z1564⟩,⟨(R u121 Z2548 121),(R (R (R Z7168 u44 44) u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4338,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5150 u84 84) u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1825,(R Z5768 u112 112),Z1825,Z1825⟩,⟨(R u127 Z2869 127),(R Z7413 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z296,(R Z4644 u124 124),Z296,Z296⟩,⟨Z1075,Z5264,Z1075,Z1075⟩,⟨(R u71 Z2007 71),(R (R Z6760 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3384,Z7668,Z3384,Z3384⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4887 u112 112) u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u121 Z1279 121),Z5494,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u108 108),(R (R Z6978 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3645,Z7820,Z3645,Z3645⟩⟩,⟨⟨Z629,(R Z5038 u112 112),Z629,Z629⟩,⟨Z1659,(R (R Z5632 u96 96) u112 112),Z1659,Z1659⟩,⟨Z2613,(R (R Z7211 u44 44) u108 108),Z2613,Z2613⟩,(R Z3998 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z887,(R (R Z5174 u84 84) u112 112),Z887,Z887⟩,⟨(R Z1868 u108 108),(R Z5798 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7464 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4722 u120 120) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5289 u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2048,(R (R Z6835 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3441,(R Z7703 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z514,(R Z4917 u84 84),Z514,Z514⟩,⟨Z1372,Z5536,Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7033 u44 44) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3715,(R (R Z7843 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5063 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,(R Z5661 u124 124),Z1726,Z1726⟩,⟨Z2655,Z7267,Z2655,Z2655⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z182,Z4478,Z182,Z182⟩,⟨Z940,Z5217,Z940,Z940⟩,⟨Z1920,(R Z5825 u120 120),Z1920,Z1920⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7499 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5310 u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3509,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z544,Z4955,Z544,Z544⟩,⟨Z1447,(R (R Z5570 u112 112) u124 124),Z1447,Z1447⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7114 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R (R Z5099 u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5703 u124 124),Z1755,Z1755⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7300,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4214,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R (R (R Z5124 u84 84) u96 96) u120 120),Z774,Z774⟩,⟨Z1797,(R Z5741 u124 124),Z1797,Z1797⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7372,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z270,(R Z4562 u112 112),Z270,Z270⟩,⟨Z1051,(R (R Z5244 u96 96) u120 120),Z1051,Z1051⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5860 u120 120) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3339,Z7613,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R Z4852 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5471 u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6927,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3614,Z7800,Z3614,Z3614⟩⟩,⟨⟨(R Z595 u108 108),Z5002,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u127 Z1592 127),(R Z5613 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2560,Z7181,Z2560,Z2560⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4357 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R Z5155 u84 84) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z5775,Z1847,Z1847⟩,⟨(R u54 Z2894 54),(R (R Z7430 u44 44) u108 108),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4660 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1080 54),(R Z5270 u112 112),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2016 71),Z6782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3390,(R (R Z7678 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u90 Z476 90),(R Z4898 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1322 90),(R Z5500 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,(R Z6990 u52 52),Z2295,Z2295⟩,⟨Z3656,Z7824,Z3656,Z3656⟩⟩,⟨⟨Z637,Z5043,Z637,Z637⟩,⟨(R u1 Z1678 1),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2637 u52 52),(R Z7228 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4434 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R Z5180 u84 84) u120 120),Z897,Z897⟩,⟨Z1873,(R Z5804 u120 120),Z1873,Z1873⟩,⟨(R u57 Z3022 57),Z7473,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,Z4746,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5294 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,(R (R Z6852 u44 44) u108 108),Z2069,Z2069⟩,⟨Z3452,(R (R Z7714 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z520,Z4923,Z520,Z520⟩,⟨Z1378,Z5545,Z1378,Z1378⟩,⟨Z2402,(R Z7051 u52 52),Z2402,Z2402⟩,⟨Z3735,(R (R (R Z7849 u44 44) u52 52) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z680,(R Z5067 u84 84),Z680,Z680⟩,⟨Z1739,(R Z5677 u120 120),Z1739,Z1739⟩,⟨Z2659,(R Z7276 u52 52),Z2659,Z2659⟩,Z4065⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4489,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z966 u84 84),(R Z5222 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,(R Z5832 u120 120),Z1925,Z1925⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7515,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4806 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5434 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6892,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3521,(R (R Z7761 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z548,(R Z4964 u124 124),Z548,Z548⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5578 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z7132 u28 28),Z2507,Z2507⟩,Z3833⟩,⟨⟨(R u7 Z723 7),(R Z5104 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z5711,Z1759,Z1759⟩,⟨Z2735,Z7306,Z2735,Z2735⟩,(R (R Z4138 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4166 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R Z5109 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,(R Z5718 u112 112),Z1764,Z1764⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7339 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4500,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z5231,Z976,Z976⟩,⟨(R u54 Z1936 54),(R (R Z5840 u112 112) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u127 Z3256 127),Z7547,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z387,(R Z4826 u96 96),Z387,Z387⟩,⟨Z1193,Z5448,Z1193,Z1193⟩,⟨Z2131,(R Z6907 u28 28),Z2131,Z2131⟩,⟨Z3572,(R Z7767 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z574,Z4974,Z574,Z574⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5592 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2522 57),Z7146,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4237,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z783,(R (R Z5135 u84 84) u120 120),Z783,Z783⟩,⟨Z1814,(R (R Z5750 u120 120) u124 124),Z1814,Z1814⟩,⟨Z2826,Z7383,Z2826,Z2826⟩⟩,⟨⟨Z289,(R Z4582 u124 124),Z289,Z289⟩,⟨Z1062,(R Z5255 u120 120),Z1062,Z1062⟩,⟨(R u7 Z1987 7),Z6725,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩,⟨⟨Z447,(R Z4861 u112 112),Z447,Z447⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5482,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u44 44),Z6939,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3620,(R (R Z7808 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z605,(R Z5018 u120 120),Z605,Z605⟩,⟨(R Z1600 u96 96),(R Z5620 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2590,Z7193,Z2590,Z2590⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4376,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R (R Z5163 u84 84) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R Z5783 u120 120),Z1856,Z1856⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4681 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5279,Z1105,Z1105⟩,⟨Z2024,(R (R Z6802 u44 44) u108 108),Z2024,Z2024⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z482 90),(R Z4907 u84 84),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5513 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7017,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3690,(R Z7832 u52 52),Z3690,Z3690⟩⟩,⟨⟨Z650,(R Z5051 u120 120),Z650,Z650⟩,⟨(R u65 Z1698 65),(R (R Z5644 u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7246 u52 52),Z2645,Z2645⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4450 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z910 90),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1902,(R Z5812 u124 124),Z1902,Z1902⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7482,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4758 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5300 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R (R Z6865 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3471,(R (R Z7727 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z529,Z4929,Z529,Z529⟩,⟨Z1386,Z5555,Z1386,Z1386⟩,⟨(R u127 Z2439 127),Z7071,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3759⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5089 u84 84) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1746,(R (R Z5691 u112 112) u124 124),Z1746,Z1746⟩,⟨Z2664,(R Z7285 u52 52),Z2664,Z2664⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4182 u84 84) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R (R Z5116 u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5729 u120 120),Z1787,Z1787⟩,⟨(R Z2771 u125 125),(R (R Z7349 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4504 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5237 u96 96),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,(R (R Z5847 u112 112) u120 120),Z1954,Z1954⟩,⟨Z3318,(R Z7578 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4835 u96 96) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1200,Z5460,Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6913 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3589,(R (R Z7778 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z580,(R Z4986 u96 96),Z580,Z580⟩,⟨Z1556,(R Z5602 u96 96),Z1556,Z1556⟩,⟨(R u121 Z2542 121),Z7157,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4244 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5144 u84 84),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨(R u127 Z2865 127),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z293,(R Z4610 u120 120),Z293,Z293⟩,⟨Z1072,(R Z5261 u112 112),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R (R Z6744 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3378,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z462,(R Z4883 u112 112),Z462,Z462⟩,⟨(R u121 Z1274 121),(R Z5490 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,(R (R Z6955 u44 44) u108 108),Z2233,Z2233⟩,⟨Z3639,(R Z7817 u52 52),Z3639,Z3639⟩⟩,⟨⟨Z625,(R Z5034 u124 124),Z625,Z625⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5626 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7200 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,(R (R Z5170 u84 84) u124 124),Z859,Z859⟩,⟨(R Z1865 u108 108),(R Z5793 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2961 121),(R (R Z7457 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4702 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5286,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2042,(R Z6816 u52 52),Z2042,Z2042⟩,⟨Z3430,(R Z7696 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z488,(R Z4913 u84 84),Z488,Z488⟩,⟨(R Z1364 u28 28),Z5526,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R (R Z7027 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3708,(R (R Z7837 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z654,(R Z5059 u84 84),Z654,Z654⟩,⟨(R u65 Z1704 65),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z7256 u28 28),Z2649,Z2649⟩,Z4033⟩⟩,⟨⟨⟨Z163,(R (R Z4464 u96 96) u124 124),Z163,Z163⟩,⟨Z922,Z5214,Z922,Z922⟩,⟨Z1911,(R Z5819 u112 112),Z1911,Z1911⟩,⟨(R u121 Z3060 121),(R Z7488 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4766 u84 84) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5305 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3498,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z540,(R Z4934 u120 120),Z540,Z540⟩,⟨Z1393,(R Z5566 u112 112),Z1393,Z1393⟩,⟨(R u127 Z2446 127),(R (R Z7078 u44 44) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3776⟩,⟨⟨(R u7 Z710 7),(R (R Z5095 u84 84) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5696 u124 124),Z1752,Z1752⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7292 u52 52),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,(R (R (R Z5120 u84 84) u96 96) u112 112),Z768,Z768⟩,⟨Z1793,Z5738,Z1793,Z1793⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7360 u28 28) u52 52),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z267,Z4532,Z267,Z267⟩,⟨Z1032,(R Z5241 u96 96),Z1032,Z1032⟩,⟨(R Z1973 u118 118),(R Z5855 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3333,Z7587,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R Z4846 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5467,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6923,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3610,(R (R Z7793 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z589,Z4992,Z589,Z589⟩,⟨Z1574,(R Z5609 u96 96),Z1574,Z1574⟩,⟨(R u121 Z2550 121),(R Z7172 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z5151 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5770 u112 112),Z1831,Z1831⟩,⟨(R Z2874 u120 120),Z7416,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z298,(R Z4650 u112 112),Z298,Z298⟩,⟨Z1076,(R Z5265 u120 120),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6761,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3385,(R (R Z7669 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z470,Z4890,Z470,Z470⟩,⟨(R u121 Z1280 121),Z5495,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u108 108),(R Z6980 u52 52),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3647,(R Z7821 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z631,(R (R Z5039 u112 112) u120 120),Z631,Z631⟩,⟨(R u1 Z1663 1),(R (R Z5633 u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R (R Z7223 u44 44) u108 108),Z2632,Z2632⟩,Z4002⟩⟩,⟨⟨⟨Z88,(R Z4426 u96 96),Z88,Z88⟩,⟨(R Z888 u26 26),(R (R (R Z5175 u84 84) u112 112) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1869 u108 108),(R (R Z5799 u112 112) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3018,Z7469,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4733 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5290 u124 124),Z1129,Z1129⟩,⟨Z2053,(R Z6837 u52 52),Z2053,Z2053⟩,⟨Z3443,(R (R Z7708 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z515,(R (R Z4918 u84 84) u120 120),Z515,Z515⟩,⟨Z1373,Z5538,Z1373,Z1373⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7036 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3716,(R (R (R Z7844 u44 44) u52 52) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5064 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨Z2656,(R Z7270 u52 52),Z2656,Z2656⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨Z185,Z4482,Z185,Z185⟩,⟨Z958,Z5218,Z958,Z958⟩,⟨Z1922,(R Z5826 u124 124),Z1922,Z1922⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7505,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4780,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5418 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3512,(R (R Z7752 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨Z1461,Z5573,Z1461,Z1461⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7121,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),(R (R Z5100 u84 84) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R (R Z5705 u120 120) u124 124),Z1756,Z1756⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z7302,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4217,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,(R (R (R Z5125 u84 84) u96 96) u124 124),Z777,Z777⟩,⟨Z1799,(R Z5744 u120 120),Z1799,Z1799⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7377,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z271,Z4566,Z271,Z271⟩,⟨Z1053,(R (R Z5245 u96 96) u124 124),Z1053,Z1053⟩,⟨Z1977,(R Z5863 u120 120),Z1977,Z1977⟩,⟨Z3341,(R (R Z7614 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),Z4853,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5475,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R (R Z6928 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3615,(R Z7801 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R Z596 u108 108),(R Z5010 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u127 Z1594 127),(R (R Z5614 u96 96) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u54 Z2566 54),(R Z7186 u52 52),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4359 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z5157 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z5776 u120 120),Z1848,Z1848⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7432 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4662 u112 112) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6783 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3412,(R Z7680 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z478 90),(R Z4899 u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u90 Z1328 90),(R Z5501 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,⟨Z3663,(R Z7825 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z644,(R Z5044 u120 120),Z644,Z644⟩,⟨(R u65 Z1689 65),(R Z5638 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,(R Z7236 u52 52),Z2640,Z2640⟩,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4438 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z899 90),(R (R Z5181 u84 84) u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,(R Z5805 u124 124),Z1879,Z1879⟩,⟨(R u57 Z3032 57),Z7474,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4747,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5295 u112 112) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6857,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3454,(R Z7716 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z522,(R Z4924 u96 96),Z522,Z522⟩,⟨Z1379,Z5546,Z1379,Z1379⟩,⟨Z2403,Z7055,Z2403,Z2403⟩,⟨Z3737,(R (R Z7850 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨Z683,(R Z5069 u84 84),Z683,Z683⟩,⟨Z1740,Z5681,Z1740,Z1740⟩,⟨Z2660,Z7278,Z2660,Z2660⟩,Z4067⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4490,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z967 u84 84),Z5224,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u54 Z1927 54),(R Z5833 u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R (R Z7518 u44 44) u108 108),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4809,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5437 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6893,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3522,(R Z7762 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z551,Z4968,Z551,Z551⟩,⟨Z1487,(R Z5579 u124 124),Z1487,Z1487⟩,⟨(R u57 Z2509 57),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3835⟩,⟨⟨(R u7 Z725 7),(R Z5105 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5713,Z1760,Z1760⟩,⟨Z2757,Z7313,Z2757,Z2757⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R Z5111 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5722 u120 120),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),Z7340,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4501 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R Z5232 u120 120),Z982,Z982⟩,⟨Z1937,(R (R Z5841 u112 112) u124 124),Z1937,Z1937⟩,⟨(R u127 Z3257 127),(R (R Z7548 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4831 u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R Z5451 u120 120),Z1195,Z1195⟩,⟨Z2136,Z6909,Z2136,Z2136⟩,⟨Z3574,(R (R Z7768 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨Z575,Z4975,Z575,Z575⟩,⟨Z1553,(R (R Z5595 u96 96) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7147,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4238,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z785,(R Z5138 u84 84),Z785,Z785⟩,⟨Z1815,Z5757,Z1815,Z1815⟩,⟨Z2831,(R (R Z7384 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z290,(R Z4594 u112 112),Z290,Z290⟩,⟨Z1064,Z5258,Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z6726,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z7636,Z3372,Z3372⟩⟩,⟨⟨Z453,Z4864,Z453,Z453⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5485 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2212 u44 44),Z6940,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3632,(R Z7810 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z609,(R Z5019 u124 124),Z609,Z609⟩,⟨Z1614,(R (R Z5622 u96 96) u120 120),Z1614,Z1614⟩,⟨Z2596,Z7195,Z2596,Z2596⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R (R Z5165 u84 84) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,(R Z5784 u124 124),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4682 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,Z5281,Z1108,Z1108⟩,⟨Z2030,(R Z6804 u52 52),Z2030,Z2030⟩,⟨Z3425,(R Z7692 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4908 u84 84) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1341,(R Z5515 u96 96),Z1341,Z1341⟩,⟨Z2332,(R (R Z7018 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3691,(R (R Z7833 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z651,(R Z5052 u124 124),Z651,Z651⟩,⟨(R u65 Z1700 65),(R (R Z5645 u96 96) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7247,Z2646,Z2646⟩,Z4026⟩⟩,⟨⟨⟨Z141,(R Z4454 u96 96),Z141,Z141⟩,⟨(R Z913 u84 84),(R Z5209 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,(R (R Z5814 u120 120) u124 124),Z1903,Z1903⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7483 u44 44) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4761 u84 84) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5301 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z6867 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3472,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z531,(R Z4930 u112 112),Z531,Z531⟩,⟨Z1389,(R Z5556 u120 120),Z1389,Z1389⟩,⟨Z2440,Z7073,Z2440,Z2440⟩,Z3760⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5090 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1749,Z5693,Z1749,Z1749⟩,⟨Z2665,(R (R Z7287 u44 44) u108 108),Z2665,Z2665⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4202 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R (R Z5117 u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5734 u112 112),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7353 u28 28),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4514,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5238 u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1957,(R (R Z5848 u112 112) u124 124),Z1957,Z1957⟩,⟨Z3321,Z7581,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4836 u96 96) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R Z5461 u120 120),Z1205,Z1205⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6915 u52 52),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3591,(R Z7780 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z583,(R Z4987 u96 96),Z583,Z583⟩,⟨Z1558,(R Z5604 u96 96),Z1558,Z1558⟩,⟨(R u121 Z2544 121),Z7158,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4330,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5145 u84 84) u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1819,(R Z5765 u120 120),Z1819,Z1819⟩,⟨(R u127 Z2866 127),(R (R Z7394 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z294,(R Z4614 u124 124),Z294,Z294⟩,⟨Z1073,Z5262,Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R Z6746 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3380,(R Z7665 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R Z464 u26 26),(R Z4885 u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u121 Z1276 121),(R (R Z5491 u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u108 108),(R Z6957 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3642,Z7818,Z3642,Z3642⟩⟩,⟨⟨Z626,(R Z5036 u112 112),Z626,Z626⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5629 u96 96) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7201,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4409 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R (R Z5172 u84 84) u112 112),Z864,Z864⟩,⟨(R Z1866 u108 108),(R Z5794 u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2962 121),Z7462,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4710 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5287,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2044,(R (R Z6825 u44 44) u108 108),Z2044,Z2044⟩,⟨Z3437,Z7698,Z3437,Z3437⟩⟩,⟨⟨Z493,(R (R Z4914 u84 84) u112 112),Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5529 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7029 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3710,(R (R (R Z7838 u44 44) u52 52) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z657,(R (R Z5060 u84 84) u96 96),Z657,Z657⟩,⟨Z1706,Z5657,Z1706,Z1706⟩,⟨Z2651,(R Z7263 u52 52),Z2651,Z2651⟩,Z4036⟩⟩,⟨⟨⟨Z164,Z4470,Z164,Z164⟩,⟨Z926,(R Z5215 u112 112),Z926,Z926⟩,⟨Z1914,(R (R Z5821 u112 112) u124 124),Z1914,Z1914⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7494,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4772,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5307 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z6876 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3500,(R (R Z7746 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z541,(R Z4935 u124 124),Z541,Z541⟩,⟨(R u90 Z1423 90),(R Z5568 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2449 u112 112),(R Z7080 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3786⟩,⟨⟨(R u7 Z713 7),(R Z5096 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z5699 u120 120),Z1753,Z1753⟩,⟨(R (R Z2715 u84 84) u120 120),Z7294,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R (R Z5121 u84 84) u96 96),Z770,Z770⟩,⟨Z1794,Z5739,Z1794,Z1794⟩,⟨(R u62 (R u54 Z2783 54) 62),(R (R Z7366 u44 44) u108 108),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z268,Z4540,Z268,Z268⟩,⟨Z1044,(R Z5242 u96 96),Z1044,Z1044⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5857 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3335,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4849,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5469,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6925,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3611,Z7798,Z3611,Z3611⟩⟩,⟨⟨Z593,Z4996,Z593,Z593⟩,⟨(R Z1579 u63 63),(R Z5611 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2551 121),Z7173,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4342 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z5153 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5771 u112 112) u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u54 Z2881 54),(R (R Z7419 u44 44) u108 108),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4654 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5266 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z6762 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3386,(R Z7671 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z472 90),(R Z4891 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1316 90),(R Z5496 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2240 u108 108),(R Z6982 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3649,Z7822,Z3649,Z3649⟩⟩,⟨⟨Z632,(R (R Z5040 u112 112) u124 124),Z632,Z632⟩,⟨(R u1 Z1666 1),(R (R Z5634 u96 96) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z7225 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4430 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z889 u26 26),(R (R (R Z5176 u84 84) u112 112) u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1870 u108 108),(R (R Z5800 u112 112) u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3020 57),(R (R Z7470 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4737,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5292 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2055,Z2055⟩,⟨Z3445,Z7712,Z3445,Z3445⟩⟩,⟨⟨Z518,(R (R Z4919 u84 84) u124 124),Z518,Z518⟩,⟨Z1375,(R Z5539 u120 120),Z1375,Z1375⟩,⟨(R Z2347 u125 125),Z7042,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3722,(R (R Z7845 u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5065 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1735,(R Z5669 u120 120),Z1735,Z1735⟩,⟨Z2657,Z7273,Z2657,Z2657⟩,Z4062⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4484,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z961,(R Z5219 u120 120),Z961,Z961⟩,⟨Z1923,(R Z5829 u120 120),Z1923,Z1923⟩,⟨(R u128 (R u127 Z3243 127) 128),(R (R Z7508 u44 44) u108 108),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4781 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5428 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z6883 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3517,(R (R Z7757 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z546,Z4962,Z546,Z546⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5574 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7124 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3829⟩,⟨⟨(R u7 Z720 7),(R (R Z5102 u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5708,Z1757,Z1757⟩,⟨Z2719,(R (R Z7303 u44 44) u108 108),Z2719,Z2719⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4218,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,(R Z5132 u84 84),Z778,Z778⟩,⟨Z1805,(R Z5745 u124 124),Z1805,Z1805⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7378,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z286,Z4570,Z286,Z286⟩,⟨Z1054,Z5252,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R (R Z5866 u120 120) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3351,(R (R Z7623 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),Z4855,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),Z5476,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z6933,Z2204,Z2204⟩,⟨Z3616,Z7802,Z3616,Z3616⟩⟩,⟨⟨(R Z597 u108 108),Z5012,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u127 Z1595 127),(R Z5617 u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u54 Z2579 54),Z7187,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4362 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z5158 u84 84) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,(R Z5777 u124 124),Z1850,Z1850⟩,⟨(R u57 Z2940 57),Z7437,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4663 u112 112) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5273,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R (R Z6789 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3413,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z479,(R (R Z4901 u120 120) u124 124),Z479,Z479⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5503 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3665,(R (R Z7827 u44 44) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z646,(R Z5045 u124 124),Z646,Z646⟩,⟨(R u65 Z1692 65),(R Z5639 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z7237,Z2642,Z2642⟩,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4442 u96 96) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z907 90),(R (R Z5185 u84 84) u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1894,(R Z5808 u120 120),Z1894,Z1894⟩,⟨(R u57 Z3033 57),(R (R Z7475 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4748 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5296 u112 112) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6858,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3458,(R (R Z7719 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z523,Z4926,Z523,Z523⟩,⟨Z1381,Z5547,Z1381,Z1381⟩,⟨Z2405,Z7059,Z2405,Z2405⟩,⟨Z3739,(R (R (R Z7851 u44 44) u52 52) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5070 u84 84) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1741,(R Z5684 u120 120),Z1741,Z1741⟩,⟨Z2661,(R (R Z7279 u44 44) u108 108),Z2661,Z2661⟩,Z4068⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4491,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z968 u84 84),Z5225,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R (R Z5835 u120 120) u124 124),Z1928,Z1928⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z7520 u52 52),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4819 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,(R Z5439 u96 96),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6895,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3524,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z557,Z4970,Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5581 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3837⟩,⟨⟨(R u71 Z733 71),(R Z5106 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,(R Z5714 u120 120),Z1761,Z1761⟩,⟨Z2758,Z7325,Z2758,Z2758⟩,(R Z4146 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28315 ok28315)
