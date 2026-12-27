import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954855489308098600) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1144006672785145896) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260804) (lf 131956428636256) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023651) (lf 7969714098252183502870) (lf 2023651) (lf 2023651))) (node (node (lf 756688309946753158) (lf 16644104312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 58827831877675) (lf 14227767340) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 675614714117668872) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 8560262117887677497380) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 981868287690752024) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 119858981978166) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144036915530023070) (lf 7674755336560062316552) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134356) (lf 123151745351708) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 954875284410613892) (lf 15033172040) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 109412288176133265261609034) (lf 8781415867995595816972) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359091))) (node (node (node (lf 1204359) (lf 128652189450284) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 136350717116456) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 9371999951612480929882) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 8781532967083465801750) (lf 17114783927) (lf 17114783927))) (node (node (lf 112159850864778) (lf 1117024658312331376) (lf 112159850864778) (lf 112159850864778)) (node (lf 59926672416805) (lf 1053965465221333036) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287234073) (lf 8560009900915381501960) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391773) (lf 8560226090190170095654) (lf 3391773) (lf 3391773))) (node (node (lf 83572884127876) (lf 954846690732048408) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 9150593966940080570422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709957996704) (lf 6272559594774731063308) (lf 123709957996704) (lf 123709957996704)) (lf 3457357)) (node (node (lf 119857170497674) (lf 17046683676) (lf 119857170497674) (lf 119857170497674)) (node (lf 40136939708425) (lf 1117021358502264904) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194605) (lf 693635709696950292) (lf 7584194605) (lf 7584194605)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 139647305891898) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 100059450884140) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 1044912087619141644) (lf 62128917192777) (lf 62128917192777)) (node (lf 25502367852) (lf 7969714100451206758426) (lf 25502367852) (lf 25502367852))) (node (node (lf 1695883) (lf 756688305114120216) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1008906378532044854) (lf 12819226791) (lf 12819226791)) (node (lf 12765696389844703002698) (lf 8560036922513145774088) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195179) (lf 8560289142783976652842) (lf 3195179) (lf 3195179))) (node (node (lf 6715326495144419672198) (lf 1116976278525493272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 1117009263874179130) (lf 17114325151) (lf 17114325151)) (node (lf 15168209060) (lf 7453160222693544607756) (lf 15168209060) (lf 15168209060)) (lf 3473755)) (node (node (lf 6375596059) (lf 11274649640) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745161) (lf 9150593979034708475980) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735727) (lf 7969714097152671875092) (lf 140203907735727) (lf 140203907735727)) (lf 819738704125280280))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 589868) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898653840) (lf 7231754255613330292744) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3187075) (lf 7969930276531855818784) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 1116976278525018136) (lf 3288604689) (lf 3288604689)) (node (lf 100067571941522) (lf 112162400469046) (lf 100067571941522) (lf 100067571941522)) (node (lf 12913153249393756454942) (lf 7231979435594699227144) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 8560181067388035842110) (lf 3522869) (lf 3522869))) (node (node (lf 5972893717) (lf 100060390408220) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 1144042956669141050) (lf 14161600707) (lf 14161600707)) (node (lf 62129453998121) (lf 7010483400919983849484) (lf 62129453998121) (lf 62129453998121)) (lf 3342697)) (node (node (lf 53328528793629) (lf 918826688061063208) (lf 53328528793629) (lf 53328528793629)) (node (lf 8634058124478226456714) (lf 1053958868151615572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13577312604388730732592) (lf 1071938082557001748) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1143997877564981272)))) (node (node (node (node (lf 155659) (lf 92368037265448) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 8633995053186144632872) (lf 11476983971) (lf 11476983971)) (node (lf 114362968211596) (lf 16643981414) (lf 114362968211596) (lf 114362968211596)) (node (lf 1859763) (lf 7674593214670058078230) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 17046683659) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 1117009263874179116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118761551708356) (lf 7969669054559328321544) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326223) (lf 909818389160394790) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 10201137176) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 131953610063926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332689952801) (lf 8781587002582412951560) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 8781623065464292442182) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 14227767324) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 16643981384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 7674728317161321299980) (lf 131407411962027) (lf 131407411962027)) (lf 3375481))) (node (node (node (lf 1597579) (lf 12214919222) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 9150566937645734903848) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264484952) (lf 7674755344256643710998) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647185) (lf 819738698689249304) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 131948912361516) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930389) (lf 738665108900970504) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 8560289140584953397286) (lf 3178785) (lf 3178785))) (node (node (lf 116558232961156) (lf 9371900836136794882072) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 1144014369366786102) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 15944730714125) (lf 1117015860944044060) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745223) (lf 8634031101774372962380) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574827) (lf 7453178241490100633620) (lf 69826572574827) (lf 69826572574827)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1138760) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 12214255660) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298454544) (lf 936857582399258694) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 14093884496544902529086) (lf 8191102050933888303130) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433759) (lf 756688307127386136) (lf 1433759) (lf 1433759)) (node (lf 26941055115281) (lf 1116992771199549494) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245066955) (lf 7305676339897124077576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 1071965570347876400) (lf 3440941) (lf 3440941))) (node (node (lf 819742003734659206) (lf 92362869375004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564833) (lf 16643981370) (lf 1564833) (lf 1564833)) (node (lf 57731273252903) (lf 6125012663782550487052) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 10805829787) (lf 1080956277062205480) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144046262788374702) (lf 7305649324896429572116) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 954846692946640920))) (node (node (node (lf 40133852209157) (lf 1117009265149542484) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402149) (lf 131948912115756) (lf 128104447402149) (lf 128104447402149)) (node (lf 6107586579) (lf 5534689829625983565832) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 7822239225953552613400) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8633995060882726027318) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 8560145008904202862600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309881) (lf 7674737355146901635140) (lf 3309881) (lf 3309881))) (node (node (lf 5972893705) (lf 981884780365135900) (lf 5972893705) (lf 5972893705)) (node (lf 8338874188302428700867) (lf 13690830920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960348811304) (lf 7969714092754625363980) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457387)) (node (node (lf 10805829785) (lf 1053934678895444008) (lf 10805829785) (lf 10805829785)) (node (lf 44535388921925) (lf 9150639019429028773972) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124957392) (lf 7969885233938512265236) (lf 132507124957392) (lf 132507124957392)) (lf 9328721948)))) (node (node (node (node (lf 548883) (lf 1080956277062172683) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 116559507521576) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 139653681234026) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7674611229068567592982) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 1144034160575987719) (lf 1400971) (lf 1400971)) (node (lf 128654538793098) (lf 835628) (lf 128654538793098) (lf 128654538793098)) (node (lf 118761551593620) (lf 6272586614173472079880) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277079) (lf 1071947978161651750) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 1053925882802536472) (lf 1220629) (lf 1220629)) (node (lf 450601) (lf 981884781170737206) (lf 450601) (lf 450601)) (node (lf 1585320401457250336) (lf 8560289124092278980616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 7969930299621600002122) (lf 3342663) (lf 3342663))) (node (node (lf 50031738740763) (lf 1117009263874179100) (lf 50031738740763) (lf 50031738740763)) (node (lf 113263053914246) (lf 1080987063388209224) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857656139946) (lf 8781695091172493295628) (lf 130857656139946) (lf 130857656139946)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 1053942377691824182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 1053934678895804456) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714439) (lf 1144050653250650214) (lf 16040714439) (lf 16040714439)) (node (lf 16712122584) (lf 6051252716781923729434) (lf 16712122584) (lf 16712122584))) (node (node (lf 81605370723245044590002182) (lf 83569729044504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1144042956669141036) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007636) (lf 6272640657369000624136) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326241) (lf 1044928579018031146) (lf 3326241) (lf 3326241))) (node (node (lf 10256524826167014998022) (lf 128653061865496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732696719070832541726) (lf 9150666024534118629430) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15772442819) (lf 8191020978444014092300) (lf 15772442819) (lf 15772442819)) (lf 3424597)) (node (node (lf 1279039888305586188) (lf 1117024657037197340) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729796874309) (lf 13691043916) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 6125039689778361270292) (lf 69826438324303) (lf 69826438324303)) (lf 9060286475))) (node (node (node (lf 13221666949) (lf 123154631229512) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1080963973643681836) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353741) (lf 1071971068778758224) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204310388927) (lf 8560262112390119358490) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187857) (lf 9371702677753190219800) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 981884780365283382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122060489244874) (lf 882780298319101960) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211569) (lf 1044957166320730160) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768329) (lf 1116985074618007580) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 1117012562409111610) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 7231817308207136849932) (lf 66528037642343) (lf 66528037642343)) (lf 3440993)) (node (node (lf 10671579287) (lf 819747495990444072) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 123159530176596) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144045712696787118) (lf 8781397857995132813332) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 83571944243224))) (node (node (node (lf 79791760605869319544422404) (lf 15033524320) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127554691580068) (lf 13690830892) (lf 127554691580068) (lf 127554691580068)) (node (lf 14698569923) (lf 6272559592575707807752) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913))) (node (node (lf 14027071633) (lf 819738701910687768) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 116560447045686) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202833862815) (lf 7969876220142187741192) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440955) (lf 7969930296323065118788) (lf 3440955) (lf 3440955))) (node (node (lf 88520954929289) (lf 1144014369366392860) (lf 88520954929289) (lf 88520954929289)) (node (lf 11953832472922519257092) (lf 1053954470104891464) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145129) (lf 7969732107153134878732) (lf 16175145129) (lf 16175145129)) (lf 3285391)) (node (node (lf 123705863905425) (lf 918826688061177896) (lf 123705863905425) (lf 123705863905425)) (node (lf 12249124497688531386436) (lf 9372062998708729348180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 8191327227616722354196) (lf 974947) (lf 974947)) (lf 128652189450268)))) (node (node (node (node (lf 1138821) (lf 1144006673658003496) (lf 1138821) (lf 1138821)) (node (lf 11342749859) (lf 123156577386536) (lf 11342749859) (lf 11342749859)) (node (lf 7449731147) (lf 9371954915616207143002) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 7969849206241004863510) (lf 8523800631) (lf 8523800631))) (node (node (lf 80999653353768227677749252) (lf 1117015862219309152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 17046683692) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426865737) (lf 720650710391455752) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 7674728331454972461094) (lf 3244315) (lf 3244315))) (node (node (lf 5704491029) (lf 8855355973274968883224) (lf 5704491029) (lf 5704491029)) (node (lf 991273) (lf 9371927874227233570870) (lf 991273) (lf 991273)) (node (lf 123710025113761) (lf 5682263784414951669772) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 8781695128555888640080) (lf 3195211) (lf 3195211))) (node (node (lf 120407194820755) (lf 835612) (lf 120407194820755) (lf 120407194820755)) (node (lf 113263053914246) (lf 131948912361544) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584194667) (lf 7969669061156398088212) (lf 7584194667) (lf 7584194667)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1105978) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 8855491090059883266088) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62128917192783) (lf 9372063014101892137072) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007723) (lf 7010483408616565243930) (lf 1007723) (lf 1007723))) (node (node (lf 1433745) (lf 1143997876691763224) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 100060390441014) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454554264) (lf 7453232278088559411208) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 8781541985277836836906) (lf 3260711) (lf 3260711))) (node (node (lf 87421443301523) (lf 8855419023669752184856) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292335) (lf 981896874993221690) (lf 12819292335) (lf 12819292335)) (node (lf 15235326117) (lf 6051207673089068548108) (lf 15235326117) (lf 15235326117)) (lf 3277145)) (node (node (lf 4228128799) (lf 92362869407784) (lf 4228128799) (lf 4228128799)) (node (lf 57729259970569) (lf 8855419052257054507084) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735787) (lf 7231844334202947633172) (lf 140203907735787) (lf 140203907735787)) (lf 756688309341978648))) (node (node (node (lf 188423) (lf 136348770959432) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 128649974464556) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898670284) (lf 5903588682303826657288) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140204243271870) (lf 8560172043696106668064) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5435957261) (lf 10200907800) (lf 5435957261) (lf 5435957261)) (node (lf 483379) (lf 1080963973643829302) (lf 483379) (lf 483379)) (node (lf 999919527894007962) (lf 972852292208689160) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326257) (lf 7674728344649111994430) (lf 3326257) (lf 3326257))) (node (node (lf 48929945346057) (lf 360476) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 131948912361530) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 6051252709085342334988) (lf 66527500754985) (lf 66527500754985)) (lf 3457383)) (node (node (lf 14966579351) (lf 819747498003709992) (lf 14966579351) (lf 14966579351)) (node (lf 129207314800843) (lf 136353669906516) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 8781415872393642328084) (lf 62129856716849) (lf 62129856716849)) (lf 1080947482781679640))) (node (node (node (lf 6198790635083801870468) (lf 15704612970) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 1053954470104891436) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 5903633718300100444168) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 972867685371478052) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 9371765728147973521432) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 8634031089679745056822) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 7969885227341442498568) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 8781623064364780814404) (lf 3244351) (lf 3244351))) (node (node (lf 119307817394325) (lf 128649974464540) (lf 119307817394325) (lf 119307817394325)) (node (lf 14295867589) (lf 1008922871206674504) (lf 14295867589) (lf 14295867589)) (node (lf 1925227) (lf 7010528436916257636364) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 1335331) (lf 92365822427176) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 136354072559706) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 5903651740395191353366) (lf 1007667) (lf 1007667)) (lf 819747500218302504))))) (node (node (node (node (node (lf 155653) (lf 11275395112) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 112161460944936) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 136354475212896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 6272631657866327261206) (lf 2023635) (lf 2023635))) (node (node (lf 1138699) (lf 16643981323) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 1008922871206674476) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530389) (lf 7231799291609604079624) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 765703199339659302) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 1053925882802421784) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 123157516910646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8781587036667273412678) (lf 3195205) (lf 3195205))) (node (node (lf 972861642219094152) (lf 6845693980) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 835656) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609002) (lf 936825693676109836) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473779))) (node (node (node (lf 1335431) (lf 131950724382764) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448519) (lf 9150666044325327929434) (lf 14027448519) (lf 14027448519)) (node (lf 139654621749430) (lf 7674737329858134196246) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 112159649513604) (lf 1144050654123114616) (lf 112159649513604) (lf 112159649513604)) (node (lf 11068532857727317475340) (lf 1080987063388209196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769369) (lf 8781370829800298774536) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440925) (lf 8781587019075087368230) (lf 3440925) (lf 3440925))) (node (node (lf 954846693886673028) (lf 8634031073187070640152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 9371954895824997842998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976446263456) (lf 666609713886167052) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490125)) (node (node (lf 981871590588432522) (lf 1117012562409111580) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933703852103) (lf 1144042956669141064) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 7010456383720266088468) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 112159514787912) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 100060390408236) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 909808496844292116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089087) (lf 6272631660065350516762) (lf 2089087) (lf 2089087))) (node (node (lf 1302663) (lf 7527028270378879615000) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 100062403706934) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002650) (lf 8781397851398063046664) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244331) (lf 891820483057057840) (lf 3244331) (lf 3244331))) (node (node (lf 711652314142883974) (lf 1143997876692369432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551833775) (lf 1144030862041055290) (lf 140200551833775) (lf 140200551833775)) (node (lf 15570862244) (lf 7674521151578461880332) (lf 15570862244) (lf 15570862244)) (lf 3490139)) (node (node (lf 4228112407) (lf 1008898681950535720) (lf 4228112407) (lf 4228112407)) (node (lf 99135754527527676485861384) (lf 9371954907919625748556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773485263) (lf 8781370836397368541204) (lf 140203773485263) (lf 140203773485263)) (lf 83572212318232))) (node (node (node (lf 1368199) (lf 1144026464867303500) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 123151745351724) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 8560226086891635212320) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 819738698957897752) (lf 5436088337) (lf 5436088337)) (node (lf 417813) (lf 8043699250522946633782) (lf 417813) (lf 417813)) (node (lf 105785658228184424664121374) (lf 7305766411889671651336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178809) (lf 8560226103384309628990) (lf 3178809) (lf 3178809))) (node (node (lf 2214797321) (lf 918834384642424860) (lf 2214797321) (lf 2214797321)) (node (lf 15235342531) (lf 1117024657037197370) (lf 15235342531) (lf 15235342531)) (node (lf 66527500509225) (lf 7231844329804901122060) (lf 66527500509225) (lf 66527500509225)) (lf 3359083)) (node (node (lf 53328528777241) (lf 11274764328) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058123378647646346) (lf 1080980466318491732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192074449) (lf 7453367392674450538516) (lf 132507192074449) (lf 132507192074449)) (lf 92368305192988)))) (node (node (node (node (lf 286731) (lf 92368305700904) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 8855355982071061905448) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 17046683750) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 17046790270) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 1144030862041055276) (lf 129204361715875) (lf 129204361715875)) (node (lf 118761551708308) (lf 8191029983444245594120) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227925) (lf 972868784883105830) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 981868287690866712) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 136351656640566) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287299617) (lf 8191327221019652587528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 8560289158177139441734) (lf 3227975) (lf 3227975))) (node (node (lf 32437673631771) (lf 116555078336540) (lf 32437673631771) (lf 32437673631771)) (node (lf 12027736542807803314182) (lf 17046683720) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407411765419) (lf 7969876222341210996748) (lf 131407411765419) (lf 131407411765419)) (lf 3408249))) (node (node (node (lf 1335443) (lf 12214951990) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1008898682353614888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 1080992560946430054) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456473) (lf 7969930271034297679894) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 385055) (lf 83566776254488) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 136347495743532) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493337) (lf 7969732104954111623176) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244321) (lf 8781650069469870669862) (lf 3244321) (lf 3244321))) (node (node (lf 116558434312324) (lf 119856968712216) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638576148511) (lf 8855491097756464660534) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925347) (lf 7453151215494289850380) (lf 1925347) (lf 1925347)) (lf 3342673)) (node (node (lf 18143888187405) (lf 1144037459110920220) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 8855392030659290234956) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574823) (lf 7969687075554907602964) (lf 69826572574823) (lf 69826572574823)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 119856096297032) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 981884780365135916) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573325) (lf 972886379418288198) (lf 123709085573325) (lf 123709085573325)) (node (lf 14093884496544902398014) (lf 7010528444612839030810) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695903) (lf 8633832914803465977880) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 918834384642572342) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245066907) (lf 7453250292487068925960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 1071971067906097200) (lf 3457325) (lf 3457325))) (node (node (lf 1253401) (lf 92363808899100) (lf 1253401) (lf 1253401)) (node (lf 1556640) (lf 17046683706) (lf 1556640) (lf 1556640)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (lf 3342687)) (node (node (lf 10805829783) (lf 1116985074618040360) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 7674584206371291693076) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 10201653272))) (node (node (node (lf 79790579942186610048679940) (lf 14630838362) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 136347495497772) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 8191102056431446442020) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 100065759117336) (lf 14026940557) (lf 14026940557)) (node (lf 4228309031) (lf 8855355989767643299894) (lf 4228309031) (lf 4228309031)) (node (lf 140202833862875) (lf 7305793433487435923464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326265) (lf 7969885260326791331908) (lf 3326265) (lf 3326265))) (node (node (lf 88520954929301) (lf 100062403674140) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 981896874993221704) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 8560009903114404757516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3506539)) (node (node (lf 123705863954585) (lf 1080956277062320168) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388921869) (lf 9371999948313946046548) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186128) (lf 7674755343157132083220) (lf 16175186128) (lf 16175186128)) (lf 116557292929052)))) (node (node (node (node (lf 548899) (lf 1080956278874701864) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 9150539916047970631720) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 972859988790083606) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 1144034161448697946) (lf 1663115) (lf 1663115)) (node (lf 128654337392778) (lf 15704342572) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777753) (lf 8781343808202534502408) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7674701309857208188966) (lf 3293463) (lf 3293463))) (node (node (lf 1946361877) (lf 1080947480969412632) (lf 1946361877) (lf 1946361877)) (node (lf 450585) (lf 8634058111277509328950) (lf 450585) (lf 450585)) (node (lf 1585320401054597152) (lf 8781650052977196253192) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457353) (lf 8560262142076933308496) (lf 3457353) (lf 3457353))) (node (node (lf 85231410240267290920763402) (lf 1144030862041055260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 113263053914246) (lf 1117015860944044104) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857655943338) (lf 5682272796012252938260) (lf 130857655943338) (lf 130857655943338)) (lf 3506553))) (node (node (node (lf 1089541) (lf 1116992772206690358) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1080956277062680616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040845519) (lf 9150666053121420951658) (lf 16040845519) (lf 16040845519)) (node (lf 136905708339416) (lf 6125039693076896153626) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1187979) (lf 1053925882802176024) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1117024657037197356) (lf 4228243499) (lf 4228243499)) (node (lf 123159866671256) (lf 747672308155727880) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162407) (lf 1071950177184907306) (lf 3162407) (lf 3162407))) (node (node (lf 10256632912558071889926) (lf 131951596797976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11732696719070832476190) (lf 9372026953419035902006) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442787) (lf 8559955859918876213260) (lf 15772442787) (lf 15772442787)) (lf 3473749)) (node (node (lf 1302559) (lf 1144046255204073500) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 131955086458956) (lf 44535120437257) (lf 44535120437257)) (node (lf 110620845065368920025317422) (lf 6272613642368306118676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136348770959367))) (node (node (node (lf 13221798021) (lf 9060532296) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 1116992771199516716) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 1044953869060997208) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310257855) (lf 6125057710773940551712) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1140957193) (lf 819738698689380376) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 1008906378532159542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122060489244826) (lf 891787497708060680) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244337) (lf 1071978764487606320) (lf 3244337) (lf 3244337))) (node (node (lf 2214797335) (lf 100059182366748) (lf 2214797335) (lf 2214797335)) (node (lf 5033746499) (lf 1144034160575987770) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243913) (lf 7305604284502109274124) (lf 62129454243913) (lf 62129454243913)) (lf 3490145)) (node (node (lf 12819095707) (lf 7527091329569755938856) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 14227914836) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 765693303735009300) (lf 1974385) (lf 1974385)) (lf 83572212678680))) (node (node (node (lf 79791760605869320014209030) (lf 1106022) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 981896874993221676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698569875) (lf 666607514862911496) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 8560054952304818077732) (lf 3260681) (lf 3260681))) (node (node (lf 936836693155217544) (lf 8633895965198249279512) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 34638307581975) (lf 8043735279319965663286) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612367) (lf 8191237149027105013768) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723))) (node (node (lf 119307817394327) (lf 4832313372) (lf 119307817394327) (lf 119307817394327)) (node (lf 117111747289283) (lf 1080976068271767624) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016041) (lf 8560027917512914272268) (lf 16712016041) (lf 16712016041)) (lf 3309935)) (node (node (lf 15100813465) (lf 11274879016) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386380) (lf 123159932829786) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 8560262109091584475156) (lf 974931) (lf 974931)) (lf 136348770959388)))) (node (node (node (node (lf 1204357) (lf 9328721964) (lf 1204357) (lf 1204357)) (node (lf 11342749829) (lf 11275124776) (lf 11342749829) (lf 11342749829)) (node (lf 6375989319) (lf 1144034160576086106) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647))) (node (node (lf 112709673787525) (lf 136348770959462) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 1053962166686400556) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972287513) (lf 7305631303900850290696) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083))) (node (node (lf 83418980732527781374738436) (lf 9150503878454858579992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 991257) (lf 1008906378935009334) (lf 991257) (lf 991257)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244363) (lf 8560289168072744091736) (lf 3244363) (lf 3244363))) (node (node (lf 86871821664394) (lf 15704342556) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120453701) (lf 136347495743560) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 6051225691885624573972) (lf 7315742797) (lf 7315742797)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 1138746) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 9150638995239772962856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 972852294557827080) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 7231844337501482516506) (lf 1007707) (lf 1007707))) (node (node (lf 1695889) (lf 756688303235072024) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 954863182198292534) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 8781587021274110623786) (lf 3309863) (lf 3309863))) (node (node (lf 100615582834835) (lf 9150566928849641881624) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292319) (lf 1053954470104891450) (lf 12819292319) (lf 12819292319)) (node (lf 15637979301) (lf 6272568601973985820684) (lf 15637979301) (lf 15637979301)) (lf 3359067)) (node (node (lf 6375612447) (lf 92363808931880) (lf 6375612447) (lf 6375612447)) (node (lf 57730333810761) (lf 9150566957436944203852) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192090831) (lf 7305631310497920057364) (lf 132507192090831) (lf 132507192090831)) (lf 756688309610414104))) (node (node (node (lf 319495) (lf 13691347020) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 136347495383084) (lf 7046766629) (lf 7046766629)) (node (lf 1008921229322190992) (lf 6051162634893771505672) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204243140798) (lf 7674737335355692335136) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214731785) (lf 981868287690637336) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1116992771199664182) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 999873890375565320) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7969876249829001691198) (lf 3391797) (lf 3391797))) (node (node (lf 5972893719) (lf 136347495268380) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 136347495743546) (lf 14161584323) (lf 14161584323)) (node (lf 57731273269289) (lf 6125039685380314759180) (lf 57731273269289) (lf 57731273269289)) (lf 3178857)) (node (node (lf 14966841503) (lf 8633895973994342301736) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 139652204838996) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454063665) (lf 891794094777827348) (lf 62129454063665) (lf 62129454063665)) (lf 1116976279532273688))) (node (node (node (lf 684626317392527492) (lf 16107233392) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32438747504683) (lf 1080976068271767596) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522515988) (lf 6051207670890045292552) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 999889283538354212) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 83567716024344) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 8855392018564662329398) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621479582) (lf 8191246156226359771144) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277119) (lf 8560289157077627813956) (lf 3277119) (lf 3277119))) (node (node (lf 119307280490633) (lf 136347495383068) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289221) (lf 1053958868151468104) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930564976683) (lf 7453250294686092181516) (lf 59930564976683) (lf 59930564976683)) (lf 3457393)) (node (node (lf 2617548835) (lf 1053934678895558696) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 139652607492186) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 6272586621870053474326) (lf 811091) (lf 811091)) (lf 92368305340456))))) (node (node (node (node (node (lf 286725) (lf 981877087072370728) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8265060171711282511912) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260748) (lf 139653010145376) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023603) (lf 738672805482364950) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 16644137080) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1053958868151468076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 7305586267904576503816) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 7010528451209908797478) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 1116976278525132824) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 12214648886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690018385) (lf 8191291192222633558024) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 8191327255104513048646) (lf 3227973) (lf 3227973))) (node (node (lf 972865490711134344) (lf 139646433034268) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 56630151028807) (lf 15704342600) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261412394) (lf 972854491231944716) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506547))) (node (node (node (lf 1204363) (lf 136348770959404) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 981877084589342760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 9372063002007264231514) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8191246163922941165590) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 756688302966538264) (lf 253969) (lf 253969)) (node (lf 11068532859376786243596) (lf 1117015860944044076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426767385) (lf 6125057697579801018376) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 8191327237512327004198) (lf 3490077) (lf 3490077))) (node (node (lf 116558434312338) (lf 8855392002071987912728) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957843482) (lf 1053942375477198902) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709555343520) (lf 7010429357724455305228) (lf 123709555343520) (lf 123709555343520)) (lf 3178833)) (node (node (lf 18143888236565) (lf 123152148201500) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874311) (lf 1117024657037197384) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 116557561364552) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 918834384642424876) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901283135817486237712) (lf 972858891627593748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438225983) (lf 738675004505620506) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433735) (lf 7822176175558769311768) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1053942375476838454) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844702937114) (lf 765686706665242632) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309867) (lf 936856480001851440) (lf 3309867) (lf 3309867))) (node (node (lf 819738705199775878) (lf 9150666008041444212760) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200551833759) (lf 15033172026) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029942616135) (lf 8559964867118130970636) (lf 61029942616135) (lf 61029942616135)) (lf 3162463)) (node (node (lf 6375596055) (lf 92365822197800) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 1117004865827815500) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 6272631656766815633428) (lf 140203773485231) (lf 140203773485231)) (lf 83571943997464))) (node (node (node (lf 1630343) (lf 14228217940) (lf 1630343) (lf 1630343)) (node (lf 7046766601) (lf 6845693996) (lf 7046766601) (lf 7046766601)) (node (lf 6107603027) (lf 7674476113383164837896) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 747687701318516772) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 819738699897421848) (lf 5436219409) (lf 5436219409)) (node (lf 303125) (lf 8265060179407863906358) (lf 303125) (lf 303125)) (node (lf 12913288357932668928030) (lf 7674701293364533772296) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227961) (lf 8191327250706466537534) (lf 3227961) (lf 3227961))) (node (node (lf 48930482233353) (lf 954863182198259740) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 1144046255204073530) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605860044872) (lf 7305631306099873546252) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391851)) (node (node (lf 10625473221738958618640) (lf 1008898681950650408) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8634058124478159274122) (lf 1144030862041202772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124957392) (lf 7674728321559367811092) (lf 132507124957392) (lf 132507124957392)) (lf 9328492572)))) (node (node (node (node (lf 548875) (lf 1053934681110429736) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 9150503887250951602216) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 131957099724906) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 765694403246637078) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1155211) (lf 119856096395354) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 14630469676) (lf 95668988559498) (lf 95668988559498)) (node (lf 972894631594852500) (lf 8781325793804024987656) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162391) (lf 999890383049981990) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 1008889885857742872) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 139650191573046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457315920) (lf 8560262102494514708488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 8781650087062056714310) (lf 3260743) (lf 3260743))) (node (node (lf 32437539397651) (lf 1053958868151468060) (lf 32437539397651) (lf 32437539397651)) (node (lf 12027736546106405347334) (lf 1080983764853276744) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129207851638955) (lf 7969930265536739541004) (lf 129207851638955) (lf 129207851638955)) (lf 3424633))) (node (node (node (lf 1597587) (lf 981884783653765174) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 8634085125178692206632) (lf 96218610196643) (lf 96218610196643)) (node (lf 16040714443) (lf 1117021358502264934) (lf 16040714443) (lf 16040714443)) (node (lf 136905708339416) (lf 8191291199919214952470) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 647199) (lf 83567715778584) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1080992560946429996) (lf 4228259887) (lf 4228259887)) (node (lf 136903762026649) (lf 8191093033839028895752) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277089) (lf 8781695105466144456742) (lf 3277089) (lf 3277089))) (node (node (lf 30238650343447) (lf 123155503644696) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705591) (lf 9150639002936354357302) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7674512144379207122956) (lf 1859779) (lf 1859779)) (lf 3375445)) (node (node (lf 1279039888305635348) (lf 136347495743516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729259986953) (lf 9371900864724097204300) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 8781343814799604269076) (lf 69826572574799) (lf 69826572574799)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 123151745351687) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 100062403674156) (lf 2751782921) (lf 2751782921)) (node (lf 132505178595533) (lf 972891876976427088) (lf 132505178595533) (lf 132505178595533)) (node (lf 14093884496544365527102) (lf 1071941381091885082) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695919) (lf 8855193843688383250456) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 954863182198407222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 8191120055436793167880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 999917870841004080) (lf 3522861) (lf 3522861))) (node (node (lf 13745439023113) (lf 92365822165020) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1053962166686400570) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 693631311650439180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375457)) (node (node (lf 12819112095) (lf 1144006672784916520) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 9372062994310682837068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762365821102) (lf 7969732111551181389844) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 10201686040))) (node (node (node (lf 79791760533807327459983364) (lf 14630871130) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 139646433034284) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916739) (lf 5903624711100845686792) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 10805715081) (lf 8043600154838469885976) (lf 10805715081) (lf 10805715081)) (node (lf 4228309015) (lf 9150503894947532996662) (lf 4228309015) (lf 4228309015)) (node (lf 123710025195679) (lf 7453367386077380771848) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))) (node (node (lf 84122774184073) (lf 1080963973643681820) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 1008918473160097864) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605859799080) (lf 6272631652368769122316) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3539307)) (node (node (lf 15100813471) (lf 1116985074618155048) (lf 15100813471) (lf 15100813471)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175136976) (lf 7969903248337021779988) (lf 16175136976) (lf 16175136976)) (lf 1105948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116985075625295912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9371900844932887904296) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 139654083887216) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1071939182068629526) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 123154631278688) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 16107044908) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 6051252706886319079432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 7969849215037097885734) (lf 3326231) (lf 3326231))) (node (node (lf 46731190542357) (lf 112160387203096) (lf 46731190542357) (lf 46731190542357)) (node (lf 991287) (lf 8855419040162426601526) (lf 991287) (lf 991287)) (node (lf 123710025179345) (lf 8781695088973470040072) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490121) (lf 8560289163674697580624) (lf 3490121) (lf 3490121))) (node (node (lf 85232590831888008332066826) (lf 14630469660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356253318) (lf 1144037459110920264) (lf 13356253318) (lf 13356253318)) (node (lf 129207784521898) (lf 5903633724897170210836) (lf 129207784521898) (lf 129207784521898)) (lf 3187075))) (node (node (node (lf 872488965) (lf 9328721978) (lf 872488965) (lf 872488965)) (node (lf 783718705347707014) (lf 1116985074618515496) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8781650092566125297862) (lf 9372026982006338224234) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712007896) (lf 6272613645666841002010) (lf 16712007896) (lf 16712007896))) (node (node (lf 1187975) (lf 1080947480969052184) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1144046255204073516) (lf 4228243495) (lf 4228243495)) (node (lf 136354006204568) (lf 7231871349203642138632) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211559) (lf 8781505956480817807402) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856673923078) (lf 136349643374616) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11732696719070564040734) (lf 589882) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15638225093) (lf 8781316788803793485836) (lf 15638225093) (lf 15638225093)) (lf 3490133)) (node (node (lf 2214846491) (lf 1144050653250650140) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745221) (lf 136353133035596) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361578709332299202606) (lf 720657307461222420) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 83571943637016))) (node (node (node (lf 7231862348606289805445) (lf 9328967752) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1144014369366392876) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178579089) (lf 5460866824533992112136) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773386943) (lf 738678303040503840) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214731789) (lf 918817891967926296) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 100062403821622) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 909801896485978120) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260721) (lf 1071984262045827120) (lf 3260721) (lf 3260721))) (node (node (lf 48930482233367) (lf 112155286667292) (lf 48930482233367) (lf 48930482233367)) (node (lf 5570617411) (lf 1080987063388209210) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243881) (lf 7453178237092054122508) (lf 62129454243881) (lf 62129454243881)) (lf 3514795)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 128657088397396) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913489) (lf 7674611227969055965204) (lf 62129856913489) (lf 62129856913489)) (lf 1053925885017407512))) (node (node (node (lf 84122371432581) (lf 835595) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554691580040) (lf 1008918473160097836) (lf 127554691580040) (lf 127554691580040)) (node (lf 981901281160872082) (lf 7674512142180183867400) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 8781415881189735350308) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 8855256894083166552088) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 8265096208204882935862) (lf 65425170161703) (lf 65425170161703)) (node (lf 140202699612319) (lf 8560172030501967134728) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506491) (lf 8191327254005001420868) (lf 3506491) (lf 3506491))) (node (node (lf 119307280507017) (lf 116553870163996) (lf 119307280507017) (lf 119307280507017)) (node (lf 13758931139) (lf 1117004865827602504) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803241) (lf 8781388846397831544844) (lf 136905372803241) (lf 136905372803241)) (lf 3342703)) (node (node (lf 15100813457) (lf 981877083783888936) (lf 15100813457) (lf 15100813457)) (node (lf 12249124496039062568972) (lf 14630568026) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 8781623037976501747732) (lf 974899) (lf 974899)) (lf 139647305891868)))) (node (node (node (node (lf 1335429) (lf 116557561364524) (lf 1335429) (lf 1335429)) (node (lf 92370051022980) (lf 128654135607336) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449731143) (lf 8855491117547673960538) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 7453367393773962166294) (lf 17114800375) (lf 17114800375))) (node (node (lf 79174300680324) (lf 1080992562758418538) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926403964965) (lf 1117012562409111596) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426865689) (lf 7674566185375712411656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 8191246172719034187814) (lf 3293467) (lf 3293467))) (node (node (lf 117108257235091) (lf 9371864807339775852568) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405189058061467672) (lf 8634085132875273601078) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123709958062288) (lf 6051198665889813790732) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342667) (lf 8781695136252470034526) (lf 3342667) (lf 3342667))) (node (node (lf 981871590588432522) (lf 16107044892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 139646433280072) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 6125012668180596998164) (lf 7315742765) (lf 7315742765)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 128652189450298) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 9371999924124690235432) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 666609718919331852) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007675) (lf 7305631313796454940698) (lf 1007675) (lf 1007675))) (node (node (lf 1302667) (lf 6715371531134182948888) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 12214288438) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 7969741112153366380552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 8191327239711350259754) (lf 3326247) (lf 3326247))) (node (node (lf 100615985504407) (lf 8855446045267516456984) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 14227767354) (lf 17114325175) (lf 17114325175)) (node (lf 15571108036) (lf 675616913140924428) (lf 15571108036) (lf 15571108036)) (lf 3391835)) (node (node (lf 2080595991) (lf 918826688060948520) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 8634085144969901506636) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090799) (lf 7453205263087864905748) (lf 132507192090799) (lf 132507192090799)) (lf 83571943768088))) (node (node (node (lf 581639) (lf 1053954472319729740) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 112155286896684) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080978823360118928) (lf 6272523563778688778248) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203706269886) (lf 8560181050895361425440) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3288473609) (lf 1053925882802307096) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1144014369366540342) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 1044909887320358920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 7674737351848366751806) (lf 3424565) (lf 3424565))) (node (node (lf 2214797333) (lf 139646432804892) (lf 2214797333) (lf 2214797333)) (node (lf 15235326147) (lf 1080992560946430010) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642313) (lf 6272613637970259607564) (lf 66528037642313) (lf 66528037642313)) (lf 3228009)) (node (node (lf 8191210140627843104918) (lf 9150404808059149271080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8043708269824413548682) (lf 9150593983432754987092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992464) (lf 936830091722620948) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1116976279800709144))) (node (node (node (lf 756683911430455428) (lf 16107266160) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827026571307) (lf 1117004865827602476) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531270608053633044) (lf 6124994647185017716744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 1044925280483147812) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 954846689523875864) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 9371954918371161129118) (lf 8560181037701221892104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 7969930297422576746566) (lf 3309887) (lf 3309887))) (node (node (lf 119307817394313) (lf 139646432919580) (lf 119307817394313) (lf 119307817394313)) (node (lf 13758931077) (lf 1144030862041055304) (lf 13758931077) (lf 13758931077)) (node (lf 61030076801067) (lf 7969759128750899150860) (lf 61030076801067) (lf 61030076801067)) (lf 3482023)) (node (node (lf 2885984291) (lf 1080956277062434856) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 15033221216) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 8191048005539336503318) (lf 679987) (lf 679987)) (lf 92368037019688))))) (node (node (node (node (node (lf 548869) (lf 1008898684836642856) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 918826689806041128) (lf 15235063971) (lf 15235063971)) (node (lf 112713499443340) (lf 16107044966) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 7969732112650693017622) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 17046757502) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1080980466318344236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 7674521149379438624776) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 8781415882289246978086) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 918817891968155672) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 128655075131446) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018337) (lf 8560226073697495678984) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 8560262136579375169606) (lf 3162439) (lf 3162439))) (node (node (lf 972865490711117960) (lf 13690830876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12027628456416746422278) (lf 16107044936) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411962059) (lf 1044912086343614476) (lf 131407411962059) (lf 131407411962059)) (lf 3252619))) (node (node (node (lf 1335435) (lf 139647305891884) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8634058103580927934504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040730831) (lf 1144037459110969440) (lf 16040730831) (lf 16040730831)) (node (lf 8121032793) (lf 8781541974282720559126) (lf 8121032793) (lf 8121032793))) (node (node (lf 385041) (lf 83565836730392) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 128649974825004) (lf 1433647) (lf 1433647)) (node (lf 12691792317210304249880) (lf 6272631650169745866760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522845) (lf 8560262118987189125158) (lf 3522845) (lf 3522845))) (node (node (lf 954846693886673028) (lf 9150539907251877609496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 1080963973644075062) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 18143888236557) (lf 1053965465221333020) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 1144046255204073544) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 7305604288900155785236) (lf 62129856929895) (lf 62129856929895)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 1105992) (lf 13221568645) (lf 13221568645)) (node (lf 3288670247) (lf 954863182198259756) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461298487312) (lf 936839990213214246) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 14093884496544902529118) (lf 6272640667264605274138) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695879) (lf 92369177608216) (lf 1695879) (lf 1695879)) (node (lf 1071961176664260774) (lf 1080963973643714614) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12765696388194831515674) (lf 7010528434717234380808) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375405) (lf 936857579513495600) (lf 3375405) (lf 3375405))) (node (node (lf 819742003801809030) (lf 9372062965723380514840) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1144019320927797406) (lf 835642) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61029942616103) (lf 6051225687487578062860) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 6375858207) (lf 1053934678895329320) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 8855491109851092566092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788374734) (lf 738671705970737172) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 918817896196046872))) (node (node (node (lf 1122313) (lf 116557561512020) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 128649974579244) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107586627) (lf 8781280757807751200776) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 7527091320773662916632) (lf 9731940489) (lf 9731940489)) (node (lf 169328146415636) (lf 918834386387435574) (lf 169328146415636) (lf 169328146415636)) (node (lf 12913288357382577569822) (lf 7969849198544423469064) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277113) (lf 8560262132181328658494) (lf 3277113) (lf 3277113))) (node (node (lf 5972959257) (lf 12214255644) (lf 5972959257) (lf 5972959257)) (node (lf 15235375299) (lf 1144050653250650170) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044840) (lf 7453205258689818394636) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3441003)) (node (node (lf 10625756950164884619280) (lf 92365822312488) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1679437) (lf 8855491114249139077204) (lf 1679437) (lf 1679437)) (node (lf 16175186152) (lf 7969876226739257507860) (lf 16175186152) (lf 16175186152)) (lf 9328607260)))) (node (node (node (node (lf 286739) (lf 1080956277062172679) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 9371864816135868874792) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 136355146301546) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7010528442413815775254) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1117012563684425818) (lf 1269899) (lf 1269899)) (node (lf 1053937981793255562) (lf 15033172012) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112082825364) (lf 5903651732698609958920) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227927) (lf 1044926379994775590) (lf 3227927) (lf 3227927))) (node (node (lf 7748434236364146507923) (lf 83569729404952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315872) (lf 8781623031379431981064) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 8781695123058330501190) (lf 3293511) (lf 3293511))) (node (node (lf 50031738724379) (lf 1080980466318344220) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736546106338197510) (lf 123152148201544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857656139978) (lf 8560262104693537964044) (lf 130857656139978) (lf 130857656139978)) (lf 3449251))) (node (node (node (lf 1597603) (lf 100064618659894) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 8855446054063609479208) (lf 100616656707747) (lf 100616656707747)) (node (lf 14966972615) (lf 1117024657037197414) (lf 14966972615) (lf 14966972615)) (node (lf 16712122600) (lf 8781587010278994346006) (lf 16712122600) (lf 16712122600))) (node (node (lf 647215) (lf 10200776728) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1117021358502264876) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930329) (lf 8560027915313891016712) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293473) (lf 972870983906361386) (lf 3293473) (lf 3293473))) (node (node (lf 84022336846697872777953286) (lf 10201382936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 9371999931821271629878) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859747) (lf 7969660049559096819724) (lf 1859747) (lf 1859747)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 139646433280028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933703852101) (lf 123158993305676) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 6051252713483388846100) (lf 69826438324327) (lf 69826438324327)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 123151745351691) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1053942375476805676) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353743) (lf 1044949471014486096) (lf 132506252353743) (lf 132506252353743)) (node (lf 140204310388959) (lf 8191327230915257237530) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7600842271574581133446) (lf 9150341748868272947224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126824) (lf 12214403126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 120410684874907) (lf 8781415865796572561416) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 1044953867785797680) (lf 3178801) (lf 3178801))) (node (node (lf 1677910037) (lf 1053934678895296540) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 1080983764853276730) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 7010456379322219577356) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 14966595743) (lf 819747495050919976) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 119860995244116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788145326) (lf 8781388850795878055956) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 981868290979348504))) (node (node (node (lf 79791760605864921497911300) (lf 15033491552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 954875276826345516) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295916691) (lf 6051198663690790535176) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7674611236765148987428) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 8264961083723387158552) (lf 14026940553) (lf 14026940553)) (node (lf 3691307031) (lf 9371864823832450269238) (lf 3691307031) (lf 3691307031)) (node (lf 140202833862863) (lf 7674728314962298044424) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391803) (lf 7969903274725300846660) (lf 3391803) (lf 3391803))) (node (node (lf 119307280507029) (lf 1116992771199516700) (lf 119307280507029) (lf 119307280507029)) (node (lf 42336097181701) (lf 112157031759944) (lf 42336097181701) (lf 42336097181701)) (node (lf 16712081641) (lf 7674584201973245181964) (lf 16712081641) (lf 16712081641)) (lf 3162479)) (node (node (lf 10805780625) (lf 1144006672785031208) (lf 10805780625) (lf 10805780625)) (node (lf 44535388872717) (lf 9372026969911710318676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 7969930269934786052116) (lf 1007735) (lf 1007735)) (lf 1138716)))) (node (node (node (node (lf 1106053) (lf 1116985075893731368) (lf 1106053) (lf 1106053)) (node (lf 3020234789) (lf 119858042454056) (lf 3020234789) (lf 3020234789)) (node (lf 6375989323) (lf 139654620758136) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 7674701301061115166742) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 1117015860944044039) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 16643981356) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 6125039683181291503624) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163))) (node (node (lf 5704458261) (lf 8265060162915189489688) (lf 5704458261) (lf 5704458261)) (node (lf 335897) (lf 9150566945342316298294) (lf 335897) (lf 335897)) (node (lf 123710025179297) (lf 5534689831825006821388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162443) (lf 8781650092559614853200) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897410068490) (lf 15033171996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13826056326) (lf 128649974825032) (lf 13826056326) (lf 13826056326)) (node (lf 1071985919098699946) (lf 7674521155976508391444) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 116557561364538) (lf 2483101701) (lf 2483101701)) (node (lf 819747502366670982) (lf 1144006672785391656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1712209) (lf 9372063010803357253738) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 720660605996105754) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 1116976278524887064) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1144050653250650156) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007576) (lf 7305658325498614562824) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 139648178307096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251522628260181950494) (lf 136347495497786) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15638225061) (lf 5682272791614206427148) (lf 15638225061) (lf 15638225061)) (lf 3539285)) (node (node (lf 2214846487) (lf 819747494782402600) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 8634058123372137234508) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361574202983892762670) (lf 7010483405318030360596) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 83572212072472))) (node (node (node (lf 73735) (lf 128652189450312) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 112155286781996) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353681) (lf 5682227753418909384712) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204243271902) (lf 747685502295261216) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3288473613) (lf 954846689523761176) (lf 3288473613) (lf 3288473613)) (node (lf 450611) (lf 1053942375476953142) (lf 450611) (lf 450611)) (node (lf 120410617757850) (lf 936823494652854280) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309873) (lf 7305793463174249873470) (lf 3309873) (lf 3309873))) (node (node (lf 1677910025) (lf 116553870049308) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 1144037459110920250) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 7969687071156861091852) (lf 66527500755017) (lf 66527500755017)) (lf 3408231)) (node (node (lf 12819095703) (lf 8043600163634562908200) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 131955623329876) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913457) (lf 7969759133148945661972) (lf 62129856913457) (lf 62129856913457)) (lf 1080947482513244184))) (node (node (node (lf 92919001391241) (lf 1138790) (lf 92919001391241) (lf 92919001391241)) (node (lf 127554691563656) (lf 112157031759916) (lf 127554691563656) (lf 127554691563656)) (node (lf 1744981) (lf 7969660047360073564168) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 936838887815643172) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 9150404799263056248856) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 954863183406465078) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621479630) (lf 7674737322161552801800) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162431) (lf 8560262135479863541828) (lf 3162431) (lf 3162431))) (node (node (lf 88520954912905) (lf 119852807700508) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295802051) (lf 14227767368) (lf 14295802051) (lf 14295802051)) (node (lf 136355549880488) (lf 7231871351402665394188) (lf 136355549880488) (lf 136355549880488)) (lf 3375473)) (node (node (lf 1008894837821472912) (lf 1008898681950765096) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124497688531337228) (lf 131956025983066) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007699) (lf 8781695095570539806740) (lf 1007699) (lf 1007699)) (lf 92368305225768)))) (node (node (node (node (lf 1597573) (lf 1138732) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7674728322658879438870) (lf 16712130743) (lf 16712130743))) (node (node (lf 918813498284261508) (lf 1117021359777448042) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 123152148201516) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 7969714090555602108424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375389) (lf 8191291208715307974694) (lf 3375389) (lf 3375389))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 8855446061760190873654) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958062240) (lf 6124985642184786214924) (lf 123709958062240) (lf 123709958062240)) (lf 3391821)) (node (node (lf 119857371897994) (lf 16643981340) (lf 119857371897994) (lf 119857371897994)) (node (lf 57729259987013) (lf 1080992560946430024) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194637) (lf 6272586620770541846548) (lf 7584194637) (lf 7584194637)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 136348770959418) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 9372026945722454507560) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 936825696562053132) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007725) (lf 7453205266386399789082) (lf 1007725) (lf 1007725))) (node (node (lf 1433739) (lf 756688304174596120) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 981884780365168694) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 8191102041038283653128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 8560262121186212380714) (lf 3162411) (lf 3162411))) (node (node (lf 100615985488019) (lf 9150593950447406153752) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 1053958868151468090) (lf 17114325167) (lf 17114325167)) (node (lf 15571108004) (lf 7231799293808627335180) (lf 15571108004) (lf 15571108004)) (lf 3440987)) (node (node (lf 4228112411) (lf 954855485616783400) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 8855446073854818779212) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735759) (lf 7674566191972782178324) (lf 140203907735759) (lf 140203907735759)) (lf 83572212203544))) (node (node (node (lf 1122439) (lf 1080976068271767559) (lf 1122439) (lf 1122439)) (node (lf 3288670217) (lf 116553870278700) (lf 3288670217) (lf 3288670217)) (node (lf 1080987069898670224) (lf 630578717843881992) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1148553160883421374) (lf 8560199065293870940192) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5435957257) (lf 1080947480969183256) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 7822338321638029361206) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034719) (lf 1071931485487235080) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473717) (lf 7969885257028256448574) (lf 3473717) (lf 3473717))) (node (node (lf 1677893641) (lf 100059450884124) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 1117021358502264890) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 720652909414711308) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 1318945) (lf 9371765736944066543656) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 9371954912317672259668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577312605488510992432) (lf 972858889278455828) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1143997877296545816))) (node (node (node (lf 756688309476966532) (lf 16643981319) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 32438613270563) (lf 1144026463994478636) (lf 32438613270563) (lf 32438613270563)) (node (lf 1531272257522401300) (lf 6272568599774962565128) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162383) (lf 8191327236412815376420) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 10201022488) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 9371900852629469298742) (lf 135802505322663) (lf 135802505322663)) (node (lf 1144037465621381278) (lf 8781541966586139164680) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 8191291226307494019142) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 589852) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295801989) (lf 14630469704) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 8560054939110678544396) (lf 61030076604459) (lf 61030076604459)) (lf 3506545)) (node (node (lf 2886000675) (lf 1116985074618269736) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 128657893703776) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651140118577370775602) (lf 7674566193072293806102) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 92368305455144))))))
set_option maxRecDepth 524288 in
private def p33251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c2805037849240da81dc5b90cb91bf63a486fca06f037481d4fc3856a016c0df90370d6e3f0a66ac24719a91aee17786baa0eb0ad40df831f1f860cdc35bc6b70f0e1be266ac24d19a91c7637f871c9fbf3f0c1408fde80fb017c03e507381fe00c2838c1cb019d41be09d810ea027404c1444f3781223cda836c0471e8112fe25f8f388d0b03b403d40b18d0a02c2835c425019d41a62ec8444a0cf022480650659fb219b2827c057209d418e0318396a05340a40f3506186a6411282fc05702c60934035800504453f567ea80b09fd70ac47e14f738e121c663cb871887c3024c1f0470b8c8a139a341c0b11fd604c233fc0b10cfe1a0c3ca87870cda1c2c0368007070d1c1e7b98706a0bb0bf41a343e581260f9282dca33147216bc51f5055837e021c82a5059884a140282bc2f30d75415607d905385e64032828c5a71745413e12482d31eea3f0a826c057074e0e22824d0490161412e3928444a0931a0c338806e8d131a24058504780ae054409850458afe0f32821c5091e99410614a82cca07f19fc058500b816219fc3ca900aa07b3f1c112503b82ae1aea81cc057048600dc0355037863e0cba7fac6710da53f960a880db04920aac35d4fd180ae00e41dc806c8d77015c7eb87490d76088c00780051fa13f5e02b86750d263fd27eacfe504511bee3b886fa8cc702c47ea81e6802b00540588fd70cc51b163a486c4a06b01840ec81428e0b1e1c38247118dfe1c42819c20304391a0634080b09e9b02c42248f4d0cfd40c6027902f84020872816c0fb025d0a1618f8284a057022414246ef8f3a1bba814cfed0d55409e249851e8cfb1b143a4867ca04b07cc292498da04a044c08b898ca04b248c08c88b2a04719043c5879d0f3519ae33587348f1f1184287473d8f3a1cf23c6c78f0f191a1e34380b08e5f1e7439746bf8d7e3dcc166502184620c1a80fc4510bd540760748fba8f4f1ea43d38fa4a03705c403f5019884e033a80bc43309f94056021807e8ccf039c333501381623f5c36050118f2a1afa7c0c0451f01403e3c386b68ce31e1c338500d80b202c47f58136a0171b3c16946ed8f521bb2804c0cb068d401e3608ff305a140167df82d09e7317fc3208f390f01192e7fc864aa0073e947fcc6411e721e9a7f4c7970d813f967f486b68d67016c7fc4667811a010404e46618d661aec33086670cda1c3c7f250018d0602c27f2cfe500dd3ffe3c3870a9ffb1aec3a4870e9ff710ac2804ff983fe08927fbc353071d3db60ab8fbc8d1f010c7b6466580b2037412f8157016219fc34186610cca19b43478ff580d6000c0974f4f808a3d3a33cc099059a19e47f9c7970da13fc60498421019d3fbe7f580b09fcf3f9c0584fed8f0e1a3a7f5c68f1fd31e1c3414fe78d0a3da409746d78cce1b5a7f2c00707113eee0468fba9fc71b8c346c7950d193f8602c803701b605447dec06b01623ef4336469b8ee21a6a7efcf7505993f367e686b29fbb06f4097407b80be01ea7edc7950d6501e602f80788d2f1e5c34b4fd98f2a1c1a7ebc7970d013f567de86a8833f023c0cf4fd381fa0502348c6910ee21ae27e8c12f00d63f3e3468fcd8f2a19b27e2c0911f893d8e0498f629f97199c35d4fc98f561d963ce87649f8f1aec05886670d0d3f1615e82908347023c0d14fc383fe088a0d1c10503453f061668fbf81621b3c7dec7950cfd3eee024809c80ff017c03f4fb980c60b0410082348f5b1eb43bdc5df0cd319a43bd4fb789b614827dac6110c923cbe79786289f67007c017821c9f63011c7a44faf886e10027d6c08f03453e1e24f84410aba3e1a105c20b041a1832335c66b0f253eae03b81849f53184c2ab86289f4f063c0d64fa58c223d9236dc79d0db53e6e32085111f361e6a7d1c61f0c613e8610380309f3f18643254f9d8a1a1cbc7cdc79d0e9d3d9631b864a8dbb19047b286dc9f3311542f546a38d461cc63c787309f2f187432c473b8f521cea7cac6a31f271e3c36e4f91857a0a327c7c2bb051d3e361bc84009f170f5c2004f898c6e191c2ee87a70f521dda7c3c6290ea31434230c78d0f1e1d4222cc459017611827c2c01b005a0e027c1c20305193e0602f826d00fd3dfe08081209efb024c214835f07c93dee0b580fd02413de67bc8d03074a33e27bccf6f1a0e0ea467b4f7785a23dd63598f738f2a1b3a37bc7950ded3dc605d80cb03ed3dbe1dd83a319f93db602f80ed02ee01ea7b5c70d1ed31dc43484f678182031c0184f658f1e1e7a103c205040e18321c8c06508520e427b1c42b07c90e6603283989eab017c0788f549ec310cc0674f5f820611d27aec4251eb7073c27c4447881a111a7acc0ed039605c40fb4f5781da017c7aac17d00f51d163ca87449ea718743184f518a32109422f4f4f80be09b403e4f4d8f2a1c9279fc09306b23cfa7a5c42309f701941ab839289ef13ec06584f69e93017c077807c9e8f073c28c8f45884a13f27a1c05f1e793d0602f80ef00f53cfe1fc842107b93cf621183909e771304320873b1e731ea43cc4f37857e0a4279ac20905193cce31d859b078e1612365c6410d961df43d04f318c760f1c2634f2f8f123cb63d487a69e5712bc318419d821a0672794cc01092e2f5a793c46d08de00c2792c209057608ea791c59f07e13c86567849f16053c7e21e84411781) (ReplayFast.packedGroup 6 0x4566303853f0a7a014c1ad8380a2af0f5c26b515586f215028a9c4510a49454623d914f8e6a1e828a6c52b0b1d452e1eb84d0a2931a943d05147816e066a8a2c52f0061450e35381aea28310fc2cf83f2a27f14bc2968030a27b11ac268513b83a6066a89cc5c1019d44de3b4879ea26b042c0cd51338ade18ba898c2bd1f0544be2b8912d8a5614fa895c79905b21bb41935129a04618a2893c2d9064d44963c68766a247109422b80cea2431194263511f80b61c3c7ff8fcb200244760058224a237022c20c8754a233023407480cea22f006c10e4337863e0cda88ac3e107ca0d642044d8381be034c06e8d82a0cb0e24832806ea227073c078906a8f4701643d18f6b026d444601c80dd04c60ee4037510f80720e841c4910da0ca01b2885c1051b79132e0e8810503350676265819ca2130bb4097510781fe44160e4819aa2070eec313856aa203066c0cf810d09a143fe14a81fd200d427e15881ff063e0bcc84f50838a66420a87ec2f321190d8e1b183610c19404e04482b3063e404a87dc2f3205a1a4411150f9849a3faa87bd0990701427e84f8288a1eb16fc32b503983f640e47e68222a1e7180431750f188620e62877c025029143b603081d7019d43ae33b872b089143a62e18656a1cf0bbc09750e58ba616ca871c52b0a79438635c90df9ed204d286ec2eb1fd541c60309070a1b7033422d4f6183b63d8286cc5bb019d435e07e81488f0719a43c150d580a60e02842c1d700c24212869c029073143461c98142a19f011403e50cd83ae050a865c01b00f543268598320a18f08940098388a17310cc85c50c5885e13ea861c4bb1eb9430618082f90c1942fe15585470bae16ca7b0c2c51ec142f62178396a17710bc1cc50b98caa42aa85bc2ef1fb942d616c8320a1671bb43cc50af8eaa1a243368711215d42c68548674a15f01bc00383869eef0aac2a385d71eee0892856c2250d7a1c441c5504b8eaa412a855c2c50b9d42a636b82d2a14f14ac2ca50a585d20522851c67100dd428621884faa13f413c361509d81fa0502803c2a9200e0a1a073c0e700f90ffe07583ff013d1afe04482950d7d426e02286848d7f07f435f509986ba0d6c306509780d63f3c7ee50959ff2191a849c7a121231d4c286467981ae00f414f8678a11f03c422d507581fa050a830c7230f41417e022807aa0ab091c111504fa01e3faa826c1511fb9411e075809ca08b012c8404305860a1814186503f845240f67fe8388a007189c18e4fdf80b63f7a35fc2a90d7d19e604286789fef016c81e4fd580b63f52325c6370c953f96021807a9fc3036c82f4fb58556413a330c05d0cc13e7e0db8fe09ef3016c83a428581120a127b7c2ad05a53c8e04590448f53022c830470b883e1c2a3d2c2b520a91e8e20b8ff68f3b18dc801479b8a9e3de23cbc1b7208d1e560db8fe48f0f103c82647818c6e3ed23bec6371f3d1dd61de8f6e80df015c037406b80ae01aa038c05700e101b602b806c80e7015c03945858c7216122c1c6390b05160631c8580898b18ec26244c18c7613020c9c0870325088e02d8222850f02241434195810e06520cbc087032d0e2e02e838a871301741c44099810a02621e5c08b07950e1e02e8386871f01741c7438d80ba0e32113c05b044d08ae02d822a844b016c112422980b608a209bc059026d04c602c813082670164099413580b204d2097c059025d0f2604583c88ee710fc791428981120a221e6c08b0799191e31b8646864318f419044c78c76131a261c63b09850c9e31e8326864b18f419243238c7a0c8a324c6370c91193631b864c8edf1e743cd471f8f3a1c7a350c79d0d411d763c3875c8dcb1e1c372468b8f0e1a2a3aac795207d1c5e3ca876e8e031e5438b46e18e021b82366c7010d991a9e38086a68ea71d543a947438eaa1d0a39ac7550e691c8e3aa87228e2b1d5438a46a58eaa1a923b4c77d0ed11d663be87588e431df439047138efa1c4a3b8c7a90f011d8e3d487628dff1bfc3ba47618dfe1d823a5c6ff0e951cae37f872a8e931d243b9475f8e921d7a374c7490dd11d1e3b887468e731dc439c46e78ee21b9a356c7710d591c0e3cb87028c831e9432047a18f4619023cdc79b0c811e663cc86408f3f1e8432047858f3e19022ffc7850bfd1e0e3c185fe8f031e042ff508d863e06fc159832e9fd7016c7f54fdd81f601647ee50638846418a7c7c0911f1d3e460488f909eff013c7bf4f8381223e0a79ec0651e793d460788f5087bb024c1ee40a3811a028a119c06304650f7e04983de87c7024c1f1423b80c608ea11bc063046d08d603182348473018c11c428d81220a32147c091051d0a4604882909e6b024479a429381220a4a0a0c0610281051e0308146829301840a4408180be020204fc08d013d028604680a0828b01840a2414380c2050a0cec08f0339066e047819a8343023c0d0439580ca0e521cbc065072d0e461af8390a11703bc7a75089808e3d5a792c0631e49421e02080e700f5421616290189fa7072c030816b1fa5420e2988030a10303a404ec08d013936f603081cb02e205026b3cd67034e06946954d679ace06a46de507f855a41f607082cc8d7f1afc1434ff385d63f0a360cff30d8140b60df805b05e640b27aec5191eb90e4e010802d072541ee28d845ea0f3073c28b81f6a0ef)) (q (ReplayFast.packedGroup 6 0x10b42c3836707bd3ade3098c069d6b06241e284d48e831da43a04e91a22a1012742c18f2191392e22985208f6b1ed408c87c88fd7044c08b87ea9c8f01840a18025019d38460318235004e033a707c6130c5137f6310833d0cb537ee23585190a36134c88391649b4707348c54d938c2218a26c4c52b214e45bc2c74d7987ae101a6bbc53f0a7a014c8b64d4f8b46025c69fc79f0e420fda69bc4dd0981226683087729117169c294858090db06c4351847c90770134051482d9136155440b482b895a18c22e6c57f1d21088641d882b0442173440f87ef23c2368c05f80bd105a063c43686310c3a222c1a38899050221e244cc091011e391c1758e4a90db023c0468d37012e009400c84a9095e048c6c9851b2372216a416d1e1105a22641408879111618c4254886c9117024c04891ce90db009400c84af024621b46d180bf017a024c0478d9f09aa0d1c28b8d4e905b0cb44168d9f111520b6194882d0c3a0d2c31885170cb522668f08da3017e02f40488899068e367c43648999d0a0bbc70745cd844220ac8e880c1017e02f404888250fe6226472188a11a7e223c6cf91d3068e228c2e68eb5113d34fe4128e43114216843f982db031e474c8e4889e9133024c0488861012e22641408e109133368c05f80bd011a02440478d4b1a76063c176888f1af2367c1a34221a3a234fc41582db0442024c0488e11104a167414091c3111e42cc0c787f28443474469f882510560b6c31e8da310d237ec11088a10b4235dc44f88a111320304059845f0122362422088589bf3186c2948f389aef024c04885950a4e3ce430d889a8443474469f8d77113220ac049808d080a21a441288590442125404980910bce37f439987691bf23846853889e9bf31694140859d1bf2160a6fecdfb0126023423c836b080d37ee049808f08c6119426b888e8443209405f80930122009c2f18593113e0a0411d857101660064048881700fa226c1108e8304be32c26bbd1d11a7e35dc4124df98a52226a6c4c2db050235841768e109aef21844348899018202cc04680290032024442c838108b610ec1b68eb71b120a5c7624d3f9bf247844158da31a7e470c6bb87ee9a7f1fbc6fc91e11056368c69f8d77818202f4047886d09f237f269fd1e11b460234014801923b6207c432862f1092477442d809706da0e0469f82ef1aed37e6049808f09b613544158da31bf647a26c9c08f011a34dc8d982ef1bf2364a8f4c0930122429c43c4dfb90da207c8f08091011e0a043f7818f1c8e0bbc6fd51e7887a1772724c093011e13526a1ce491a860fa469f4e4987d60fb470f4dfd831e37f41778e48a3cb110489b51e38bc6117a8f0c0bf004e08ea8efc43f2125477606080b3012602342b791bca3b7030405e8093011e180c30e84ff09b147668c6850ea3af07cc0c051d59e5a19228e9c0930122429a75ac32d1d6934de69b82ef1a9117fe2ff873508f121762d1885ca3a30c5441551cf8c0216528e6c4f90cb947062d283290cb1208604980910b36429c4104d4f9aba353c18f91c0a39736bc0d38d1ca287450c32051c1811a023c8e08d4e9bf306ac6fc51c9850242ca721c093011a11442024db3850235726cfc093011e13ac26a4d5d8122367c6ae81a7035236ca6aecd9f011a024469081a51ab935360468091011e063c04b8e431a9a0a546a551c78a9e14fa42ec0930122167442e51c588ca11ea8e1c093011e470a722c6e10e6d390e0468091011e351c72182971c89470e23584d6a38346cc1798d931bf206ac69b51b3811a023c7198d9d0356352289bc79f0cd21772859c63d21660c9a864c59d05020c9c2c18e358ed21bca3bdc77b0f3d367e0468091011e352c71a81ab1b3d20b6449832d105938e61408db7a26e160a44ecff90c912176853885c9047208c44e85a11041208e2cc859d1045358631e90c89a9f02340478d4f236636dc0d48d609a9f353c71c51bf8b3e1e828dec45f080946ee335847aa373024c0468404a36f19a43cf51b5a29e11e2877c5b90bd5368e05e90ee9a9f368c0d58d4ea36706940d38d249ad306a46b451b18576082411a51af8c6e16742d7876f0f564682864c59d050243228d6c20f042218328d5c20104d208d27b9c41506a60e3c7b983cca35310641a9854b071d469e07d8682a34b022c20b8754a3470ad40e39000a343185c324519f839a033a8cec1cf019d466e2188396a32f465c66e824d1d1d4666076804500f1465e130824704be33023d3c7a70f1146561f583e91a4d464e3348790a21b44341c341599a5e056468b519181e203a46964dd185560abc6e8518f8afe43fa33ec2970cf940ae02781268cfb026433e902aa31b1d4c3d0518b81220af406740f781ee03ec68c468380b21a0a8c4c0530061461e05d80b90caa17328c2c2a9059a1b048154287855207f414a8286a30710742a28388a303033405d917f846a45f600e807ca2f71764169517983a204140a44fef836e3fbc09a4eb5850216a475a4e0b85da382a8bbc7530f5d44ce30f9132825703fc0cd41258256006c09251758b5219228b9c6070a7945c62358488a2df0afc7c145e18f3e19a42f0409f81d6027a8b6c359070145ae2b7912ca2d315bc31a516789ba143a8b2c46b0915458e235848ea2c311ac8afc379091d4576138852b058617428adc6cb0545) (ReplayFast.packedGroup 6 0x491624a8497171144ae31e912aa28704648a151db81be476a04cc2ad0131490e0ec8148a02706fc80951f381be47ca8f8c0ed23e147be15691ee8d77093435d51c9855a47228d1c0e522f543ee02d91a28f4707143d1433785660cda81cc2b521f53dde1258f76a06f0aac81b4fb581de3f927b2c0dd1f6903e621b8f64807703e401d4cc1875a33027cecf9d207146e60e091b8a483071409b510983864422142c2b305093dbe0708f6e9e47106479147a9882a1ea2385c1c70e1540be133902e879310341e4523f82fa486290bc1d5242d48160ea920482d7072c0b5467d83ae19f2445c59911152086161823a81cf168c41040418082039a0cec1d503393cd615d8f3487c30f841ef846b247b0d64247523b8a96198291cc433057e033a91bc43f0a1948d631e879ea4670cf40c9467f8cfe0004006910ca463080411b522f82a23592916c60b061540be022902e87170d3c1c5522b828e435c0c3522981d60282913c29520fd214e21682bf0b16172a330c8530cc148960fd8241044513f621981db0caa13f2859c1ff2165390602781289ad32a142d08be69aaf355c6b48e40a4473654644814f18ed41466ca815b18d305846344f65874e046a74fc55f20a22e722afc5ab0b522e5a2aac5550aa2157c4fc455593fe15545cd479b9d3e1e6a3bace9f1a0e1dd46864e9f9eca3a7a870c0af015a4384111522183f60ad4111521f88d6134a90ec1d502553cbe3088f2f0c8d23e647c8315128d0f261a883e907913e3e1048f8ea4370ad41758fd4a43303b4040403f807e0ec41b852178856133427e52158a620f542c752138126018418182fb041618341b380308b93080411d45c78b8e03342e44f4d855a03942ed8f4ca423013404e4d9998ee055c6cc520f808e01ea906c6d7059947762a591dca4170e6c682520988ca11e2680c1fb1a0146368c68512a40f12ec27c5205899a3eb2901c1b701c21a0a900c4750c19355e0d581a51aad1a661fc8f3f22ca0e0208dc11b07660ee4780411b9dd20efc776403b807606a408d468b8d161a628ffc0c30042066a8fec603091547ee29e91f98c0e123a8f1c39b190d33061d28cc0a34f008400b812909560482887c2f30f291d2e3a58694a12331dc6f483a11bcd419606e824905561d54341866d000601aa82bc3a9076a33aa81cd0391dd60f047765039876e0ee47834f9d87420eb41d58ef69ecb0eac1d383ad1e253c760ff8ff68d670ac43594f17848640e2786ccfd073a33d2755c011071d340611f91ec98cb34041f68c649d3f3a7c1de83bf1e0d3a7e77e83c11e0138f63868fff1ed24004004813099830e7c67747eb8fd6330238ac7150f25359615a90569aa706dc68b4c8f991e38f40d48d64991f06ac0d28d5298db18443234c6b87ae163a62cc1bd234d315e094817e90f721ec6368c55034e31aa43dc87b18b206a4647487b8356069462b48538026001483248098c3a18ba186c30d10f618bc30e882f1d3a214c21b85ed101119be1b887030cdd21ee423856f061a21bc220887a90e721cc733c06100be399a74ec06500be389478583bf19f538961d383a51a21385e1a7910e991708fc1218cd8905f031c0618e9c861b0c34031806100be3a7c4178c8b197e0bbc7d18828905f0c34318830d1d3e031c05a861f0c3a18d475588030aea117c7128e17105d3aae031824d04be3a3274fc0c7018618c474ec61d09fd31e60ad8c789ccf3654733815d1d27054c6344e6780c2365402f8e2f98f2053c6364d9582c6057c0ab8d949c5b08ac348813690e7030c05a81f69013031c062806500c6173c4048ea91d3a1514755480990123c2c2a38f0c901315242a58f1c861b21cc18688090186031c27f856f1c4b031c06280b500ca018c22f85cf1d3e3bfc2a58f16901321cc18680c7018602d4031805f09fe15bc22f8d051d3e09344044e1780c60184716487399ba20a4061830d018e13fc70b84930c5e183c06180c709fe018c443886f10e614343a68f2d0c8e152c2a28ea89c2f019403180611c4a0bbc74e47af9eca42443d74cdd8c3e18ba3f5c23f19b91ed63f587b49c133e7423c47f98ff20c4c18887b88ff31f0418b87f8861b1874317830d0cb6478c704430d8c3a18bc06380b5061a15bc22f47fd80c61ff412f82591cc91ff6031805f1966094c652430d861a3e5c3fe8e09867a20a23fec61d0c5e0194031805f1c123a6c65d85730ffa0e8474c853b1cce096440147fd86221ff2704c06500c2017c1778c871c4638bc126854b101315cc404430d8c3a018c0308655061a20a40318e0905da0bbc7494e0980c6018470482eb1c2d478e03180610cae478c716ce9f05de38b28f1c0c7016a478a8fbc06300c20cf418251f5803a08ca8f9c6730e1a0e9c1c3800700d947c602f807d010200640f580cea3df091c16951ed85563fda35dc1570d7519863308224a3d705d40a151e9869e0e741c351e183f6477615b8224a3b7110c851d0a30e4d4746023807ea39f1c1438d505d9ece0e6233ec2c120b919ee1ac83dc832b03e40d481948327188432c4099863e0a5c04c81930006003c33e40998d3a1a6c362867b050a001404c51c984c20b4a8dcc4bd032d19f6154867ca36706f407d8136a2df01640e28686a2db0d9c306416b82d6050a859c2b1045541861bf804f0a81392e0fa8e4a9e73))) (q (q (ReplayFast.packedGroup 6 0x490c0bf52fba726453297cd2fb25f14e661859397821218329cacc3705022d9a78acf0b1c4a3c529c9c595272316f41464a5f94c6125c52f538f8a561654819853ea70b0b749c243ff809a0ffa9c6ca6b154a1254544538b83b206129c4c0b9017617429c3c42708b54e1616f8030a707109422d5381858608d2832c05b20c92f3e5e78bd0a6ff05cc6d18304a6fb182c1834b2196422bf29bdcb290c514de624c8b34a67f4cfc496537789ba285a9bac2e10c1919fe02e867ea6df188c30644fd89fa4dba8cbd19704ca09841278cb2a6e7187c9b841018202040c306537185be0c1a560c2d905ae2b029b7c1d906094db60ff9012a6d711cc26953698b3e44a29b3c61318152dae2208b8d16d54d9623883de96f716a47c4449b97b224d424d8b889247248c24c849d1221248e5bd84a512454a4624c84a5123d387e53084a511b1386e540849914c12f569488bd49907387c64183a71c354d8e18888cf8626233a9b0c31515954d7e3088c14a6bb185c604535b86ae0e529acc27520be09c29abc46517ed4d5631b863917d54cae9958798a6a712d428f5351817614029a7c46515011d062328bd888a7114c22580ce8b0314a42c144c58b021d04262534d8bb64012798c6391e614d2e1b9848e8bfb17f426146b18e561ac25d4c4db1751277e18a89dea69303942ec82af20094d1e18a8b06a3ab16942c14777a3aa1dda49cc31312714d162f984c2a68713745fb534189ba2a3299fc4dd1255307631d863918394cf67cb8433248d4cee017847487e30f1c1f84eef86c60e626c5c36d1de23bbc1f58d8aa67310f41f853378a7a4cd6029821ca66702ec27f53318196116a997c0cd057e4732996c10902894c96992850c9f5f0f147d745df8596177a995c73b09854ca62598634a64f2c041888a16a64b1d4c3bf532386da46d2990c3c711154c7e30b8b82a63b18dc31c8c36a63710ac1ef5319862a2bc298bd2e9232649ca5d4c5a50cad2a165d485a30b362a125d4cba90b3a29ba98ac46509854c4e2d485dca62300740178380984317cc8da4bbd8c723082550caa10b36167453a4aa1977a168c550530f8ae2086c2a14d699ad216642ce8a86a61b168489453098a5e08642a052238c3219222f0c44105961782590cb21092a2b6a57acaf509322b4a828d0512445491621584fea37b023404980b3018246f23cdd309248a1e6c5ec530ba612491497d8bd8a6132f44601849917014c1e18a88d29653184430a861316514c160a18304a60714a42d38582a6030ca41a552ff8b523cba97ec4331eb54bee251849f12114be649684a517014bde05d84f8a5eb18ec31c8c1ea5074a0c2034f318f321cec798483390660c4c3ed52f386f24bc61ac83dea5cb16a46364bc7862a4b9255ac4ad0c6929ee5e3859d0b322ad247cc31b11f1247618d891c94f329e42cd859d0b3229ea5c6c43f08762e3296dd2db0b3a16645594aaf955e166c2ce8a7c955f2abc2d18bc8a5df16742cc8a50a5db0c5458a462d8c06120431652eb884e117a974c5ab0aa21772579c31515e54b9e103821ca5cb0c6c47752e38b5216042f88648984318dc31d8c20a5c3127c2ae924ca5bf10fc04b83f2a5bb0d9c29e52db986616845574bc7986a16845584aad8ae6202253cca79178e168c55652d986b20f8a53cc59f0b4229e296bc61322512e1624f8b84a5ab13746015009819a4022969c5710a794b4621d850ca59f124c89452cd87760ed41d48ee8a5970c5457252c98ae2150a951c52f043214fa8d0c46b00a6013c2474fc98b5e4a8c7e491a0a4af495c14747518ea2364a963c46517f1495e2979256a58b16bc30b8646a5870c5452552c18632273295fc75f0e1d4af62b788088c370b5c30d8770a1e743cc29e51458a8614fc1be9144a57715c42f652b9842a14fa94cc5fd06d64a6417348ad822e22b2935d26b05cd4ade352876aa56b114429052b388a21472958c61d0cad4abe2a785e6a55b0c5457f52ab886e16942f552a98096028a953c1f30a3d45b61b2916ca54b1e7c3b492a2a53b00bc00f929ca54714a42d7858087eb025c1fa52a1885a033a94fc60309a54a761b383590a8214f42b8821ca5370e042a05299842a150a94bc4370a39370e92f83de9b5b36b46e181a71a69497e210925ea52b10841ef52938c42196a948c4991709453e8a7847ea51f04648a8528d86be10a41ef528b87f21084244846d08d60f92944c42108bd4a1e210851ca24b222c8929272a50b0c5418c89daa5070f942108408a47b024c01881212479118628784610c5141ce049848909160d648395281a20e147a5ffc49f17fd49fe22085610bb949f61b383e4a4f71d0426352798c420c1a93bc36706b214f293ac31515f549ce2a88e0ea4e31574314526f86d614f2936c5ab0aa21e020d1c1d1034549ae2fe847aa4d31024933c0f108bd2f9e30b85ab0c8d2f865f385ab17c149962d485af17312f8e2d485af17c52f3e26e8bcea4c7046408b88b88f37127c5bb47758f361dd2825c0e520954986226925f885a17aa915d22b0309497618d83191195496e2d38be4a4b315bc29f5257840615022afc55f173d495628e852103e612d2929c5ab234149460e480ce9fdf01647f7524f8a923cba926c6370ede1e2c6c9524b8f1618a245ec31506360c6445e524983be0d2a923c61d0cb5) (ReplayFast.packedGroup 6 0x69c6d8503d9a4e347c694841d03f60d3c1ce903ca8eb01149735463806e518a709c26300e5322635686d49903054c0b18167191131ee63d816502a2384a63dd4751901128e63d8165094551d60aa8cd898f732ac0aa8c7a870b01741c28754a8e700ac7c8547182020482a37c14b028551b68d6828ca8d710ac33d5469a35a3e42a33cff5059951967f69108a8c7095403554618d5a079aa2fc3292491517605b80cb08b9516e2558186a5e310849785459878a1342a2bc1d5033551560ec81469d2705740ef8d951d25514e17e834a9f7f0abc7df91a2a30b07f414a91848d7f348c68e86bf1a41427e6928d171a32347c84f8d20a8a300bc01682e1213140a60db9028a89f06dc0a99029a05204ba7e0c08905520a547e0544d85520b4aa25d2330441512607780809e8b07647a254479b7a511600d901aa887082415d8232a79304149e44145828e051405b90caa883151c8f086bd0ec215a2a1fd11f071250f600680131fed50ee1ac931aa873107c2db543789d6134aa1ac2c3047150ce0eb8146a50f13a494384d0888b103422254318c0e134c26b8367263550be21583dca85b14f49c983f91d5d50ae7938488a85316943c05427a4be16ec2c754238b761642a10c1e9224b0cec1a54faf9f5e4492a0ec5710bcd506e1ed84d0a2bb15c42f685e70a7e109c8ae50f980a635f2835c9f913f6169c4fe506981ca41a2824c0572091381e1338201046500fe1f4803e91330bbc87c4887881e47a2440c0ef00be076c835487381220aec067486f882a0d4c1c3421185220a34108858e9073041490248298a561642401c5b90bcd1ebe031805f1051031e06388030f5d20a62b882748f5f220418a87ae9007031c404883910520c442b98802908f12b47a94839a3ee031a417c0c70f960c4c3d7d1f71051128e0a88e06861b037403740c789460c34417884700c6018418a8829060a0c2c8ff83290c16221c308886f0926031c06184ff09a650743d744a3910220e41868021002e04840108017094520e6440882f00c6018402f88390f9605fc317857310060c444148349060921ae18988289073052c43944a3895a04a2186c82f10de0c3425186311101128e030805f03061f2c2518d988fdb167c44c430d910e008400b812928365074186888110d60444031806100be0c5418d88290f960c140c2832910721fb40ef8fa51f4e1a843d5541b88d6031c06184ff28353a761e2858e905f509ca119421285220ba3d7c7a70f5e153c74e542980c6018402f888706320c544018829060a09d4194854f0f4d509e437882f093e211aa11d423105d5086417942128471884a1147c1862a0c6c3e0542585b20c8aa10d4212839508e18a8828a843136ca10524f8a96493a417c881061a1874417941d2843180ca0d541f87423bcaa0ec86f110e1374435541ba3fe134a7d4c12b09a51e3e24f878f1f51506608c847ea82f008400b8128a37746ec31454158b724532a09d1f90a8150468d6828ea3e7103c8f951a3855e468a19bc1bf066d40de177903696a718dc5a94b618c6e2d820b5c0fd02d53f9e30f8f2a9bf318e46fc44bf8c7612fa7efc0591fcd0a0e1418fde9c7b016471e540f85d648828e4c2ad0d0e1b5c8e4540d8a9646a47fe8228a21b3e0c9e282bf229940f62a5903d23b901b61d9803900d91e5e0a891f3074e3da43cb801100064432a05c08718b150260228fa0a80f3e14091540580a20e02a01c61d1e5550060789018a7ff07d49fb53fd8ae214fa9fdc4ab091544e62df9138a6d315449b453f9879e1342351c465022a11ec3518fa6a7ef0d0419f80cea54f12ac95353f589d614823d3c7a71b254fce18d831911891df626e877ca7e302340498406a7df023c04984d6a74b3e7467893a51a194fb609d830aa7d70b0c2f353e98c06181408753e786f214f29f2c37d261d4f8e29683770a794f866be84d68133035c04c53df8a8614fc2968380a7bb0dfc98753db8c1218041844849894a21229ecc49d093224229aec61126b911f6232847c9d5f14ac6bb8eae964301dc13a4ad395a62c827d6c46b08de3eb296ad2d517f14ede29793b6a7af358460753d5a2f2060a9dfc5bd0bd54ee6027821c96c318f431c8b6096a718ec31e8b529deb0ddc236848e9d5f4e9c9dc4e719dea3b6a6c2c5a3087646326bec093277d35c66b88eaf1b0a0a6c73c4d719ae20a5414f8d7c9ae335c414b8e70a7a7135477cc42509fd3bd677a86451df14f462b18557146d4f3e94e83dea79b0a041905331816e4cc29e5d389270d4f260e88142a71f14ac29f938f278f014c29e53c584060a4a99bc609040a4cda6cccd9902be053c64453c383a204140a053c183a63eb288bc02b222d4efe1ac8030a77b0d6492f83dca7770f8c29683590a814ee68a6852b27264ede00e802f25354ed609880090ea9234618c831b11a14ece1b283dca763075c9d7c10902914eb624784910c06182c2378f2709560804866c30b219a0c1a57ac17f096d2b4e57a849f15a54d4605b9350a7570b0411a5245a48a135a9d4c2c50ba14e569ca8ab6a74f14ac8a6859504064e4a763c3db22993b166858ebd1d9a3d947524cd799ae3b141d08ec6a74b0e7c67c53a3a636135a9d0c74117f12b4e5668ad3092e2b6a9cfc55914c9283e2d18a0ea70f17b49c385e6a73b2e742ac8a00a737)) (q (ReplayFast.packedGroup 6 0x18f45a64c91a32a3792647cc7f1bd60fb46964c7f87de0fa46954c5f81be428c2224c5d805e0e6262dc1b70269310e207850b074611224c5c4ef21e9228620f8754912b0144094444587d21112446c8c50232229243ec1d3021d219e023807c8fd71a0c71e8011070d09760f5851e848b22c408b898a831b1fac122818d10ce1fac122818d195109163f5825704ba0914659486784963292432c5bd0bcd216e6ca8e931c5d21661d3839b19e921561eb935090a30ec477e4845895e13da41ece670f9520de68283ad1dfd1f9625486348f7f11442f6447b8b363cc2041c47b0f7e020c18c880a8f7f020c2ac847b0aae1ffa139c23b04e511ee110854f106e17b423d84bb0f7e37f419e8f5d06951efe41b857b28391ece0f9834a8af7474c06080bf0ba111ee012801908f604a48e187e488f715ec3f2808303be470c3d987bf103a21c407391c30fde219442d8093023220f423d881f0bee45243f8483d8e6e1cd439786a70f421d3c0d88c4307d6144a41bc85510f920c631e863910792076432849710e11ece3d9808f012613540468f5108091ece047809309aa136c26b84632386020c3128e430f3620742ab88450f66214240ec8670f6622523dfc1f30f7d1fc604b8119036115ee2bd87e48fcf13e46fe47e5810622342ab884a8af721648e9857b0fe21f943f382d9260235822bdc08d011e470c2a78d5d18b622843e188310c7215ec3d087850e6a3e4c40e8119229e4a6423d481d903a0a0441b48318106153c8e980bd0126023c18a8831069617b426a833d0a2a4f4a42cc85910f9226e08c8dac90b3020c2ae8835010615743f48d5d010615748e9881f0502215a3eac465022a11ea3e3c28101260234048808f012e35ec6a583c7031e20f23e1cd571b611efe42c802500321efc8e187c30242316c44d885d0f8d1f3e8e9880c8f8f1f3c3e383c723a61f5262dc093011a023c6b38c5b1c7e06ac6aa47c381060c6c3db47bf90b2006401281270106474c18d87b70faa1efc6d987c298b7024c046808f1ace36a2450c627010521761bc93f090b3020c42c885d10ab020c2ae855110a9226e18d808290bb0c6c3ec4859817a02cc0fb854f044221648e980c1017e17442f348599bfa14642f640e790ba039c53847b38126023420293f1086e0dac704418b85360a5c6e340838106030486940838106062c3d98825107e0b64033854f1136216413b821523a6507444f85a50b3a14a414090c90b061d9c3b68f930d9a1fcc17381a9054521663d9885887ef025c1fb411b8a9e0eb408d418b8f66062a431cdb51abe06a471b4841a396366a416cd591c6206a46d747b38a9e3374110418d84a2098c12e8e648317020c132881681f7062c0c68014810702fc013854f0442020c11a80fb2266205c431947c81f7020c4168220810708842a78cdd104a226c8e9889f0f66088406080bf012602340418091011e20fc14088a11082324462e8ccb1992331406b8545082a333c2e885cb01f6174c0df91c8914320948e9889f044220fc140889b018202fc04680910a9e316c1338c5f0b9622842d38eb31b020a7c73a4c5fa2ba14fc2a185ed0c420cf4304906d069605c41844c5b904a474c44f8221107e0a0406080bf0a9e316ca0e85ed0ba237f419e834b060a14647ac4c5b9136474c44f80c1017e02442e588a10b4e3ae42a48e8690b3226c450855310b1224e0d48d5a905b153c66e882c90c70064013821c908333242a48cb0905b20b44504827991e369a3a5cca70e96316c14a8c5e8e970a5c14d8ca889cf21044498863104e35343fa40fb8c860ba404980911996331c667841505fa195463f8ccd01f606f425e84e70e964902661ccb10afe330aa5ec80d0fee0a043fd4ca798ba329c14f8cc4a97700bc01682e0a3f30de48fc9154a97318e42cd876ea96f00b423894b589ae515c26854b386222c2aa58c2ef205152be28481bb03cd52b621690aa915323a408c88a8a9570f442c754a9886241c2a53c31911812f764d4811917b949ee22b927aa94b045c4c854a3805608eaa50c5c10bcd527e1188274a67f12644f9527b83e214927dfd33f126d3cce0728fbe898b13141e38f330bf649ea262c59b078e1312a4ec2d905020c9a30cc6190c6e0cb444e549b8ade179a93bd27707bd526618293712069525e1b284c907c95256183830b03ae4e640a1549388d6122c747c4d7243a1342736c049014532be1bc84888fd739b43f58cae9cdb39b412482431cf939b673682551d1d524620784131d91523ea31825528cd5236a10833d03260d2c0f79138a39f1374636437186a20f2c8e78370a9170144244548981fe040c269548585d65212a43c091057e50026a4c1ab034a3522a42c2b50451520e114838b9ffa0e2a9bec60326f948ee2a4943ea07f152415a903e8cdf107491d40d380720d441f6866f01a601baa40c5c70b9610cc32d52e3857e0a3a7fcc6390b321e7c3b48ff925c551fe2118396a8fb51f4130825b049e3992a3ed47d0482094c747547d9cfa091c736534589ba3cb439d93450c8d51ee9fb865a9c771474078851e9ac70764a2a85010672064a6a8cd51035206946b14d519aa206ac71d4da79b4e34a26cecd9d1a3d36860d38da0a8f3386c412547781de3cf401480cf06720d2a6d8cd2f1b56069c6e04da79b76069c6d34d9d9b3a) (q (ReplayFast.packedGroup 6 0x34c469591a5038a070468b91791a313bfe7988d2301ca095401b806f0cea1b5c3368fd91ba234d4216886f1a553746691825501ca0abc6ad85d923620b4414a8d209b63052468b4c7fa2fa317605d8c5c8d33080413382348023094c0084133883636c4698401198fe347c0ad81330022029c05580af05520abc09a8d211a6a3da4339946318aa0d3469683a310de3bfc695413380c61c343888f690cee46cc62d8133026a346468d8003014a070c0e2808f00d634946988c55058203b43af88811ec234cc7be8d2c802331fc68f815b0d32315406e83ab28c619b43468133026a004405683868d33056c34c840f074603941c3800d1fde346c3af85651a651a66031815b1a5a0d34056841d082a106c09a8d351a5634c434982c3012636c437e86d70dd2444c6928d1b066a3dbc83f831d200618442d08f88869b124c8f48d27008e3ec41358d33075221bc1c38d2b069a1a6263fc15b05560bbc6e881fb244a34d487086b90d7a3f6c7b487110cda46cc62d8133026a346468d8011000602940e181c5011e0e1c0358d251a623cc462a82c5110234b2443c75f1a3e03b491f88671a5e349c155815b048e0bbc63f8d1d211634b4443870d0e1e3da47e581331d57003c1114c7f85de056c0fd922521c21af438891e88ebf1c2469a82c304d646c48d58d211a3a0a5412989c08e1316943848d171a461d7c0a58dd11a3e09ac2d287091a2e348c3af814b1ba2347c0be8d2f083a03b44338d27073a47a43868fff1ed21c9c63f82e905da34941608eb298ff017c099813501ee06cc0e181c5011e349469882c11102033c696842b18fe41a26e8c2af083a38c42a582ef04521ae435e8f690e223aac099475f81da1d7c7a080791aaa34b23afc0ed241e349c0228d1d0ebe347c13580808ebf08fc682854b0e1e3f2c8f047099a6a03b40b8920f1a4e1c24696908b1e823474040801b04d636f46918d1f1ba20ba46828ffd24491c266918d35083a03b40b8920f1a4e0d3c79883871ffe1c9c0e585d901ca112428181f68e07072c0b89445028515a61a78f31081e0e1c1a787090e0600fc695870f0ebe3cc47be842d1a46176c78e85689e9b037c0374f1d8a8a34d42a48d1f0586018c38886771ffe020c207805d01ca444478e8c5501da033c0d981cd20020ab46924565810603b4798805f081e01742b2800d06a634ac7be8f59085a428c2a48d1f0586033c0d981cf039a34c469285051e9a348a851cf31081e0e327becd351aba348a2b2cf311efa34d42a291830baa1c3c3af86270ac93df6798840f070e3d6604180ed1e62017c207870f1ffe3f2c3938f7d1a463d647ae503781ee0bb49204f7d9ffe1c9c798840f086634c42828d231ebb03942ed84489eb3141469881cf019e0a9c15f82c31a42347c0ff854904960892798c3a707460e6c62a8d599a5e42246934d559aaa356462a4f1d811634ac0448d211aba152469a8d1f1dff162c7c74eb9852a08fc1684eb3a3ea01f2743c5451a4e0e7c8c192bf0ad139d609e83089c7f0d444338d269c6f022478e4e058112022c6908d2b0842462a6a5ce31056e152c20e8045211603bc69988751a960e7c1d4807b1a4e34bc84481751a36345c07081b705de3f526a5d08b1a66175c0228e310a9610746a580e11a363d5469786270ad61d6c7ec8fdb1c09352e8458d330bae0adc7188e091a9538c6125823f049234cc68e8c551c02422c6964e01848e38047048e2f8da6468a704c54b083a3ffc8078e058712004c8ee4e019aba34cc6f58c5504da011415b854b074601fc69781751a2e0bbc8d18f75045137ae07282b704920e9c3374de587f24bc26d6c0e1037636b26dac42500be03bc16286551ec2020c69985e30b9d36c620a840f1a5634b404988809b5f36bc69086b30d7a1bfc2d985790afe34ac2668f7c9b5f10bc0ed805f231603b468d81b70996345a6abc1f903fe348415e828e9a9b175c1258083055642fc209841f1a5a34c46a6800503fe348415e88811aae31526a6c5d70a8e092c1558d4d044936b62eb854704960aac6d680890016348411282bd0d7a0a4437f85790b6536b61558ff71a0207fc68e91311a4136a60e381bf1a62133468c4da7872234a26cdc3911a55365681b8d16907320e468c4d81869234940df81c31a3220e468b4d67850e357e79a8d209abb357413091a29abb15141d2840f0da63ffc1c64d5b9a460abc2ec823d01ca0e9c6ac8d332152001e38786752306001c0374d59855e039411e83a70cde347c2ec82691a3a00dc6abd0b100dd355615785d9047a0394135826d1a3e34742a591e11a9b403c6a5c6d305a50e160eb8147010e075c0308d4b18aa05d40b88d2f1a360e8c1ce83a9036a34b46938d3301de422c7d884252316347411e826b1a46348414a8d1f0556038483e86b3070a1b3a6a5c1d707560e841d383ad1a5e349c6968d33084a145492184ff020e042432985350c1934f61208d1c9a73175c6914d058a960d3c20e838e999f104c06f825f0bb243ac0394ccd8256122a665c0cf227243d421285ea999317b40778276996332c467883a71de132c61cd83a11a052d3631c8b4c993f32c411c4c7998f2327c0ab8e0098f305a463c4cc7998e0a6c14a8d3c998f34e414b8e049963172413b4929a4c624a2653cca70226045c4ab4ca791ae04644534b4d8c76) (ReplayFast.packedGroup 6 0x2046988d271a3a007c01f86f929a900fe11e900f0e0a488468f83911e7a09ac6958d2d1a660d4401f54d5855a0cd432290f11a69521e0ad8134a19710c4076805f0122368c15f8d25019e41c415a81cf0392345c69882f301ee49043498fcb244a42ae7c18d1c9b7b3d5c40fc01f21e1137e0768f4f1a3a08f4a07900f0da61ae47b486b51fd2348c17582b50e1234d426f8d21103e07240e590ab1a31207e15f809101da017ca438d2d1e3a033a26fc70901da3d3c68e854f187a0a5414382cf059a16640729136888f03b47a78d1d00be07346d18d211a460a542238d290e1234d4162881f019d111e02f80ed1b4634847a78d1d088e348c15881fb047a087c0e68dbd04461ad47f48287219634d42bf8d9a888f017c07681cd1e9e347410f923f10ce01f46978019003e033c12082c51a6a0e6481e43c98792347c1359180879310a4211842f0816017c07681cd219634d469182b701da3d3c68e81fb043e016c695808b1a6234b412380e50bb2535469391951b7a088c35a86bd201e1c6439590010792137c22354d59a3a07ec10f80ed241e05c46de8d1704463f2c8b750cb858a43c42188029019d36f617480ed1a3e0bbc68b8dbd02e2432aa69c0e11a36091c0728d2d014e034402f86b30452089469081fb0122347417582ef1a4a345c6d19085084634d46a58d289c5b0c7c0cb422b838601641798e2d20024034807800f045538b6004800b1c593ae62ec80e5054e0b0415e8d1f1a4238047188d1d0d663dd475c504b8bb2412aa68c29504aa26eaa67c5d30bb2117c69654cd836e06e4a65cd1705fa34929cbc107272d3e7e02b8f9f0eaa345c0da81b91a32349417e91789ddf0bdc17f8eeea993052c0a881411a2d4ed60e281c10376345c68c8d1b22163bfc62a51f38d1a3c9417482fd1a2e055c09a51b3875a34ca855d1b31a2d410e20890429a7b1aec68f486d8af20a3a3a2c0451a7916ce39387251fda4ed2272d181073113861d383ab1a5a145469744a78eaa002c11143559a623f3402b80d109c20d541d391911a36129c69181bb1a56022c8d294c50556428c69244e19a621d147ec850303e2346c0dd84e109ca12ec32185b3070e21bc1a78d2b1a4e1ce679f85208b6707c468d81bb00ae034405d83a1074e349c6968f3f08ae348c695808b234a53141578d25215634d2253c7170e8a3f3405d835507420e9c1d68d271a5a34cc1ac8f3f07f211642f18d2309760f7c2e98d350af21c2c1578d250b660bf42a58d1e86ab3f347ec83551a3606ec0a580d10cfe52fca298d1e86ab052c0ef919103e205cc1d38d2f0a0a265c8f991e9070e1ce41aa886d094d531ea3f8d28a98b06e41568754a1d7348c0a580d128c643aaa61c19b1a314bc62c5828ea533178c079520781120acc8004fe18af21afa7e6c13d00c2052c174840b230e31547f08d2f2532481c6948415083a3f346958d351a3e024c16180cea40f102c1cb4fe1a40e461c62a840b027a0184a3f8d2925e2106c20a841d1a6234ac69a85151fc2024c27f84f91a3e188426482fb058618340678f390b0e1154a40518782ea461a7f0c067015a02bc2058437027604f40a582e925e23494a618d1b030e145427f8643066a1be4338900f1fc1530e030917d23223f3469754c18836105c8c454bf8556348aa22c4270caa145427f52f1827a01842058415083610746958d311a6a024c32a8f6109fe145494c518782e2472c69691871a4a0be418092f11a5210749f8c133058a34d2978c3631e794a668fa818701de481e8e58d2ca3eb46448e5c40f081a46266cd8d28a30f461c0778186a30f461c0c34fcd815202bc20583ab082a10746958d350126033c15f8d211a4607fc12482231f9a01ca8c3c13b027a0184174840b28ee34a420a841b083a34ac6988d350126033c16182bf1a3e348469182471f86481468c517d82e640d28a4d099231142c6031946300d634740198201007200c484c8d269aab05f407690788d030174206808b01c642c41cd83a31ffa349c6978d311a4641a487090010eaa1a0480786a90d9e1c646aa8f8908820b4c12990eb8a763472870c1b3036e06d468b8d1902ea04140a150b181c60d4c02e840d0116017c691906920fe1c6c3939001037206ec0db81b51a4a34c468b8d19020a42c462190bf9a5e05d481a50b1811e10342e985d91a6a3d848c38579079a12ec0d150a385fa347a83fcfff10dd35563678f811a3a42f4694907f1aaa140c8e880811a4e02dc05d9207079141fe7c08d1d081a1c943678d5523a2349c8ca839b08853556834823d04d6355468f8d35281e0b4c69285d321713ff604583a51a660e6c6938d2320d23cc468d80e3081e01740dd85090d0e1d547e586a91ffa3e2405d920ea0d30a9c15482ab1a42347c104826b04693ff67988d1b0a1206ec045839b1a4e0e946998d23008e038c207805d0d521b3c7c4807f1f0208f41358d551a3a347c69a940f05560b4c69280b10ba642ac3a3864309c93c7611f81fb0556103c02e80e5017610cc2168d311a56022c78e8d1b037614243aa90010d523ffc437839b1a4e483c7c4c14b03cd3d660ba8d2e9e3b022c207805d1e6221bc3878fff1f96400411181c503820ba468b910b1a313bfe798805d1a46039412a803700de19b47ed8eff1a3e0aac0fd8deb044634d41748433085a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb4893832f06620ae463643c98022316c68d42cf8022346c0a981b721bd089e17681fb04820ad411186b9201e3da48008009025d04d6008930081cb0d2c008c135001e039413380110a8500fe1768d168023003c0728d2304ce347401f8d290892349484486f91a5e05c468b82ed0021039609a8d33007e34a4072923f1a5e0ea400784491a4a089ca238d1705da2742113c1351a66039491f8d2f0c4e00fc694800f05d2089c68e82cf1a2e406c181801d0c664e0451a85451a690b3e0088d22844f0ba401f8d29026a34cc91f8d2f0aca34b47d88d27069e0ea400784491a4a0114100901b1a2e070ca4386950e22460c9c08d34807f00fc072c23d026a34cc076825b219e347201fcd2301da04d46998083001e00fc1138d3502e21be42248d250bae0f2416780e4879334cc69a85d7055a349c205842f084610a46988d2d0bd234ac2018c8f038e0ec4045885f20950b3e00782671a3a112469282ad039604d4699808301da017c067887304623484885829503fa346416786c10509089e16194a881cb1c0c01fc00f0892349409a8d331a2e00fc6988d55085e34bc07282ed044d0396007805f01da073c09a8d330106033c1618d351a460a9c2248d250dca1b4c37186f7039e070c17683352346190c696851909fd00fe00784491a4a345c0e180e51a6a0ae4322803f0dc60bb437b833487170f247a140e581ca1a4c374803f801e112469281351a66348c176803f1a5e089e0ad900281cb003c2248d25026a34cc04180ed00be0b0c21880cf039240da007c56b071634bc0078dbd1a51003e1c58d2f1aaa34c48448d270ad6111c11e8d1f026a34cc04180ed00be15241cf834f08360e243878fff1f961c9c3598d21057e003c68b81cb20e250042168d2d1a56348c07285db0889003e68f8447047a04d46998549071634bc8448d27073e0d3c6aa8d3108360e243878fcb0e1a3da41778227001e49021c5c56b088e08f468f81351a66020c076805f0baa349c1da875f1a5a109c3ae8d29069e0e2c6908da3057e349488990711a62345c20d82f3207d0e2e68f81351a661d7469485490ad61d7c69685d51a4e0ed4223823d010603b402f881f01920b146928d2309be0e2c68b814727920ba47e18d1887170bcc1c58fea903f347c13c8427103e50023afc56b088e08f468f81351a66020c076805f0aca34a421890cb1a421d7c067881fa0e207340e48d171a4a346484f82f31ef215e432185d08ebf15ac223823d1a3e04d469982c51a4a348c07285db05d647bc7ba8fea8ebb15ac076875d103e01ea3aecd1f0ad6432c69084df1a4517562b581351a66175469685650eb7428469445d5826a34cc31384930c6a3d2c69483a9171115ae09a8d330baa4224697856b07760ea43a2cd2d0e0b3d2c69446f9808e1a122b5c5d5211234bc09a8d331a3e34d42a382b7088e08f469185d70ad5175609a8d331a3e34d42a382b7088e08f469386f90baa34bc1da8d230ad7189c2b5875b1fb61c5ca42822529a634946ab85791a99175669a86f91a4e04d46998d1f0a8e111c11e817d0e0a34742ea91e107621af469687610a36159c384c625096d1c160be909a8df304d469c8d32888f347c2238d351a4604d46998547056e092c2eb923f1a5e48640b88d170c4e0bbc11486bd0ec2440c2b58d2d076a3ec469345d5a8823472223cd1f01da348c91f8d2f088e34a48658d210102137e0ff82ab026a34cc125814b02e2345c17782230d721b9c8014447826a34cc125923f1a5e0aac2b28549075234b47d88d27088e05c468b82ef2905111e09a8d33049648fc69785651a5a3ec4693834f0752152415591991a3a07ec8564135826a34a42238d2509be348a09ac0ed026a347c13584e589ca0f2600f807c826b03b47a78d1d079234942ea823d05d6503c35c8f690df234d4878801f00f63d5c0b88d2f026a345a37cc0ed1e9e34742ea823d07923494a0786b91ed2348c17586f91a2e00fc09a8d2e8df303b47a78d1d0baa08f41e48d25281e403c3698d23234634b421181cb02e2434209acd2502b6070c09a45d58792349410f80ed247e219c040807d1a5e349c0b8801f0e8a345c18282f313a20ebc79e8d2c89bf1c243af8d351a3e1be469784df0baa106c2078d311a5a178c7a845d581da219c693875f1a3e41a48f488870e1e345c7e585d48df3137c91f44478e1234d42248d1f0df209b468e8d23088e109c78e8d2c8df31c2469a82c50266112468f80ed247e219c6978d2723d21c3c7e58d230556221c68b85d5a88e05c417491990ad3489468e444981da175403e85d505820734076805f047a099c1358d1d1a4634cc0418449019e34a437c84271a5a15a42b28d588df334d47be85450bae34b47aa84211a5e34ac31383a910de4afc2b545d58582073402f8019008a011c68e8d270baa08f41358d231a661124694834f0ad234b4a008d350bae3a1a2eac01d2755112602f80ed039a020c16080cf084634b42188d350baa10a4695842f1a62102c2a78d230bd2098407284491a5e42246938403232a0ec45b944498c4e0eec28284490adb1c9c3ae856c87930f2422345ad87320d5c693403f83860ab401f8c5501ba1aec0ab825f1a3e3f5c37e86d7066a0b4c32185d31e6a34840448665081616b469a82c30b9d00fe0e180ed02fa3554844905f00f6) (ReplayFast.packedGroup 6 0x75c69282b52002403c2248175026a0ba40a2444980e234b40078d170396346c0ec8d310a1234bc29183a3170104d614e8d1f016e417c0408d1d047a4882007c0711a5a003c68d80e3081e04d469281d31a3222840a9940a826b01c4696800f1a36103c0718797026a3152007c0711a5a103c14e8d1f001e07240e68c551a32349406f87a481b70a3469040719a4601c462a80111a36038406d8d33053a347c12581b3019602dc2b4845f0a06207c0a584491aaa356469281e70d561b9417594850aa20c726acc14b0a06004468d80e1053a347c0eb81d31a2e03dca584d558296004468d80e10366217ea3086b8903f02dc06d807118aa1a46836905f0a8515a62e98449853a347c0388c5501b634cc125844904e215a2224c0111a36038414e8d1f055606cc05b905f02960b4c36986d51fda403c35681e7089234c42838d2f02ea345c1778eab025d11260ed84491a4915a606d807118aa02dc7d890cf0a85036e0388c550022346c14e8d1f1a460aac070807118aa422c68e80111a360a7468f80db02a6345c0eb81d103b2217c6928d191a62403c04394c121f5036e14e8d1f0d2234c4a60881f010e002468c81d103a6345c69280db05e615a2348c69103b2345a348c1d51a32076c692829d1a3e0bcc81685698d220a7468f807118aa422c2b4481f80e231548458d1d053a347c02d81b301621a1c7b48fcb10be207c68b485f853a347c0eb8d2505d6489240fc07118aa422c68e829d1a3e016c0d980db01ee074c1138d2481b70a7468f81b321cd01c614e8d1f00e234940eb81d31d0e345c68c80db1ed242da06dc0711a4a076c69881d3039a346c06d885f1a52207c68c8087053a347c02d81b3114202c23afc75f1a55228614e94bf1a3d217e0388d2503a6346404381db1a62075c68b8e87053a347c0d9841b20ca348a038c0711a451d7e1af90f080e31d7c42f8d170396346c06d81d11a32021c0ec8d3100e234cc14e8d1f0366032c05b82491aaa079c281845f053a347c15a805b0366174c2f18f6f1a6a22843674d5590be345c0e58d1b01b6074468c808703b234c414e8d1f056a016c0d986a929821d523afc75f10bf217c14e8d1f049a0a7468f81b31aca094606e8d2280e30a7468f82511aaa036c68d81cb0392073468b8d191a4a0bcc42f8d5920723da4002867300e135566de829d1a3e09440d98d671a5215241d6943f056a34947438d551f9e01ca6b3c85f1acd3a1e0e681d71a36054468b4d67872234ac14e8d1f04a2359c6988dbd1d0e3f447a58d269d0f022c14e8d1f0cda19c434690fb1a4a075c0e98d17216e34626dec29d1a3e09440548d67298234c26b3c29d1a3e06cc0ec81db039e345c6b38d249b074bc46954d67a45e346a40fc4171b350a7614e8d671a3600440e5881f18a91c161dc83ad0e09359e14e81df02a6345c0eb834a853b348c14e8a3581c20374410cd1b0022315214ecd670d1a0a743698671146a31540088d5506951a562e9845e889307640ea8d1701ee442214ec695053a11244108d1d1e4a348415490409043080413488211a6618cc69a4d558366075c0e98d551a2d359e34a829d089219b43678a3518aa00441338d1b1a4634747928d211abf0aa414a907c8c670abc3194a35853a28d469982691a46347406e9462946b348c06580dd2222384c69383ad0e8b13ec6944695853a28d462a869504d2348c69980dd1abe19b48888e131a4e0efc1d687449abf0ba43468d5922491a5668e86951a4501c6035807101be0ee41d68d2d0e0b1c146934d598396072468b8fdd1a311a5651a8c55006e0ba422480dd00d619b434686951aae349234ac1cd03ae074c68d86951a2d355e06e82ad291e0a546af4a358022449214ec29d1aae315451a813d016e02026abc29d0396346c0b18d57053a072c68d80db03ae349422480c900d619d436b8d670466510c1008d211ab234726b3c29d089204f44634d57819200dc68e8887840208d214ec29d110d25260ab8c54853b02dc00e807d1a2e315414e8d571a2d0a760ab88871a36073469281c901ee34642248c3d03f208041048d1d1a420c7c4a481b10d4e190414e828528ca1b0a6abcc550892036c0a888870402082468e8d21006e01ac33686750d1a1b5c6ab8d251ab3489c6914d578366074c6aac0f7026135361578d22946b02dc0648eb2889328d42244c5b84c2348a51ac23d016e03248bf44498192315451a8d332356112251ac26518a9221e06482348e1b1d1c386485f82c6346c0e5881f82ae345a3afcd1703961d760b18d1a8e07107420c91888dd3107c1358d331a460abc2eb80e1215245ba360cfef011246c4690469fa33634a234ad04d1a311a4e7928d20866b1bf419a46338bae0b4a2eac2e9047515ae03e8c548acb075c0a444df9a5a3cf4694444984b23472223c23d086e09ac1348c551a46360c68e8037088e34a41d38f4d0cda19cc80886ad08923bfc2198d1b1a62058ca5744499a460b0c2e585791acd111e01b8437086213ec2238d270af20ecc7a6866d20221c041438d2110a634ac647840d06a20f2a223c2c30862172a1e4cd27069e3a1a198c26b059f348c6ae8d328573007411a41e580ba004468d81b702a6103c07182ed059e0f243498fed0dfa1ba43559207063a079c0f285090572021c05882ad1a450ae60d7869f1e5a)) (q (ReplayFast.packedGroup 6 0x356602d800f0af20f3425d8e870c1a16246ac4e878c9e14026dac5b10e16041468c8087014e06fc06d8d1f00b600b40838109004a008400780cf16da1a2438e86d50d3603d40158d311b6a34ac25e91b9063e34841478dbd8af20f341a98a649b6b34646af8d6789a60f926afc05b0af2162c6acd36d1a412db66ac8b6d1a61356600790f11a52103c6968d59082a34aa6accd5908aa115c98d85b909fd1b562d8870b020a34640df80db1a3e016c04380a70162472c0168107021216c40828d19037e021c05380db1a3e016c38580b1004a0084007840b019e2db469886d51a5a03bc6918c5504920b4c2e990f11a5210546958d598b96173c2c38d558c9e18325b6c41b14cb43c4694470b8042009400780d100e2033c2138d2c8b63041468c80db1a3e0084012800f1a6a16c40688071019e34b42118425084234a46988d2b097a1c2a386c579051e3482385d1a90e1a1c2a2d8cd35020a346404380a7037e036c68f805b0e061a1c3a48fcb005a299469885b10a960e5469445b18c8a036c68f80a7005650e42bc828f1a4242cc17485b094cb036c68f81051a32021c0df8703005a42ec694854b243622467188d228b63041468c80db1a3e029c015828f1a420bac2d844df8826107426f45b1837e016c043831f21662b1435c900f0df640042d88336866b1a1c37e908c81b7528c17e8d250606041468c81090042009400780db01a201c40678d2d0842109c2128d2b09b234d4698865f097a19145fd40db866a34a402e81051a32528c17e8d25037e041c08483030c1a0ba404380a701b634d44488d2d081e1a1c37e802b211a34842c492e29123041468c94a305d20bf469283351a52036c69a8021004a003ca00945281b701740df8087014e00ac20e86870dfa423406d4335820a3464a5182fd1a4a06fc084830305d2021c053802d21e20e441cc8d351a56102c211842f1a5a34c426c865f00e212f43228891066a1a1a450c86d0799217e36b8632856309a468e40a780560a9c15880a704750ad600880ef00ee346c6918d2d02a6176c1d28912814f0b7c1748d4d1a6a217c69482b5056202ac05382a701ea00ac11a823d1a460aa41568d211a4a162417e82ff0c1a345c0868d19114231541358267225922860ab812f212e3da401b86731a3a01cc8d591b290bf217c6a68d3490bf00b48784137826e3dac4374821874e3ff462a42b5854e00ac1478d210552348a158cd1f056a349415894731a41207e32885890c191d1e4298d208e4b00bc1ca4705801e05222b4c05900b6428c68b44e39a360344691806701e605440db82e90586003c12f80f7025e3da4339807328c61c1468e8403a35634ca07bc0f5033603da186c24906190e360088d1b1a5e142c21b84db0a460e4421b84311a560e641ab8d27080646541d78b6c856f347c0fd8d2923ba1af48078fcb0e22107415b854b0296016c0088d1b071e0e3400684e31a6204d4696807107461a1c8708d2e89c7004468d81bb2002129e0708d22853b348c14e83a98752094c68e43a99e9e02e48d582471a3d0a7683485d30022346c870840f00e2017414e8d1d1e9e3e0405c81752356345c68f82d305de1b4c367900f094d0a7683485d30022346c3408d2b081e01c402e805f053a138c69083a91a6a152c68f826b23610ea605c842b0b164e24a4b864f28210a762158093081e01c402e800f019e0a7468f854b1a6a0afc7e08d20853b003c43982c31a4234d40448295269104d685e8d290022346c21280ef026a34bc870851508be0ea48458d1d1a46094c0088d1b1a4603842f18d35055e10748458d1d0ba603bc02e805f001e0a7468f88731a42138e044829520090a7669185e31a6a0abc8458d1d01de0a721d4cd330752109407781351a5e14542f3845e8753017c21280ef001e020c09a8d2f0a2a117c89c84fe826b03bc21290bd1a52004468d805f001e04d469980830752033c69180e109c636d416182bf1a4a347c69081b901c6152435986b9201e1ab436981e7289a140c34a44e39a4634cc0778d291a6a175c2718fb1219e347412b83c889c734cc6948d350a8a348c02f80ef001e138c43982671a42347414a8a6489c734a469a8d231a3e352c13841359a46422c68e80ef084a42f469480111a36038483481351f6208f41358d1f053a34d46da85e31a4a117c0dc940f0a06217a14ec0111a3607ec070805f001e477435c900f0d5a1b4c6af82d31a42533c8c585031a4a06e40f34135a11634740778425217a004402f800f026a34ac04980cf04a60a7469a903d08930b041a5429d802236d41a541b39c7a0e1a09ad0bd1a52349c1ce90690022346c070908b1a3a03bc212805f001e094c09a887304d6348414a89ba826b34a420a808b00ba004468d8d1f207a34d46da8d2503723f1ca0740e38496348a038c0df01c62082007c00f1a52032c1cb400f853a347c0078d1703ae349415a80711a5a072c68d80e3026a31541d3840f0886152c0d98d348887093433041b380e234b40078d170396346c071840f03a2346404381b3053a347c02d81d71a4a0ad43aa872503b234c4284813518aa0e9c22183e72086174c0588747019603242a485cf1a66190c92384e30aee12ec25e823d1a56412433d80391a4d04d614e8d1f00b601c4696800f1a2e072c68d80e3081e074468c80870366) (q (ReplayFast.packedGroup 6 0x33c69680ef232231548878d1a814b28d41428d35066a347c0098d17037a039469480f5005a003c06682c5057e349469082f3063e029419981970836105425d8d311a560f942e28500850b0cd468f80131a2e06f404380e51a52029c2a5841d0726348c51a828508863154179830d1a490e4e0728d29066a347c2a580131a2e129c1778392894f004c68b83351a3e0bbc221c0e51a5210740098d17037a029c04383351a3e152c4488fd48727039469480131a2e03d40108025001e034403880cf1a5a10942108d310f4634aa19ac251066a004c68b839305760b046908d2505da0cca1c9c0870026345c0de80a7066a03d4015823b05d240321c2c4250a2a13e219ac0e51a52004c68b8021004a00ac007840b083a103c69a8d2d0586500411d80cf01de138c62a43338026345c04381bd014e016419a430d857a348c6908a35049238da072c02d0732039417480131a2e00ac066823b05e30bbc68f40e5872610bc69880131a2e102c0e284231a5a01c407a80a7085234ac0458fdf029602ec00d807b129102c6058806e81b7092418680b1800a088a01fc013007d029634e86fd21f9004e01680b11a6a299400980b11a6a348c1618d1f048e0b1469282bf1a42437400980b11a6a0b0c68f805b020a34641628d25057e348418f81ff1a4628d405280cd010e029c07a802d0d6a403c7f4869720020a240cb84150af2036a058c0b11a45036e25d83e51a5502c600980cd005a12fc07a81051a32004c06d8d1f0582349415d8d21063e029451a8087014e039462a8057083a02c434d819709761bec12f83331e66190c3228d2d06963d1c69840e58026036c68f82c101c9036e00980b90036036c11e82490ad50a1651a854b1a0234747008d4b1a59036e01684df00b628d40528013020a346404380a7005a1a1c7e580db1a4a02940828d19010e004c066802d073234a42a5921a81b7033415e8d2103fe477425f40a58026033405c81051a320424053802d0042009405281c1036a06fc6988d1b1a4a3d8400882c11a6a31546918d1f04920e64694866f1bd60eac1d084e11a5a34bc693938302e60fe426b8d62802700b400984bf088634ac1788d35094e0094010800f0026033c06882851a4a036c68f805b020a34640438109014e00b42a5841d09b2346c0da8687070a3f543a48d6705d215e42db8643068d110e1788d35094e0094010800f0026033c06880db1a3e016c0828d19010e029c01584190886190c25e8d290a96136468d81b50d0e38dc3a48d2110da16da26cc0d100224644798866f18a9110e2218d29097b004c1c9444385e234d406d8d1f0a9612f2178c4a7004a00840078013019e03441428d2501b6347c02d81051a32021c0848107014e00b422184d90af216c469582f116da18342c483471a420ba40ff8feb0d6a403c7f4871920020a240c88dbc85e3003c14282f11a4916c62c382f10c1913662218013050a4ea469244bd894e0094010800f0026033c06882851a4a036c68f81051a32029c20a84bd1a620e140da8d1b00224644798866118a90e1602d80871faa1a1ca1f82e91f960e1225ec08703823f5417483468887129c0128021001e004c06780d1050a349406d8d1f00b6041468c80870212041c053802d0ca219543068d310382110c6958417234a12f434486cf0e3a36f42e585d305a6348a25fc3991a51129e06d83371a3d110e2c38d66866f091c69142f18ca20c041a34013850a349406d8d1f00b6041468c8087014e009405d840b04a20bc40098d29112234d48428433085a0cdc696401385e208f406d8d1f04a2004c690840b0176016c0828d19010e029c2178429086234c46958d35038212f4344871d1e4638fc17ac24d18a90bc606d8d1f04a2004c69081ff0816016c0828d19010e042405382f11a5210bc21484311a6213646958d35038212f42bf86871fee45347e58547144e3fac6998573062a307a178c2f11a5a036c68f825100263484205805b020a346404380a705ea34d4219842d066f34c469581c1104241fc80042f583fe102c0828d19014e006c8ee854b0d7a38dc38881c1066e34c41a9842b1a550bc612880131a42102c05d82851a4a036c68f81051a32029c0128423210a10946948d351a62152c0e08e3684a30bc41288c5485e300442538d1a8027102c06d8d1f020a34640538013038206d46988d1b086610bc21280111a6a34a46968c550a963cc422140138816036c68f805b020a346404380a700361a1c80086891f963ffc38e82f11a6a0bd421484211a5234b42a58337002622448ee4337881602ec1c48787074631547ac807a85eb041468c8087014e102c06d8d1f00b61a2438e82f10056453414742f1881600ac2188433085a34a46988d2b097a0d4c450428581b6347c02d81051a32021c05380f5005606fc2d8870b0daa1a6c142840b086210cc21686891a5234c4695871d097a46e41a9831f0e1a0f32142c0250042003c06786d50d3616c438581051a3206fc06d8d1f0212041c07a802d00562db46da82851a56357c1478f631a4212ec7164285805a16c46da90f11a521c2c0828d19010e029c0df80db1a3e016c0838109004a008400780cf16da1a2438e86870d8a1b5437d869b01ea00ac1a98d59051e174469086430c9e07fc18f8337050a1834809819705ea0bc4293859d097d) (ReplayFast.packedGroup 6 0x3ffc1c342f5859a4ed2019cd230bb628d421884291a6a34ac0198201041234746908257231d00ce2148d2b011610bc69884311a6a28d4009823b046a08f4166803318aa004468d86e928a6345a019c3bf00650b360e281c7299500ce02b808b055e102c8259049232a00cc1ab8f6681ef348c12f8163299a0ba451a8013001e0244a2f8d2505fa0bfc17b8d17216219b434680f7025d0a66336868d1fba0392143c2091f2234920acc249055628d4009800f0ce2403c03980db02960564142c2e9028109462958540845700dc1578a350cde01bc68f866d00c6404400782af050e19bc69088731a3d065e07885e3084e41ea096cd231a66178c2138437025a02e48c880ef1a3631540cb8d1f04a2348411582ab02c628d41748f17215508ae6918d1b18aa347c1158d1700261c12128cd23086e34cc09691911a3603bc62a84270bc6065c68f822b1a2e004c00790a51a460aac12f8a350b4a10dc61e8feb1eca403c36982cd053244da115c2ef0f29065e691825f1a36058c05c8a352356172c68e85790d7e3c942718d57299504b669185e3084e003c0968d2f032e08ac697805f00c2019462a818302b234a41d587c4832f28d415382c5057e0b0c6928d211a3e0bac1238feb201e3f6c369866d059a0a5468e908b18aa05a403983b707561d6c693412d8bc6109c22f8d23146a003c28a851b1a62346ca6081bb025a347c02d8247032e08ac16282bf1a4a3484175904f240d08ae2e591d3019d065e02f80610267365462a412d9a4628d400780630586384443982690b9608f47f0410d8026003c0a140afa0220b0408680af1a41043620c8d230116004c51a8f2505fa15a468b8755037a039689d8d18815f15fc6918287015346ac68e40a788320174380808b014e34843d484bb1a4628d43aa81c3037e345c0d18d18814f0d4c20c8fd90712152c68f805d01160aec8d891ab1a46356c11e8d1d146a34b43aa8f9f1a3610dc8c8870100c6003c0e38d31084a21cc69090c30f51029600780630cea1b5c04180cf0586348c69a8a3504c618ca01fcc55015202b405780a5007e004c01380190052024c695841520ba34a2052c0631a7900fe68d8d232492346c62a840b001e00fc32a84ff001e448c85c403f85860b1468f910f1a49004e0078025004200b40098d1701ca34a40528d190216043401f840b083a106c20a840f1a6a34c46958d2d099a0f941ee85870c1a193c7a392171a3614542298d2f05860b140aa8d1f1a46349409a910f18a900fe0098d17014e03d40108025001e00fc698822b026634d41428433019e04b4696919101de346c6918c5502a2480a096c22b007e34c40998d35050a065c0098d17014e03d40968d1b036e0cca096c251045604cc69a8285007e34c40cb830d1a3e039469480131a2e016405380111e62315469190af05ea1c3c3888fcb0cee036c096807285eb03946948f31026634d401f8d3104a2004462a80131a2e029c02c822b032e0a14857886f1b0234aa128c30d1a3e08f41288d1b00220bd2128c22b026634d4142803f1a62065c0728d290026345c05380f5003606dc3cb83350d0504ce69180e51a520c3468f854b007e34c411581970026345c0538021004a38c409981b71a3600448898c551bd634b2115c30d1a3e039469480131a2e029c2218251094e34d42a5822b1a4a0af46918d211c623ae43598d2d0d7a1c448d48d051a563cfc69344a7861a347c0098d17014e03d416282bf1a4a34840e182f320cd110e1868d1f007e34c40528d190026345c05380f5099a34ac0458251088634d41628d250386414a221c251014a346401f8d31099a34ac25d830d1a3e039469480131a2e029c2a5822b1ee634942bf82bd1a410cd60a5807f18a90c3618682bb1a4202240538d23146a004c68b82c11a4a070c07a83350666346a19ac01118aa0c346918a350026345c1608d2503860aec6908089017200fc69880a701ea1a0c0a5907902b10c3601f8d310026345c05380f500420094015800f032e0c3469a8285086608ec06782e9201a06dc0e18d1b1a4a19540fa84fe861b0cd4186439382ae01ca19ac33518aa0394694802b1ab608d219ac0e51a5200ac1988234861b00fc69881970026345c0108025001e34b488984251a36033c0db80ef18aa054401f8d31014a34640728d290026345c05380f50d0619fc04583a11a56349c2668f3e832f0084012800f01a201c406784251a5900fe01581971a3e00fc16085d5032e347c01f82c10026345c0e280a51a32043408580a701ea00ac128900d0112022c6908d2b1f1e08ec2c682ff0c1900fe1288d2501ea004c68b803f24823fb40cb8d1f038a029468c810b00b2029c015900d240e348415d8285047634d418486210c8a22220cbc1971a450a1601580890116360c69041978026345c0e280a701ea28d40cb8c550022346c1428d35061a0cce0a98682861b00ac044808b1a4234ac2c592e2850b28d40098d17038a039469480a70a9638c40994197946a004c68b80a7038a1aea099d11f287a0e3a052c0131a2e0cd468f82ef1a46029419a8d1f01ca34a40098d170042009400781971a4a0a14205840f0266033c8c88c550f2a346a142cd23146a004c68b81bd010e029c07a900c832f029451a83351a3e004c68b87a501ca34a40098d1700420094007840b081e)))) (q (q (ReplayFast.packedGroup 6 0x3ddc80782950da634847b782bd1a4907960068d330106017c02c8d2d01de003c0868423019e0b1469282c31a3e0afc690823d00263fcca61410d80b234b40778a35047a003469980830022346c02f8013001e34a40f2810d1a6a109c06782c3057e0b1468f8d211a4a02240ff81b923da105420d8d2b1a6248147f98d18821b043469480591a5a08f40068d330022346c2eb82af079241b40a581351a6206ec0988c890665043602c8d2d1a52079451a823d001a34cc281810d029641b4693839f069e079c69a86330e0e460a0f3c00d1a66140c0f280ef146a020c02f800f084e033c15382c3057e347c69086b3201e1b4c34a82d283cb03bc0068d330106017c00785490a8a347c69a82c320310436694810d1a2e0164696823d03ce21d40f241e7883604d469841e58022346c0f28d25055a01740778a35001a34cca6286cf026218cc2e992eb1a69079602e80ef146a003469980830022346c02f800f1c0a421469a85450bae0abc20e81310da21b3c38c87170eaa16d40dd81b50c8634c468c8f45084a485c25d918b1a561ea4690410d80220d2c0088d1b036e016469680ef146a08f40068d3300be003c702810d1a3e09c4a5f854905de352c9f88fd4821b003c02f80ef1c0a08f40068d330106004468d82c11102033c69884270dd234d202cc23d0022346c02c8d1f021a345c0db815303ce079469441e7801a34cc2ed8a350022346c11381e70d5e1b5ca268f6f050e3482113c0111a36142485e8d3083cb016468f80111a36043468b8153036e099c51a823d001a34cc041805f1aba079469a8d25044e14246988f6119920ad2113c3a5081e079c3588f5c821b043418680111a36003469985db146a08f40ba8d2f0776189c1138d290ada310a113c00d1a6634bc1dd84370022346c85e8d310a4610440dd838d109e21340d9cf331a6901660068d330bb608f4009800f0556016468b830d02621b6439591eb1a5e0eec7ae8149230e050a098ca3505a501c6155840f074a15247ae87271ffe403c8634059855628d411e800d1a66004468d81b700b234a420783a5247501660088d1b036e0aac02d800d1a66176c51a823d00b2402c2068d9a80b3022c6cd400d8022346c15c8d1700b206dc1138d2d00e2003411e826b04da348c68f8d1d02a641a417792250d72403c7e58f690d5a1b4c097833305a6002421c8686801b089c69680710022346c15c8d17036e01646919069050a34d40068d2921e20e4400f90bd1a5601fc69891a50a121aa47c4400d8022346c15c8d1702a6004468d82b91a2e089c69680711a4641a420781b7001a1fac7f7839b05d2349c43380b904720bc2006cd2320d20ae468b82271a5a103c0088d1b036e01c471e82b71a5e0a1469a86811a5610b40448009001a348409881b3071e0afc2c58fed0736172c3558d27053a474469885091f110ade20781b702aa0e8c17a800d0fd50a166919069044e34b403880111a360ae468b81b700b2104c2ec82b71a520a1469781550b66310a142cd29044e0a1469642f582aa0e8c17a42b7844e34b42098d2320d201c40088d1b0572345c0db805902a642f4698850906661abc35486d70eaa468c0448009048e34848148d1f05d2510a113cd230a9e04b469a82b91a2e004468d80ef02a604d4698841f211634740db805900be003c51a9069056e0cd41358d1f05de4894113900f1a4a3814800433581de0e2a15bd069146a153c0968d350572345c0088d1b02a604d4698841f036e34a415b801d008e38f46938d051a3e09ac36082e9046d0cce51a81e6856f153c0968d3521163474077807b00fa08f413582b68663004468d81bb1a62438409a81671a5d0ae6009800f02860ccc6968011066234a468d86811a560ae468d81bb036a20e46984333866234a4009800f0292461c0ba8d2f0296153c0088d1b211604b468e8d35026a34c40dd85071a4628d412981e7056e1aac7ff834c8663004c00781490022346c02f90bd1a6206ec15c8d2d084651da15ccd23061a41a40088d1b00e2004c00782b91a5204340a590bd03ce34c43548391029234ac8d2856906950ae6009800f05720e8c8f58d2e85730ae4186c0111a36004c284850b217e34c215cc0111a361a046958013061a349c02f80471afa07e48348437001e0cc4807814902860ba40ba82b920aa347a198c0710026003c355946f03cd0c36009800f23d60e6c0088d1b0d0234ac207805d20d201c4697850b02ce0c340f38d1f0d561abc35482471c121b5c3aa82d31a6a02242e98746861b004468d8d2f0a161a04695839b086e0ae217ac1b703650ae6008826b0126017c00982b904a634741008f4f008a00c405c807f06ca381c9098180857314944fb42858706348c1d48d290572347c700854b1a3a0a148f042b98022346c2ec82af0b4a103c02e8071086e0cc48d186d7057205d468b81b70d0e17ac40842b9810201fc05c82b8816334a468f80b11a3a07ec17a8d3523ba0a168078e2e81630aac02e80710816380469a842d086634ac698808b06a620841868013001e06ec0e28d1b1a2e004462a886f0e1e1c447e5867700e602c40a5828485eb0aac2168d2b086634c4410808b00e2102c78e8c55006e3bfc82481bb1a35082669a842d1a5610cc698882106a6022c02e8071081608041048d1d1a420aa417a830da002) (ReplayFast.packedGroup 6 0x340378c5480e3001c6968033057634841618d35019a003462a84fb1a4e0e440388d2a80df07e433a86d72345016e01b8255052a519c037400780660aec69082c31a6a348c51a800d18aa016c69982630bae001c68e90ff026a15e42bf86d31a5619c46f291111a4d001e691803300b634cc052800d18aa098c1618d35146a0e446948633075a1b5c00340a58402348c0068c5500660aec69082c31a6a033405f8063002634ac2bf80a52222349c029803106ae0d746948597075a15145cb405b80b6418c694405b80660aec16180a700b634ac4148de480b700cc15d8d21058634d42bf80a71a4628d402d853b0d7d029e01982c31a6a0b0469282bb1a420a9c6918a35001a31546938039074202bc0548d2b014e19b412f806e815f28d40068c55047a09a40378d1d0cea0a5490640a9801a315469383a100660aec6908d23015248c4a688d1c8153003462a8d27074200e401982c31a6a107415d8d2101120b0469282a71a46517c68d825f146a003462a9049059a36a469892331e8d016e006825f18a900ce0318d23001a315400780331a5a3fc469580a91a52097c02d40a9806634b4031800f0846033c0148f3c80b700cc69680631a46003c1e2805b1a62109443980cf1a42020c0968d350afe02a4041812d1a6a34cc2128d23001a315422f84e104560ac43ff40a9810604b46998d21146a174c87f85931a3a09a4406405b806634b4691800d18aa004c007805b075a0eac699812d1a5e34d405482cd0376071468d8d1702e60502054c2af06a610540458a35001a315402b90011ffe0e3c1578a350116003462a80570d121c7488d86cf0cda46ac68e94630eba0abc28d82d30ba6169c22c83e70795016e20a808b006634b40318d23146a003462a805b1a6604b469a82af015e412401b80a8815f003462a8013001e0b340e381c51a4a345c05781410cda052c039405b9a4628d40068c55001e020c06784271a6a217c003403380c6348c51a800d18aa015c007805b1a66020c13185db077e033c20580331a52357469a8209086610b411d8d311a560ba4166808b01ee345c17e91c91a4903de09b886f00061c4433b81f880b7016c6948d23001a315400791ab1a3a00dc12a81f90cea1b5c6e880f7046a082470840f780b634a469191ab1a3a003462a8255006e07e433a86d71ba234d451a84470ba604d469080f71e4904d6154813481ef018c0068c55001e21cc07b8eff1a35016e6918a35001a315402b8013001e46ac85e8d1d1a6200dc12a841100b634d439282af04760ba416683911a56022c33281e51f79016e007843100b507ee1fc845c83f30e9c7a641e7886e0ecc6478c5f06a23d342d3866d0e020f2a0f2c14b021b050c68b40e3a992346a038c57f086e106401c83b3191e0dc202dc06521a6033a02cc20b046900461d68660801b016c694800d1a66004468d80591a3e152408680d101de038c6918d2d00e20aac20783a5061a354ca1f410d80b207946918d1f00b6043469a800d1a66020c02f800f0496079c0678427016234b20f3c00d1a66092c02d8d290a92043469a80111a360afc1628d211a4a1acc7ba8f6e83cb0034699810d1a6a020c008805f001e348c2ed8d2d084e033c162834a8263011c03c4059821a34d402c80111a360b0ca1a91b127021a64a668d21003a347403e808900b634a402e800d1a6603440778d231a5a0aa414a8257081e4d3202dc10d1a6a016402d81311a3e31749c04131801a34cc691805b01de34b42ed82ab0496079439486d7026107960068d33021a34d4691805b01de34b42ed8a3508620e641ab835f1a4e34ac1d8844480b7043469a8431001a34cc041805f001e033c0088d1b021a34d41628d2503720afc69080891a46003469982c31a3e092c02d82a7146a016419a8d2d0bb63dbc3678755081a1d7a086c00d1a6604342a28d290a8e347c02c81e50172317411a41e5801a34cc02c810d0a8a34a42a384e51a3d04d614a82d0821b04d4696800d1a66043469480591f62349c1cf805901de003469990cf1a3a096c4fc4135821a34a400682ce821b04340068d33026a016407191811a3d04d60088d1b085e34c42118d2d0a1201642908a2a821b00346998c5b1a4601640868d1f18fe004468d81e51a62079c69281b9026a34b420981f8826b01640778081029604d20fcc00d1a66175c2d280591a5a17a4408880f1e65079e0068d330bae169402c80830022346c1608881046634b42f494cd0ad2104c0f341e5801a34cc2eb80831a9a169402c80111a36017c007841f0376079469282c1019e08cc07785691a5a17a40f3c8111e65079620f86451ede16d438b86ce821b00346998d4d0022346c0f28d310376079c6928d23146a175c0868f6e83cf107c0068d330022346c6d68d2283cb00346998d4d0022346c0f280ad037206d46928d191a7236ba0f2c00d1a6635346918a350bae04c4086c05b001a34cc041805f00261b4c367900f223608948f08d2b03f234741af804500610166691823d001a34cc041805f001e28d402c8d2d01de043421180cf054e079469a81e704ce347c02d8547066242f43198d310da61b5c20f900f223a1a1a0f3c00d1a66079469a808300be016469680ef001e043421180cf047a004468e81e70892347a0f3c00d1a66175c1538a350022346c2a381fb044a)) (q (ReplayFast.packedGroup 6 0x456a02dc5992605015e2d385530bb900fe2d2882880730f5c2ca4033813a02e40758f8b051d004e2009047080d003e96a8646801b18243008306801736640ad816918d10026162919e800f001c758829b1cf9001e14f82971ce500161fd809f003e4a52001c5c70b9e10b42ca400180060ba40058d1f0002348c15486928007001c68b800d18aa000c68d81510002001406880131a4603cc15782ad001234d46928d29025a0eb414c8e12801752fc00040038002003462a8d230556347c005825500063472005c0011a460ab469282a91a420aac68f80ab001a315400591f30cd9002e0029191001a315469180091a520e9c0038d1701a20e4a004c001055a34941548d210556347c00280bb1dde3c92000c005000247d4000800d000a03cc0048d2b0016369a004c0071a2e003420c84170011002e0038d17000a0034207841d083634b48c880099a6a00fc6984003800a02e4100823d046900060068c550002097c6914001800e345c0068c5502ae00040038d17037a346400480132275000600480011a3e002c0038d17000a03440068c5500ae3ef400180371fbe3474174805a8017004c04380e48003003462a80071a2e055c0048001006619b2000c337000a03440068c5500d6003c000800a80671a340038d17002642dc072400f800a001c68b81b71a3646440e28d3101a2003462a806d00e6349c79890c51a51002e69180071a2e00348328c548013348c019800d18aa002412a824900de34741008d1e80130014068800d18aa015c0038d171a4a070c0049001201e3fb43aa866d006602ec0078d270072347c1798d6501b6002c03481f90e8900e6019800d18aa00e401b8d1d00b7080400280b9047500e60038d171a4a070c0068c5500ae001406880091ed9003e0068c550072003a004c0331a4a001c68b8005016a003462a80130112022c00080091a4234ac02d8d1d040643e4693806f001e19b43468157221101be00280b9001a315411e82490466347a007c00501a2003462a8013001e029c035919101c5016e692800d18aa001c68b8157001a315400480071a2e070c00280d105da016a019c0331a49016e0978fcf28c500ce01980871a32004c007819a8017001c68b8005001a3154009800f2322002a019c0071a2e070c0068c5505d21994691401184024522005cd1b209a530a003c00501a202e405a80b3001a3154009800f0292050c174814b1f9a001c6948d230016347c17e830305f63494156825f216219cc33a86e70dae0c7416980111a3a08048a48d271c2e15442014011829600346ab8c548017348c0038d290026003c0a481431f9a052c174800501a202ec0068c5500ae092415580110a9601bc69a8d2d01e60e9c0f8807100e605643368fdb06aa088c27f800b0caa400469281bf2985004669182ab001a315412480071a52004c007814902863f340a582e9000a034470b82290022349c7ed8d330cda43aa003c013001e0014006800700e251fc07940078026003c0a18005001a001c8c88186800f003421b8013001e050c00281ef01e500160068c550026003c69180331a52029469680a9000a10bc2188d311a6a06ec0e28d1b1a2e001c0388d2f077a14146674007815200cc6948005085e34c40e28d170026003ca374005806634a40068c55000e347c05480051a2e070c692800f00ca462c69080ad0cda3f6c44c4005814a34b402d80331a52019469180071a3e0aac0068c550492004c007814905d202b43368fdb1fd6088c1148d21000a02441c884fb019e34ac69382bf03ce34d2056c0a51a5a00cc694800d18aa348c0038d1f0492029c2d640a9814a34b402d80331a52019469180071a3e0aac0068c55049228d400780a91a4202b469380390766029c824866d0116002c7ed8d2b044610a48c582eb1a4902b60198d2906ae00cc6948399001a315402b8d23146a001c68f82ab006634a42148d2b049210bc69891a50d9e0294696843122f634d2054c0a51a5a016c0198d291a46001c68f82ab001a31541248a3500ae02248008671014e349c1ab90f10365029e01c83b31e99029601994c680b71c0c69a869f0067004c0078033015a016c0a18fcd029100ce009800f00660ba46d88033000e0bc2019c0331a5a003462a8d23146a001c68f82ab049201bc008812d1a6a19841d08d2704521af437f940d1a5610846f281fb0af24392038c173028501be2a58549025a34d202dcd23000e347c006813280670e0c69180071a3e0aac0068c55049228d40078deb01620e9c2078d350066348404882bf019e018468b806f0f62016a037c1c300e23492019c0071a3e003462a8d2304920aac20783a71bd634d41c180b1002607fc0198d25058a01bc0388d1721da023c0498d191a5607040da83531a62346c32a917d275205642bc86c30e360a240c883cc80e30b1400781bd1a32023c8ff80ce80df001c68f8089081e003462a83a71a460aac1248a3500b7015c8574033800e347c0ff8089081e003462a83a71a460aac1248a3500ae004c00780330eaa4004336900f00e6088c0a582f3021900ce0068c55074e348c0038d1f0556092451a8013001e070c68b803304463f6c336946f00e500ce00382eb1a3d001e0068c551a4628d401982a7058634d415d8d21000e34b40388d29074e016c68e8d5d1a6614ec693803904be) (q (ReplayFast.packedGroup 6 0x18c030805f0042005c090851109461ed4005826f013a1ef43e487c51f06126427045118042005c0908665105d0d960ef851082cb19441a540658046018c02f8065018e0594332881504ea09bc02f836500c60184419853b069a123a332c05f06ca018c03084a304ea09bc29d848f069a1f020b2c065018e008400b81650241128e18d87b880cb505c030805f09460194258818280cb128c011806500c6018402f84b900161ee43e2827504de14ec03944a380c2017c25186650f8a12d400546658946008c032806300c2017c336807300161dd433287b88cdb128c25a46658a7609ba251c06100be07cc0bf4023847a008c2514661a46e2ea409646438fb61f5c3ef926d0fa117a612c824d1cd5008e00b80230439128e2f4824d0ff908fe257815482cb12ac0aac06100be07cc0c24135826a31ec0b28155094608fc63e46338c761e122fec59d1bf117a602f87fd0482176e1238ca88baf16642d385dc8bab31ac303914a84ab095465e40f981f2341ca0f8f008b7b184c30a89d88717163c2ca82bf28d903e607c838b19f916de1bc91fa8b6b03b40be8867092116ce2cf91e68b630404242835c8b5b14bc100853e834b06944204597831e44aa2c6c31515b106ae0479250834b20b40d581a51a8d162632b8346873f0e7c42845879dee3c1c1cd8f12879b506408c83cc8993132421593b281c30384a2741b38366397a2c0cf27091d0e0e0438382891b0e3c24645798b56473a2b6c60d08e311cc238803083f7350c0fd8d4107de38a22b5c6590a0115a629281cf0a3915362428f5e8a67196c28f82ed0a39143e72088950a81142e2b98cdc8a131294499450788ae17aa282c6370c7a2d9a27dc091247113967378d6f052e39da271c4dd1715125e24c849714c513860008dd7052e377a26fc0af023222d226ccdd31bb217646ea418b8316000225fc4e909a90ad615b82b4897b4be449a8b890942300a0cec19d243a122a25dc405242210021f0c0b107c1129e31084eb0cb5126e657860722a9112616f906e888f15dc89644458ae618ba221ce45238906b637886f50e621a943a191c5035a141c98a44398a1a4d143a6441388261e2a218c0ed219d10be4b9811311f5089626e8224885310b41ee4423a4c624a40898992883f48c41634225831e089220ec95f02322aea0d4c97d02322d0a04cc1a90131106e7c2889488271cbc8e244118822044ca524411924e046445b440f8ede1d3c1b6843b092a453c28981ab1a7d103684391d128921022205c54104a250c2201c40312ea045c45544038232044c47e43fb92f2046459f43eb9e4a08ec161882887a73ce426843cd9c8a0b9a1e5c1d322690f26295853f1aee36221d4c0ef04dd0e4e0838564871f047408f803085db03c417642b18c2e0ac21c6c1db28890e2e1d2885887130f4ca5b436583e6516a0dfc0c906c902660df809880e3072c038438780be50221c1c41b18b10dc616f939886cb0cfc99743638c224d9a1afc2850935065618a936280770654345803a86bb013c7d0435782420494028917086ab07a41a54351809e00c4815837728550d3e0e9918a869b180c916407380e632c41d583a3073a33ba039c073069a0edc1d78cf6869b3ba41de8cea80e701cc77541918c0218240c842c1858208e219bc61326d10cd63b784410e9e44dc5d4850c866713cc87a42878b560a1a198c59f23bd027e0e7809e825b167c09643238952122a190c1431fce0522186d3af21ae122a17ac2310b950bce0c7932a822b04548dd42f18b421e12176c42700110b460269080859f11b4058934a859b07d41a5407380e63bf215ece3b08ba147215dc60b05ba066c9f041ad823206b215cc315164d0ade15b8c2f0b5e30ca15bc5a90b5630b215acc311872169c61b42b18a5216bc2a642afa2021352156c2ad019e13d4a3d42ad89e643a2152c0970d960a9214ec10705c10a6e2d1876e85332f6c24e8936851316542c782bf0b9d0a1e3bb85dc850b4a44484849d16ed099e28d908e812b02546638d3a84c7445c720425b80a2121ca03425785b20b9a125c33d0611091681a924684670c2418582c100b1089e2d58226845714145f342298b5e1602113c7ad0c9900ce295803904a235e4101804b006508967d282238f561bbc39e85fd064508260cd81a103aa13420ffccef07d633b20fdcd431c39025604a8cc71c060a7c70641f9805600bc8a2931083cf091408c8113124103a607480a083cb18f43b741c58b7248ca0e1c171060907066388c73052a31ba0dec28100b506ee0f78faa836f160c71a8320836b14f4871852d250506ce6b583ed1cb106461b1839482d32eec2d18a9c82b313749a2874d0a1d05465b58b8d17710506017828d05260afc90a41378a6600e209ac135026e32641218e56826f095411f8c96826b395464a82491ca504ce0bd8fb4825f011403f412d887e1772086c56f22d6014c87140f78b7a4362072c5f30bde4542071c04f008a060a06dc4370a4502c6016801f024102be08b8113131d02b6049806305864a82055c09308564672003c0071b0e35cc14a8d7e81530c5c51040a7814e365c0af8c86814f053c0ab8c74814b3cfca35851c813f3dc427f408b8c06182c18440899a16343c3228ce680e732c41d98cf880df262c93d80ce8023018c008406d990231e2034c5a3012e) (ReplayFast.packedGroup 6 0x4e1a3e4c54f0d2e14f429f8053105a0c141a4877d0bd91a5e3048810827f153c31284b1027e04ec0b984310d2e120429c87c1a1820d2a3dcc63713e227e44fd87b913e91a5e312854f096204fc0b791fa844b158c2ab87c913ce25341128a248863020c2a785430a7e0dfc35a413f827e4cdc3fe86010a7a121c029882d060a0d24401817e827f150c29f84810c12180411940e38a9e04fc0718431105e1a5a3d4c0830a9e203a34bd3e50a9e4a8ca0e85ed084e115403d949f0ba214aca164265825e47442a141f983f215642b1890e83f323042ab88c8827f153c0718431105e2054419813f0a724be48e8808306ea0df434c93c905d204944169117206652540a186030602076413284d30f521f042ab81e6827f020c2a7883306ea0df434c91d126b620bc29f869703f2180409f883906720bf43e5818d0eea27ca41cc7df060d20ce2a1853d0a5e1f7c006833b222e050a417c37922e632ba416c5ad0439208629e86090c0214bc3ef830e902b020c2a7881506ea0df434c87fd0c0214fc10e85ad060a0ce419d87ea902b150c29e9337102318043fe480f80621ad4406c3750a791fe6041854f0f2f150c1ba869688631c24071c6250fb612c4071854f0f2e5072071c08301c60dd41be86990862020c2a7853f0d2e181c30087f88863038c2a7843110073ec42f644318c4a038c1be808306ea40cc3ed84b104c610c4265854f043a16b434c82e9030e200c301880d0bd909967278d0b1dca3a9475e82651f8520363e286250f3612c42e9854f07f2113426b9077232e3b1438185571435200e1a483068863060c21881808ffb0c2c18485ad2755038e31287db0962020c2a785430a7a182430080e3261e1ad438b813b046240bc0c28309030640740e687cb0811038e2a7853d0c021824303808301c61ad43fcc13b0465038e31287db0962153c2a1853d0a5e020c071813d0fbe003419c87eb8f9617b23efd3810bcd1f6e041854f0faf4f8c1bc85b70a7a1f46297838e8f97115422680ce8f93158c2ab8a2a8f8b4f449ce47c18e060c6450046cb8c420d1436547bd88ae17b23dcc59b078e4a923dac34509ea196a3d8c54f10051d0e19d87428f5f0c6c4a147438106153c2f685e7084e1d0a3d6c0830a9e179c2f6834b0f66109c07881ed019e0b0c9ac47a98eb637c2341c68306951e9618d88c88f474df4182816b09151e5e3cb85ed06725084041854f084e033c0dd80ef05fa09d23cbd4210a9e0d2c3cb949f0586070a3cbc0830a9e17b4355834a8f2b487c215875c8f0f08442c9477d830206140218f488eef423c1a5475f895640923aec46b1d1d1d6e18d8fbe8eab02dc999474988d618323a3c13d06091a5639586948e8b1294463437b86f6122c2448373071d0dee236867f071e0dec248474388ae033a395d48b09151ca62a787be8e4f0d74247472583b6033a38ec31b12651c6e6fe843324650a962d182a48e330ce43d9471785be4fb2388c6990c191c3e18a8ad281b7136c06d470d862a2b52385c43f1a9d045624e811484470cb43be84dd031e088a383c1f322a51c161ed858e8e072dfc26e8b808e0344f46f2852087c30f8498d46ffa35a0a4a37ec1d3243d1bee18a8ace8deb1b3c1a5425d89e20972374c4b722c90c9619483248dcf063c55c46d9867a0d2a36bd4810cb11b562359165286e13ac9404357a9120d5a368c02306090fbe0e5814687d307ec0ab8021804231941f483ef18c51b3e19e82210d5d1b2e278865a8d8b196c97e86588d871a6418546c1823222b22d8c1f5019d005e00b85b08b03005c2c044fb802e13ea0d5c017035515b600b856c88e3005c238448d802e12321aec01706b90e3e00b838e8577005c15d42ed802e0bb21a7c017069d0ab600b82ac86a3005c1a840ab802e02aa0fcc01703f101be00b806e81ef005c07b46bf802e3fc235ec01722911aee00b90f88013005c00446b9802e332a35ac017227d1ace00b948c8d63005ca3d46af802e4fda356c01727fd1aae00b94008d53005c89c469f802e35f234ec01727591a6e00b937e88a7005c2294699802e4e1234bc01722891a5600b90728d27005c91e468d802e368a345c01723151a2600b91188d0f005c8914683802e444a340c0171ec1033e00b80ce8063005c018467f802e3c9a33cc4eb286e4d9426a41558c42055233bd2290bd50af62758155057a180c9434675896a1492339c31b062a2392338c517069519be08c844304ad19b6015933a835f063c04b81ae8993180c9d984c921d119960ef8f9a8c870dfc830848e8c63028c41d804b04a114ce1eb90b90b2514468ac84d08947005c238941b006108fe30e84a902a907fe00b908282ab005c2758d9f0a66049e2758656818f18f459a40c589d6147a061c63b1e7502d61b9848880c7094c33c4061a4e215748c985b280474e5c0a1402183fe318200bc0c70046005c11f861f0169005e0638023047e008400b862f0c6212a4093883d018e008c11f806300c215cc1a483050ff102d643587ca80cb0e8474c405f8bde17dc8dd402380ca031402f80b5002e008409084930046399c1a587db0f720ca43e087af23ee190a05ac0c3016a146c0fb405f818a017c0f980c680bf018402f817f234e031a062c06100be008400b80c502aa048400587da818b03140aac155018d031601180c5016a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158e2ab855d00de0ae424686fb062a1ca42a793e30aae158c037808313b24a8c33f87c5063623c237dc48d062a153c9f185570ac601bc041896b163627645928a4d27ba4a8c31c859d0f420c6c018872311e204743ed8ae70876025c6a783f306d60f1c8b18b108d7b01bc38646278d5e4ea21e9c60107a517ee18a806f15aa154456c448d8bf6189c24645fb80de1bea2aac5a5283912362ab855d00de153c18a8ac315ee2c9c4b58b25149a18f414081190b3a48d48a887690bf647542f34431886229742cd8a66886316742d18b70879713ac1e5865a8237046c6608ceb076233da1a2c281012e35ea17dc68106950bde2f693872662507421380b9068e1dda176d331068d092e2558706844b18f431c8b5c8447088c44c8b9e844716642d08a6683f30c54575413f8bee11e209ec281236a17ec6db40e3947a28b44f4894f0446289a037c0830a9e038c310813f00de14ac3d890e327c60dfc34c860d0aaa4a8c33f406f81c60cf4071813d03f201bc31086bc83f301bc07182ed05ed04f60fc806f80de04fc07180830a9e08949f1821b043219fc31088730d3204f2112c13f01c6153c29f82fb086104f61c7813b0c1a0c240878539068a458c0cf406f8aaa020c071813f027a064c31086cb095601ba09ec0e30c4204fc11291170a9e4cdc12592af0b7e0cf409e418d8a72063209ec6210ffa196c09e84f884971d2429c8726844b04fc2a7885906fe123429f413f81c61884041854f044a04fc295912d21c64a8c38b82df0c1a042412547178a5621d2341c63d0c72296209fc0e3067a1a0c0718621027e089417686bd8a9e1b5c05c823126b10f4e30384eb07a6049a341c0e3027e0bde31080830a9e0cf46fe82f70dae13f634185ec85ef02e406481f70db104fe071813f067a038c17686210e321b5a176c6cb0c42020c2a7819313161ef40674265a1e242ec32b413f844a038c31086250106153c25882ed09fa086c09f87170d6a21cc406833d0e12099431090f70e3637f415d84f8827f089410d80e3010604fc17d86b4827f089410d80e30c4a12c417686210106153c09f8873101a14f4112823101c6188487b82f70dad13f627e82250a9e150c9ef804704ed13f607191c70ff20bee09d88b485db1884041854f255e1fac10d82fb0d6a04ec38b93db205e17b4176818485f71fac10d92af0b7e153c9518621010614f43da813f0f521af417d8821068a13f432d413f85be04fa3dac7eb04364abc2df854f25461884041856d05be1ea417d87b51043020c2a78b210d510bee81782fb0bda423c0c247eba55e16fc0c986210106153c29f8cc90c12033c1a28e748f7320a485385c307b9048e080812284cb153c871862124661b5c161882e844b15540718839032618842a7833d1bfa09943dc8fb304490996041854f0fd6014c1ba869904c91fae2a7882103b21faa41cc0e30a9e14fc29786090c420cf441c484191222102472c609046522d619e93da8fd7020c2a787ea83270d0c2e08192915b11bc43948a18502527475a858481c7228407148ab8b42167c53b48a18aba15445c140e39142155c0718b869143038c60348998b3a29a2448c5990b422a9a444c6370c7230d243ac8730d760d6c1c5487384360864018486f8cfe1f12436c4db28b121ae8ba905b0c91217e19c830490b3153c2a148518a7a16dc427c6010c12181c11980fd028603240eb87b8909b27242ce8a38908330ac2ce8aa88aab2104312855513fa15645cc48418ac615742ab8a32907b283c4e6483385f6060a3e2c38f27f5038e071854f0bd91d0e27685208e53006c1bf87270861038e071874301c6114421b854f0e521f1431b883306d6150c88b8726906720cc41e88411a9e4e7c4dd484193e215645b7483d929615644c147278a9e4f8c041853d0c0e1804393472981c61d0c394482f801a14f23d6d49f019d1d0ea0e87ad058a1d0a40ac1eb02fd1ca62a78729102a20ba419c5630aae27144a68d4f140d20be07187290106153c11286090c0214bc3ef86970bda179c22b9085060d20b622b844f21d91ca639480e2902b00bc40a41f9863607e240ac01f043a4f7a408c3050f9346c49c0859084cb099441c45bb8b7619ea3e0c72f0ede11fc54247b98a5e08d400647478c7a2d0a384c33b0e8d1236041854f0d2e0e1e09d86b484cb16b4183413f82760c2c81781010305038e071813f0a9e50748ae85ed270e109c84780ef06964e2413a852b21c6362475782f705fe1d2433d42258a7a435429f418d8902183209fc0e3027e07e4246818d04ca153c1128607070e03f424543878a5e18043048607010610c435e8386844b14fc88b8225028509962a7826500da3dc484785ec844b4cc42f6418d81c61f04988933501c61f04988854f027e07e4246870904ca1f1429f912d0c12180441c832905fa06342659431044a1ee23e0c54f01c604fc0fc848d0e12099429e90e30c12180429788390fbe132c19487c50a9e50c411291970f711c2613281250015123609f8708870f153c9f180830e4e10c209fc7c1027e153c07187c9070e123440188108f83038c09f87c902760e1c218848d00a614e42428f7b0f8112362a793e3010614f4303852f09190e1e09d854f22b220547d98263070e435429e43878106153c3008387102120562a193df0836011c408c18703de) (ReplayFast.packedGroup 6 0x28ce1ee946b146521c624f8870972f1b2c3544b9396c22e361b1912896ff2d348944b7581ee1642382c1730609164e13485e683ff164c04881ff0e0a00c25b8cbd709322e1a1a1c62106864082590c6250f3526be30791289287470c59047d5a49a1e1489487310c26306c4a18be50faa26ba2ebcfaf0bad2dbe219828896db136c94b48db91b6471446b4b6b8b4644a25a1d3890a0d2c9e31b863b18492c9624f8a74964307fc3a44b1989b616942ea4b11872242842c7414d8866140204ac095029a1d2a526c5150a36077422947bd9c42389c1d08c8c87571ef482f439d87560e7452643ab9dae33841d58eda876f4e2c915439d876e0e746714af7a7361482203d289080d2b4e26590d703b2134a561c0f3019d09c611d8270957725d44c585a724a630424becbe912fa2d0241bc83717c62f820a0c531028227da55cc0b90176173a554c07304da0bba41bcbef24b62faa38ac63721290e8e41b83bf1c4a33ea1cfc7150c510bbe1cf92cd05de3bcc1d18eec8b0f18dc31d8b18873f161c1cf8ef1074a3baa177c3af073a3c02032c2ef00c92a9e6748ee3074e3b82541c3db08e252d253bc5950b9a163a533cb4927ae2a5a489cf1f122529961368077270d297e02f80e4836707ec0a981b294b31d2c0ab809494af1a7c97d4a29805a28a2526cce707423b7a51cd2c722a128d666f81571c2928ce2e1865c946318ec31e8b4e801f4d74007481d903a2212517c28d000528a61ed94b4850f185c14349f787aa16524fad24509a5262e37d8c0a922f4b5460b487d88822baa43dd0a10ee90bae46185a32499056e175815a889b3c3c4fa8d14849b21ec126870c878316748944243848621ea1ddc98b14750ee673183a71cb90ed62f685e708aa1134162908510fa033a12ac3b904aa0f041da83bb19dd209e9d28f9d20ae27da04ccecf1ca23afc7738df30132363a1d9c827122e0e841d98edc904f3b6467083a71dad0ef634085ea834f209c43d83a11aa200041de81a71b49289e33d8288940f0ecc1d38ec2940b323c6488de2877b36e41d08dba877309541dc83b7075e341a1dcccf5077a3bca1d8c3b10876110450543b1945e10f4502425584aa0ee41d883b31a190ee668183b91e25244e5d28b75087e2e4a483c913120e10fc4864243834a090c386486b90d6416c2d58a30927b146c07c491799c60e6c6724835906a24f421e891693fb0e448cd914c93b7508c1ee4983a88650d441442ef85de320c4fe91e31909215e244885d0cfd212e0328247140e334c66b839b19a1210e4aa834a8e8b1d14510455f9306157a41ac43b0882246240dc97508822eba3f4c2510d3e429a381c241197d000e00185908cc733cc9058cfa8b9b0afc14645938b22164c04981fe84ab3bdc77883bf19e1092612a8c8b1956092473c42559d160954734412380a2048a155c1f50d5101ae155806a8aff215c421883510361fa43e3884a81ab035433140e381c6276a175c247049a15fa0adc15b04be1732169c2d3048e093466c42d3997a097c74540dd81ba0bbc1758e1881bb382c74a406b81ba09241698ff500d50da68cd836880cb01943814a258ab244a24aac0b9019207da46aca5714e6255453786a311a9283e12f8259049a3992381ca0f1975138e3818b7f09c62e52507ccb5073632da2bfccd519be15fc66240d998ce32346498d0919fe344c06c8382940f0934032c06507660e9c74b406580ca3a6a2e6ce830b9a3a22500ccd10736334a4c1ce9f1305056e6618cb88237340c0ad8c8681f3046c07c49fd87660e8471149f79f3a3c324fac3a71e3127661bc845892eb25d460049d1a17a466c9584993a866515432d498b941a0f1c5144983a4ca2e9a4bec281151125e621d8bca92eb4d0c60a4973887a0db41fb455f8abe2e8a4b5c6390b320392424c8490f9919e68fc83791dea4a0c025809d017603ac1f28f8c824f1b2c31084eb024e0abc21683df0cf2257e016819a929f11ac481835909ad25361c4869881cb0394894494b893249324a4c4ab0da924a642e91f922aa047408f86b4921f1de44874927893e2ff2490c3cb0c19243e2d485b2920711ac9d1921e91fb136c95948fb8aee150a26fc59b137902be26f80af124922d622085d6901b169c096461b8a52186a1e5c60507951536228840886b70d6c2a643938a5a203207dc2f90725021e04380fa85e718f417942df8c7236da139c57104e50aee16f82ba80af166402b48999f5a333224bc4972719224e2d192de892f297c24b849f15052246252893090eb3bec78583a11a211e563ae83df019604ac3ca43cb8c160f2ca1b485988ba1dd241cc60d21321214a02482f88a614823fec7fd17152086312849309160d7a3fec49917b50456246863d0bde17dc31c8979167e045448147eb8c7a18e43418c4112f2025c59d41d7a456075c0c247c597ae127449947b583e6061a2c4c425084e16223d8c31512d91ea69ab84788e530b5c5634727993e09d238bc4f522791c366ce8d49112638ca383c63d0c7227a22acc6130ab11bee5fa84dd17f91af613b827527d61722355c1f1019d19ce31b8639165d17ee2ce8a088ac74cc435545598c2a2c12246c5630bf60c542b1848d08621af42ac806f15ae290c4e8852900de158c56b80c700de507455c85a51c7112362b1848d00de1f6c33946bd8d7a)) (q (ReplayFast.packedGroup 6 0x16a4586467383ca19cc4404939a596127c9b04889911218e43cf876912720f1c44583151636127c56a4939862a2c3c24f8ad091130c5458e849f15ad19ce0f28493020e29e415e88f9268e52e43bc86390f3e1da418a867315a24c8456a4673887a015c5824225862a19ca0f2c1e5020e29e4643822514490796643888903ca18a4939861515cd07963c5810714f21dbc0f286391675222664385590c52041c53c878b03ca52e418a8ac487ef222453c912887eb0fd41fb83c7086e2c543af8938946712ac4f0c0b10f2923e618a8ae091570d2432e478d8b3e16845928a5c8c67189447c45798c6e18ec55180c68417167c2d088ab14e629d42bc8a7e820f14ac1288b11225e321c31281070c46082c31989e10f3612c49bd878b0f1a1cbc7c2931108b20daca2882e10702183402384630e2e11e44f5878493c314ac2358749130e0324a368002930f44d44fa4633a25e041c105852b04a2321c3199311185518ce29588810c4a289c06680031e4a032c311855916a64024a368481275e0374894838b976e2782105c25123a6082c98883eb0daa09441059311020e44bc2958c2a841718940838623225e0944295863308d60e2c1058a3112ee20a4a56834a92ef51a41a5420b84160faa319c3770a56289c5df8c8d0c66453479f942f0a3918ce21384330a39041e8978625020e124c319879b057a2f2a319c1070c66220618a8f208e3f2ae42d18a688c670944249912f057a2f8c79288808a1314245c34107a3a60944319810726220fac36a47178e3e031a36aca83008e09ba083c63304a218941bf846b0e2e0f6436a810710523c944bb8a31130e3042518ca3104de1a3c24549778dd20484015828d1f22210a083c71707b211ac1bf852b12ee041c4a4c1e9129128c6844826e820f261c518817f17c2132c0838d55243d28c6235848715a606124c3c0770de925de37481210202193ca44494983de31c236ac46b04a214ac31286d512920f2c27584870c1a25dc649816492ef20a432e9473177118ce3198bca8e3f30ec62583a7189918ce128837717c63c942ac912f190e220464c86290f1a1c7c4ac89870b462dac319881f8c7a25da38fc25117c606fc146802b190e0ddc51985590c521e2c38f81a116e614ac1b58631103e45341e28bbb0c7618fc31e80c714624ce459c4bbb990e32a240fc651103e20e424087c294671564519914d0b4a2eec654c55922522edc18a89e0993309441a48a3304de45340768c7103d2483a64bcbb713392206128837f06ee2f8c29591d3192a0cfc1a4826f192e3d0444092a6992f14942908481173251b264aca33229a0d2c649c1ed03ea31c2541cf8526222a0c1c04be182fe132c921921e8e2f11ac295871717c2135c89a8748992307ac0f880f68293061c0c181cb0291323e6478bb2977f289c61580cd041e000a5b9c60b0c0a14ac1c587b907ba0334a364ab996e6127c5df4aa3893e3062534caa3093e29a2144c3d718d60a2455c8427097504fe09f876e991f168c54a4bcb84a214ac9888f85190a17145e5828d0fd12a6e1e28a9a97c32f848a64c8d89024dba5dbc5a10b3e29c254dc5a522992a169888a568cd7364c33588ca8cef02849c48676919744a45db8a85241229cc2cd8a9a919311e454248bf919622ec46488cd037a22fa645c43109322a12644c5e31e7e453237dc6fb0b5625d2527d2ef149e16845954c878a9e44b42464c859052453414680cd0cf5320e0c6916298ff209c2f180728fef02343fb42138d6a084c2b647f784921fda63ec7790bbd31ee9c0866d0415083610686b5017e08d242cc0c1016601f442c857e8fef35c43fb44c585021312187c621061e4a4a63ccc790c1915ae2b5829298f3084c33f4c71a3a62a1a187d035061d31a6a1894b50336032c1ef4c678146028400d914698cb02dc97b49bd849226f24dfc0e9245214924decd710fee26f44df89bb0d0e362a631c5e301e61aa2575c4b10aee3b3a4e1c9bd139204b44e14a878b8a170c0674a6f850235848e082de8cc31d3c3bc866093d727ac5d585a3150d27ae2d0859f14dd13160c784c493d30c9c89089e784f227961e290a693c329442d18aea931326544c4480d93d627944f489e7101a278250bc465142d265623289948cf3458433c4c41952e025c5da4a0b988227242d18a0a98c347145464c5f808242040c34c5d81920a3262dc3d71b113166065819a8f6f216c3dd824d0f6d2ede54285a30b3a48245db4c558a9e438c2464c43920e29f42cf8ab2988316842cf89bc940f06fc7c14a0199ae281c50049018c7618f44804c3d88a6101261ac4f503324daa24ac495229d30ce5cf8540985f0df42a04c2d9d1e0f7c98d80cb1f51276e4ed92fa985728bc0668a26983708bc1188a2e98233c941374bf5885a195a5f5c6010b212f962ca858f0b8a3e0a447c621061240d432d47c7913e1fcc41f882510c21f1c4474be38f720d648534be18c9e44f249ec93d09212d7e31e863916bd197e79b8fc50cb115ae1468f91019203342e2856b0cbd2f2e00f801d0b8a170c14683dd0b29074e0cf81d303aa196a483c5a30b422f2a41ac835120d01269418049208e027420080bb24f92eee31d863d1462031c0308b389773459423584b7296a13aca1b858b0336074c32e4ba3831637125cfd09924012e66327942f0b1d) (q (ReplayFast.packedGroup 6 0x1e9ad883b08360a3c7c2931106d6027c06d8c870c4a0c0c9dd8293169a06840ff8007047a0ea425a8d71194e37340008dd71bd2377c6f68dab007a035c0fe82a900ba46141a98415010e018a1d4cc8701b6027c147830302b72d3453c87b3067a2e32003d311052620ec20d857727be001c023815b096a329c6f9415b8f660cf49d585c7139a056c5584303851e027c53c80db190e049c5c942f983e609bca29817e851f106c988809f01b6321c312883b05f2064c19e862124661b2c09381d3051e1ecc25a80990ae208d425a91d10fee0aac63142f988360dac04f80db190e45745a1886706062ef40ff88d11f0a07cc1a5817f06720be41808b9f21ee14d400c882d0bd90c0e8ae88671076106c988836b013e036c643862516c20a4c18184b51ae2329c4688d930f821e2a181cf8503e650841a5817f03360ce417c830121ee0064876925f097d07fe308866a82ab184444e409f82aa036c29581ff04a20ddc1bf91d30d32027c24992f928420ea42b48579060644bc51380cd000609e460d826f03860ca426f87990dda42d45a5833786c6227437d879c8387070c1a5430381b6055412881ff06ee474c1bf86990a56027c97c849328420ea42b483630af244b431285771912509c2f593bd066e16942ca834b04f20ca418185b10f320c6437690b513dd16c618c883c8607192418187aa875311ac3a48621041722644fa409f813e036c0ff825106ee474c1bf869902aa321c1d4912f0ad20d8c31487891e5a082c5a98b8c8417082c6474569867a18849198dfd0f720c2463281d909f50a6e18c829a875314ac128912d0c4a07fc2bb809f277a16548d88c890bd6509c06d837723a60dfc34c8155272600ac1d48569292a12dc09091fc8ad3508419b43a981b644b431282510aee07142958363013e4ef42ca8279190e0d2c19486290f160c0e37790b50632278a04fc0db23a60944295815503fe0dfc1bb8699013e44bc3a4846b0c42306c1378303016e5084907430393ea132c0cd830500560ce42d8409f8c4a09440ff837723a6036c1bf869908d614ac3a4862102aa0c0c374812101fe52244fa809f22490c0e295912d0c4a09440ff837723a6036c1bf869908d615dca1387490c42183c0aa8c8728420cdc4fa84ff069606242b483290bd616943c086290f161bbca128b4a83ff0554312879b03fd0ab66c98e0f0f5d07fe1d481ff225e0944988852b179630aa0ffc2511f0a4c4415680470fd217340ff42ad8c6218941d4815501b60944295912f0962106c58884591f0a4c441b591d3190e09bc38b8231055a28bc6fe90351e6a002c6b88835194e37ba156c187030620cc0f78303055a18341b184630c521e2c397847913d644a20c2d0c103091b5679a937c875318940aa879b075116c62b68621145d0ea6128841b02aa3e14988836b0a56474c89680db190e18942bb87c9038a2a140239427075212e412493f311a2364c3c5872f0636506445243a98e120cdc2588186866f423c0f787f082ab14ac128912d01b60cdc24986d50b6244bc444846b02aa4a1c60d8a310a4a0ea422e48cd915e12944bf478d922a12945b4449da7e6127424c94a687b30c64505439f8632233219bc52b04a2474c06d86d506ee0dfc34c878d225e222423587490c42306c518912f0a56036c128837f23a60ddc34c87490c42306c307846b06d6321c13791250696019c1948339145e00aca5a819b07b2487c06784db00ee1e9c48e839f066e0f0c21e8c14866f031c5d3833717392226897825106ee14ac444833d1929222660d8a2704de02ec90784ab204a1094953478d8daa094489680db0b6318942bb86310a56474c4448c89277e509c3c681ed0b612226a13878d03da37ec0fa87f181ee17aa3c6d12506960ce406784570ebe474407946d58a5609448e980db0f1a44bc36a478d81b6189422386310a5609448e9912d276e1f247c292fb150a497c023871f06720d247c8833b10524a64067471f86960c140f981ed02851b5636a833d094e2f2a36ad31118361b54615470f8c7618f455f46e796b22d3c5aa8b650b5e473a339c1bf0521036e18a80db063227522fdd12d0c4a15da2c6c5b91051137e3c6871e8537270414d8a0288f711ec26f89c688f718fc23d4569a66214ac128912d284e32242f1845b243e20a405c819b00560a3223dc29b0bf50fd628f83af8696076c28042ab83da0aaa15ec5eb0a4a15a40fcc1f501ed07963af945d254e109422e80ef03e612ac91541078c7a27ba06dc1f901b64b242b893fd276e4574a50852d04e6011c1c040db83f218940f2870f03ca07e406d92750932163206dc1e5020e29e40fc8c87057a124c1d780c7062a1dbc3208add15ae25845658acd14861eac35385a90fe24b9489b81df01b50ebe24c9355062a1dbc57f8adf121e2be215ec493057a0ebc18a8adf09322b2a1d7c271062a2c1c5688acd12c21194373847a84e3126498c41f983f215c48ae94a1254609c20fcc1e50ce607e418a8b1f093e2b620fcc67303ca124c0838a6903f229e460e879f062a1c84595896d14a22b6458a83f5012e0f1c1d783f28ce707940838a79190e19cc47c893903ca124c643810714f219cc47c888914bb45948b883770f2923e62498a6914ba23e2534c46b22ca4a1c8b892f30eb929765de9347062a2b3c21e8315226e) (ReplayFast.packedGroup 6 0x1eca040c081019d15a618c831b118d020619e86212466171411880810da1142619487b289ff03bc37a44e7803a3d5a26fc0ef08b90a4e0158292898b0c6440c44a5894a12fe32e834b0a3217aa252c5070bd6113c36744a388d628a2245c37910ad11b629889f6816b11b405a447b8bc650b221ac37910a110c62ce88a0885f18ec995441b867a49e220ace4909450f8634785b4835b04640d6435786ae45921d8c1ef06950ea64af9294870f4a7c32b435385ae0b644e7434385960a9219bc83b245203a473680a122c60032187c5ab0b650c2e24f92d0860727244e285ab13850be60779386857752ec8b642aba6f22cf2154c49906da04fa147c5b32672169474e42838c2621da135c60d0fa2122a119d17122c60e3c25b420d8a5616542dd8828827f04fc3c586290bde308209fc72f027d072e31e8639167d056e18c8a22824f049431c898d1889036e41b84990abd027e0de8a3c80bb181c472405594f21dba003c62501b6027c0038055067a1c6c02e879b1bfa124c1a58a5d1eb5017606d809f000e015402e81271bfa136c91985a5067a321c53c84930f66387c466878d0a12025c5a68641226e1a9c21b843d0a4a077c0d88113085e2444262890a80bb1b2c6fe9233067a064c3d9849310920aac343852480af0ddc2444055800e017497c800700ba124c04f8c87137e2d844668e1f0f1a168c04b805522ba14243b786410ef21a9c0ad91370abe12944488057125d056e2e38493086e10f4292855f03be35d417281b082ab07b4892405580ba001c04f84931c3e23343c6809716c226fc643862500aa14242e385770a86361c6c8836b0bb2353a02ac05d000e036c04f81cb0926387c466878d012e168c5b08055292607fc106836b02aa10dc69f41558a3a17ac219907680bb072c0038493013e036ca10815b16c208cc14c815522ba11642e3820b09ee0cdc141832906964eec0f7805d0462033c21a819126b61502105c46b0415055606d809f000e124c0e5862504d6001c06d809f0396056c249829904662d846438055292605541478329043e1e8c1a54299980a127c5c5428f8ede0c643ab828f056227e424f8a2a851f2e14516426b8aee150c1bb837f0a7e018c1358607027631a2141c8710afd09ae47d857726b614fc0318859070d05563ce81551316138c2d78bfe84672a8424f84308397027c0038c8b0c4a2d840e5879b22ba036c0038493013e321c119892305321f1430885a9226e2db438a423383e6149428f842508ba03bc0dd945304dd072e31280070f36036c04f8007092612740f985250a3e1df421284cb02760fd4a18850f08163ec43da40e78202143a069c1cb0609021e26b943b09a500369a88520800f001c04f80db0c4a021c069833d0c4237f438d834b0cbe0f840e7800d01ce13e20fec30505ba08d2006cdfd067a0d2c0e7871b2466188428c81f50a2e07f436b82c3001a1b420fec193172e4aec8f88e110fed034e04f8087190e07f453c8b6101a50836292844f07e907fe2a0884f2825021e003809f01b6508404381ff067a18849198dfd0e361b5c3d9834b05863d6c006830726fa150432182ba83ff021c04f8a79190e2e4a0add42103e612ac953875f084a05b41fa943b22e1021e06d81fd067a1acc3d98027010e056a0fec09f190e45745b083630c521e2c3b78171863211ea0b7c4ff1df210cc2f5416d89564a9c3af949320b104569ad877481cf12dca494055a4be4f3a003c007013e036c6438055010e29e45c9833d0c4248cc38d82f501ce01760e1826e80ab189400384b1013e321c02a84590aee2bac2a1853f22b23a04789883b0c021bfc12983b11ae226ea02ac62501b6001c25893b700aa01740c9833d0c4237f411a949880ab189406d809f276e0a4c00384b102b619dc6b88959022a35c42a086070c12180411984cb1382015433e8349049205b43e140558c02181c304823302760d2c006817102d60154106415ba842064c19e8dfd0e361acc11a84f926fa4fba08ac09f0c4a036c9db8293000e12c441d8d710d0650847c2819b06d6321c1b186290f161cbc46589f508c6232489440e7822a034c06bc33d2466210ca4040d3a0460ab2043c57119924e1a031c6970a7d0176092809f276e0a4c2e980db05d2321c33b88d11ae2364c6538791000237346eb8ddf0eb2035c0fe8253200e26e44e282830561001e06d809f000e150c2a08c8700ba15c4031815b0102027c5a68a79190e1f52040c6010c120cf41a186d680c7036c02e80070a8615c4312809f0a821824300852f052614b43038c87286230b42658c6706120c2c1a4826b10b60be425a8d7111be329c46e896b11ad017631280db013e001c2a086090c0214bc149852d0c0e01749dd823300c6006c09d80fd014601fc1ca84b51ae2329c6e680011bd2377c6f68c771bce094c1d080d280c7017400385410c02181c06d86090466068c04f93bb0a8618942bb852f052614b4643806303e650843d99453072a0ce419e86771686021c040816f137a147a043c07d02ea0064416902481030154018857f01ce49340d387f480c7017400385430c4a15dc06d809f0a821824297806303260cf411a830e80c704942a186250aee1504296852f190e19dc5a1808100aa00c4073924d09cd017600380db013e150430486010c0e50c401ec4cb0465)))) (q (q (ReplayFast.packedGroup 6 0x2d845a988290baa3e0c0034327800a0c9c203c5a1152d0ece18d88d8864f110460485531066305a05ac0b5093622b465743038a5631aa135c5a1236e177a12fc46b22e21cac1bb869904d50906871912d0482086c7c28414832306449ad853c84830e4c295912d09f611cc43942238a1a45dc5f3415184021f22096c55310650366235852b0e92128c32186988043329c2d080ae800b44cc096824100421b64096824100423374285853b0a6e3ecc7d1861f1056124c2a780d91f720ce47c1800306063ee41948fb3072a508488b819b1c8217a40bf81512182088c53d847510964f4c1e28005049a097a181c04502ea1b0a0a8c329072a05fc860846308ea054442593d3078a00141268303134e26ac7e489a486072d8412f895d0bc226ca12fc99b1ff226720a8cb610abe027c4c2928f16f903661a580218a163e8c30f8173004248cc19e884327020c1204fd31f113900867d1861f0a16445c8828cdd247e05cc0f781df1f660e5429d94210296124c2a7862505d20d24822881101160c240fe84070b8e27d416a80cd054e3a4442283e5013e05445c08a0104be008433180d9178619141d9415194f22d840a891d912ea138c2f08a9882a346348ec84dd02a1027e501809f111207ea120c24119ba04b4285853b0a6e3e8c259861f06963ee4a4a883d1efe123a120c50b11b906960d282410e190bf69d582fd003a00ac62b409f94f22d843b787990ef21bb43b1880d013e0c9c181828113f628246c28a2c8bd32d84426879f0f321da4796809f121e21ac44e4371a62228ba12cc8fb04b2094c66d424582c631d210fc8df0bd21c0a096d133025907fe47188e4825b3e8c0969233067a1c6c28581ff043e172c16182358e0a0d2a10fc1ff067a48cc109c949069507fe19e92330c3e035c2e281fd048a00ac11a9370825b3e8c30f850b03fe50844b08b610e6a0ca409685410c0e14bc02e93ab099605d44fa88d7109a288c48787990c9622747968aba825b142c0ff8735067225847e2832916c233747d194210c3e20ac249854f06d614d41b8819b025a25b44fa8463042629ec8da876f142a20dc5f78c7d1515027e4e6809f147d084e1b5890b1ad2210453c847906fa1ccc39682130eb23cb410f82b124a63032485cb61236a242c41b889c825b33747d1853506d62d8430f882b0926153c5cf895f02591cd67d194210c3e1cd44b5896d8c16261a4b5c309060e05cca2947358696187c4158fa312c22d8466e84930a9e05cc02e83090a82257c1b5812d94f225ac02a87a10ef21cd460a896d106e2eb40968bde92d71e8439a896b12db46d4a0c899492d7242c41b8bcf0e29258630f882b04a214ac4088339145e0dc416e9311051230ca408cfa30a56187c1a58173108620420ffc50b03fd213642685a10b32271a4afc37506fa1a620ffcfa3096607fc7d18cdd0a6a1c4630f837f09020ddc38848dd91ba3e8a493c5c7056a3ab412389269273091c76849278b8e0ad476a492396920b6453349218232095c5a4403d89f6455c30486010079247608c8a1292332a2408c895a92272d8c4d882f31845244618b8918921f185c50d4887a19a3ee444383090192050a083c637020d101e20384589217185c5e943718c3e00ac11a837083fb187c0fe830891f739ec12f8cac91f30494172829f8002062c14f8dd291cb371c12f8c6e914b23141e688a491c7094c12c8c7291bf17a465648dd92aa0d24069c61f108608d4069884e908700ac16e884291af235c2edca0f0bb6329246bc2530482096465948cb80560b7444748c992b6044c47048a192b63e9c54e4899831e5092448c4f71bfa245c6f84889863a3f8c7ee48778c6e18f45ab4859a796179a2e7d35d113914c655288e103c6256a017c0cb0192173c3c383dd005e14c451747e78e361f9a42bcc2b091d214637d913c909f4dcc982484983da13b49a943cf89d20f3c15744bb81760f4422584ba8fd312a47d146978696449419c84530a4200343d2453388d6452c8ab87e90d2e145c9e4860127b625dc299484380e20c2241ec61f0c0e182ca4a483583e615e428087b30a420ce422947478c6e1d1a419c6370b5644da416c11924d506b60c781ad2849207e1878bae8fef1f2c067926109751fd60cd87f08eab244c6148979174913ee8a58c6b0072455c3aa81d509f51fc623589f48fd3452c1eb86fa8fab0c6c3e64081a4660cf438d86cb059a2e5c04047d186320c6c45d47a386321e8a3e0d24d02b50fd62bc81f30a3e409421283f48f6b15e43fe469f83e601bc3d9942106520ce42298fb70f4d129e19e84a687eb07cc1fa422f86322702105d165023a11ac39591710416524c384822f0d3d1ebe19e871b1bfa3d6c1a547a59ff612ea3d1d33f14211e7618c87a48eb7010486780ef08111d5e4938b828e531b44067439f86360e7a37fc31b0fc10f563ad84f71e0a493c75243738192032c2e8436986e648541ea83688df72dbc2c7409f946e027c4f746e989e64fe21aec20706ba0b848b646d781562fd2368ca8729551a5e1eb94928d071e0458c87a68cfb04644cb46779c961ac2335c63b103d07e60f681f88ccb0b6439444138826364a324c46b07a624822ecc4db0cc908ae3d5877904564ba22ddc319062a274a2dac31913bd059e18a88e282c3059c0b081b08b63046452f4579867a) (ReplayFast.packedGroup 6 0x18a43c987530f123cb43c5872f0db6001427b897506161c745d981e10962143421b82351e0a0e449ad840084ff1674606423597ae0e6c3d441e186f224a41b49309042a086c2c0811104ae1b9c5ae4015802a08d20c9d117033503661b280d881a314a416f401581a20c5c08a80051826005400286b31269005600280d1062e064c0f089350962005411e8a97042e141417f827b181e16743c28f9317b224844cf427b8a5600f4019803906060f5c239837d112a46c415f8c5f0e121f2c20241e1800a034418b8015126a078454b825314ba124c60b8aaf0a0a1dbc3cc89230e9e1eac3768763181209ec26d8645181e10c45a4427ba5a24b145e442538cf2508409587f083c300140688317002a11ac49a823d0a5600f43188a97042e50843f8819b099604ac015911722c61f241828f910bb63ec41c484e4802b1ebc0688015000a13dc258879b122e094c11e879b096213dc48b93a1164e078454b8e7f181e098c9e2859d11223af4171828103524d743cc87150afa1dc20f0c4f7122e0782129c52b047a094c0a88ea5048e3b32129ce7f03c3094c7664015800a03440c9891709ee0c74593837b182e2fe454b887f11062ed44cf8b49042e168c21d8069012e0a94179818f246a1e647cd8d4f04fe09ec164846708d21c849a281e106de005420c83f2881f14ac7d993a702a20f7438480cd01760e8e7c18b74871310ec5da437b847a0de449487db0eb63ecc1ca887507120b4c249837b18fe080c4144389847a24a47d983790eb619e4941811f2062411c42542d38a6e08f46c4815107a21c2442582d30bc611543e5882906721a6c1a5431d862e24d2068c0d1071205a40c942ff97b2267c0b78bb4832704540028c1281a300140688a2082df168c20740d181a2064c0b742418a5611ea0b7c005022a304c2b892a309621e6c8ae941d0bda086c823842708e20bd454b82ff284227d40b784cb02560abc12081bb03064ea405681c285ff104409284e085eb4e4479b4193800a03441b28115182603662b8941d10b24aec9c3842701b21ddc07782ff04e903463d780d082d315c40c9833d09fa37f2068c00501a228820acc3a31e29034608a800501a20564609915d0ae250840cf81690f350566002811501a2056461c8c25136a45742b8942116ce08540cf81690cde2fc20b4c21b04324f8c1c7867f089221ca0acc005022a0344174814b063a0bd437587610dc61bdc0ac859d02d21374609915d0ae25074a1092bb0b4a405c21b850d0e9e1d3439e8f2d268a191c326908d0be6185c69b8567078a44347604159964e245c0ac42f595662adc54e941d09ba256c52d92bb0b4a063c21b843882b31dbc8ec90930f560bd2068c005164e045417480d102b214c42d1859d02d21a6426e85e109721044092889081a3124c250930b063a251447080b50dca45742b8938712361b4c45b821501a20a94a2680688d3330e45e68699186d05a66118169183e1a668ae8571283a14ac95d821927ce11ea2f0c5e10ae250749ee92bb0b4a109c82384370a1a1d34796864d06521ddc331c37903691786483855f896e02d2298c531187230944a389b522ba078c0898b67042a3e9c7ca82568a632c9c3c28f930a62308c49d89a322ba044c2af45318ede1eac3a784dd22ce424c17ac1df086e0d2c194864b0c9a17cc2d285eb122505665598ab7153a50744ad853114b616940c78158822b0bd418c81148b6f24a40034115800a300c08a82f5047a174c00286990b6e310c96d83d70aee4e3a2dbc5b7088248cc6fe85a509b61e6c992927e8b6f101c2b08a970a0a178208ac005022a300a24bc46b092d045600282f50d32158422085d3022a188491985a501b24b6c5af9136822b0bd40028699022a11042b0823d0ba615dc2db8c4308b2313c2b085e1156e04b455545b7847a15dc1bc89290cc616da08ac23d0ba611ac25b916522e232bc80a84590aee045234cc00505ea1ebc5938561152e1a0e2d085e08cc7438c81889268bd3364c3c587650dde17a22f7c06f0d0613ec01c83290da9035e06b87ae8bd34bfc2d4832789b610c217ac32714320c9c17a80050bd2168454743698a560de44949309043619fc2c08369071d17a62f7806f0bd21e6c894863d168917be3098bfc8bd3174c2f480d700de21dc1b1876f22521de42498757053202d440f45e980de1ebc2f4876f0c6e18ec60c45e98f561e2c3bc85d306c618a42498757053202d4419830f10362f9a17ac327046b001460140d78c4248cc19e871b01b20d9452e82f5046a035a24bd1a125cd0c9e24b849f00de0c9c2f486211bfa136c4e08f870b4217bc19a45e9864e17a4321c5a1138117a6193849725c2288a2efd3770ea1125e1938389800a28821b2c37926120e241194327864e37f426d92330b4a1104002836500de3e1c2f78613226e1684548436588820d942a98c0886cb37f426d92330e360cf42e983650b42310c96d8a5b0b8a125c286874f0d420d2c0ef894924ce073c34488c9080a0f5c4504497892602d424b43659bfa136c91985a50bba1dfc3a983650db1157e10a825716a1118e980926c825b1104096432788820c9c037849f06c63e1c314878b0f221e4c33487530a26077c23185a10b3e16642af8a988bab14ac144455fa6822a4c53893010d05118e26d806f0bba16941a583390ede)) (q (ReplayFast.packedGroup 6 0x34e09281ff015e329c010842303ce0b2c31b85ab0ef5026e7d1851b0a2e03a466e923f03da3f9c3f481250a9e44cc30f8a0b01363ecc88b85370a7607041ca8071220a0d2430582dd138207f442784d30f92033416191b1222a034c057842303ce284441985ab0d821ef421e814f1185034e1718001140a0a5c50089f0813703a47d1923f0692213c8d889c105be1d2c0af88c6806f00147f387e9024a33742a791330c3e016c069815506961034194833908a6148426d82b109d2033c079809b129a070401b82c9015e329c010842303ce0b2c11341c1a22e221a01bc00500b6034c1f38fe70fd20494899850302aa0d2c20683290672114c29090bd056242e44e085d51f8a00dc057842303ce16ac92987ab0eca22fc0ae815f194500de0e082e305d600dc14a82d285d737246e58dcf074e41aa171c4d920b63762169cddd1bb652441d391da81a73e8c30f851b0692034c421821d00a6411420440d39f46146c0f68cdd1fce187c1a482d3109e034c421840923624e04066837d12be14d4414856d1d210b7e7d181250c3e0d2442791b105a6062c47c8dc485a70b448408541003601c402e42c9881a07fa158d3510f490a6e228828f83f217aa13ec26d0a8109ee85e8391072a0d842684235889e1eb202dc00500b605540b48571283a4aec227845701ee033c9d482310f664d620a1c4b508220d7c09281428457048483a802b0079071e33392a904ed016e002805b1fce15e428281c71886304c60b935d181216ac0c241c79fce15e4282816b056a305c96d935d030b142444e416b8af214ac25d828918361c2441a40a983e612ac3af92a7016a0fd4274846b04be137c30081850f65016e00280810a16016c0548a970b42304a054c12506be12d4208814317b23114054835f176a453c1b68b8882870ad42e38df4815314ac1448a3880b7001402d850b1886082c96d405b800a02042858c17010208ac2858c130a164d7431b823d05d21e7c3ac87690cd208d405482b50e2a22740e3805b1812154c59b81bd1741016e02d8b9b0b662f1202dc05b17420c3c5e440a98a1614ac60d80a90a9e44b4951827b145e02e482f40a98a5618dc3cf86690e4219043708143173625044d68b5b178a0a3c089825706d602a20a1c6370f323cb4419925317ce10dc19484db0a420c149be815502864f240b5802b243e215a11aca6b14fa2aac2a9830e8457142c0408379059e14141058679056a304c60b935d0e2a136c7258fbb08124a0c21b9489226e21cc3fc420b86f24c24040852b04a228bc01e821b019241d434e419386320c6c17540a9842a094200ac0a91269001600a800501ae08d2072c1930b424b0206bc31913e5001614d800480b70ac402d827d0d6e3faa002c22b046a0054002831b121a2e3c5c88a630b42031c037820b01ae26045bc879b02320392105cb950b56184c53185a100de493438a84930f36082c271422b845605a41158235002a0014037833d1bfa136c06b879b0696077c2308613170508ae115829b800a0362115c235002a08aa14cc6290f2219a42eb422b80de031c1b1822b05322e9c9868a6c845701bc53080c7170e2e0c2d0924d0ede08aa13ec1bd00b609f4197427b983609d211ac005002a2e2208ad2db263a1e7c3b48c09181e304c54b81bd169100f660d885f145d003e98e92db0f321bb43cf87690ede1eac15a803d26ba191c0078a97181e0c9c5a4403d986e4e540688c30802b005401e8115038b0c6450c4115800a045406cc16901b1045601e8115180100f611a803d002a127c037827b038a1acc171925d0f3a18e496b427b822a08d400a82538632287a11ac03d002a04546fe84db02d20cf41a581df0f1e301a0c9c319147d05c62b892a327ca203a083c3d7296900f600a806f093e0d8c314878b046a00f4083863f0535041e8948319020d00f60b88193002a08d401e806f093e0d8c314878b04f62d84129427b800a12c400a852b0bde09ec46842538ede08be18c822f0b3a28720b8c01500de08d40c9849f06c618a43c48f2d06320b2201ec005046a00540b8803d000e445c8d0825328421fd2129c4b70242459201ec46b195e00f412984b682e30054037849f03260d8c314878b046a2d4c89482d302e200540038fb3072a0014295840f02a20b7a169c015046a2d4c1b1849f00de44a41bc82d30cf20b8c494811f1f66004c94183e501763eea171c7d10b3a4972169c379046a064c002801500de127c1b186290f123cb429589fd21c609440a8875b05be0b4c164ca2326ee0b242ef42df91a212dc1ea879c85934aac63642358326001406c41e18fae157a06cc5712546507495d842701b209042e89389275208c4a4f81c326b103668ae821b2576411c06c857127c6507495182f50cc6216429589da8327045400a81e100de0e7c0028577046a0b24a10819285930b7c295938f07ae35da0c9c7d70fe2064c0034235893e4d7c31487930ea613dc4ba830b1e362ecc3eb84b083c3045400a806f093e4d7c314878b0dde00140f0871d046a12c416f89fd0592001c22c8aa90a763c4c21d8bb285bf305424f924d04ff09fc54a42c98a5600e41eb84fb04f21bec26a86030c16062460d85ef060e0c945b2423580de4d7c1b28007043608641fb852b10a20f6c0188c1b145e04ec42f41e1822a0054037849f26be) (q (ReplayFast.packedGroup 6 0x1c403ac7d5028501c600c80b300f602fc06080bd1c8e474c42e91c308ba15fc280851d0a4201bc134818d127901be0468091000e1f7452c882480bb0064059807b017e030405e8e47096e12f400587dd0fc21f6493687d280af0b14414403da7564e047cb402f82ba091200ac4ab10de19fc02b400d895602d2002c03d001a0054002802f00ba01c43d18015000a003403787b300ea0ca4a14850680e300f400a802f001a1acc0ad4063968601d202ec05d0ebd00be00680050af20014006803d002a01bc03f87a3005e0f643e0405b86c618a4031878a805f00f400a802f01ca0054002869f001900be00a83630c4a00f42bb806f005e016c5a99128807b0014006803d2576017622b8074807b00140068579002a0d8c05481f300ba001c03884930ffa386c5b886370b4200f406d8184807b0864295803d145e306c09d8339038639040c34071800e08542bc8363015201bc314878b0db61cbc03189eb24d6046464b4063a49a1dbc31e87470352017a02ec005001a15e400a8363015207cc037816b00ba124c3da8e1b16e22f54292851f0b4210dc26d8b7a80bb0014006816b0af200540f9802f14f62104231827e805f2d841b1806f22510036002800d010248cc19e80631bf9003600a802f001a234431b87d100de189402e878d119a168c04b86410d4e0584a5383190e8901760c987d0801b0054017807111a201bc3128005203e1694006849d096a23f4797400d80ba0032038c02f002a01c43e8839f0b422344308863700de44a42d086370c821a9c00382150c4a1e344668097068605843a294a680e3005401787d1073e1684468806f0c4a01c424e924c805f001400a802f02aa022c003857125760eac22b8234811700140178451257501560928df31e0e3a9c211924f03cd00be00280150116001c050802f04360864238806f0c4a12d41af827b250e0ab43c5809b16c2015204dc62506be12d400382190a5628bc05c905f08ba1c5c04d40a1800a0054045802f000e01bc1b180a116c2297453c92ce8143086c10c84710a56214460d8a2f007a1a4c05c80fd26b214ec34e402f802a022c5a9802f0137001c10a806f0c4a0d7c1b1862922521e2c4f580210db61cbc935402f800a0054045800716a6086410d92a9042a01bc28182e90cfe0d8c0178a792252124c70f88210f1a2334244864102220d4415280970a761a9c07a80fd1a8a03840d8402f8a5600bc615822b091d022e00280150c4a022c04d8849079e17542e380a106960ce42298674814307d41a480cf04621c7c14982c68137001400a808b00de02d4299871d09260c6c49b831b11fe23642f489308117022c23b801500de026c9ab8eb70f8a02bc8dd409b96a611dc03793d906c60ab4894878b004216843978c6081170054002809b01160c6c492409b800a2d4c00a806f0c4a0d8c045835f0c521e2c397876f0042168418d88da81170de410582cf250619e480e869680b70f5c9c74015800a016c00a9233067a37f43d980638c42232c9c09498806f0d24045401580c60054002803700eb07cc0aa87b30672026a01bc0a100c6001400a81f3006e016c05b845716861d7c31880f3204a05ec03a80e9222e40bc0cd8a21133e1c345ec824710c604646d0800081d314ac9db929b0a8200b452b40a180c6001400a80e9000a016c00a80630142199c0f992b5049600dc5a193510f66316c17e88d7144102860f992b508a2101405080e982aa1ecc19c87f6814321545a14063800a016c00a807f006e018c62185770a0a1ecc1e48329056a173c60b4063800a016c00a807f006e15dc050818b01d2098c3cb813b00c5062e04e801b00961e5a074c005006e005402d80a1284203a41e78719019d03a60f9807f0aee02841c981b506fa219c0bf813b08ea1ad406fd0c10f650286725935109b6175496d82b5182e4d7438a407fa84207cc3af92a709561094280825f0efa0c043d9400d82aa0d2c19c807f066e026c22b80f3001a40548e891628137033c22783bd0a41003622b800c80ff0d2c19c815506f21fdc34b8033168501c62bb843480bb07d4228837908120a6c7dd8678802b00dc02d8014806f001402d80370fd23f9c30f86cb094e48cc19e8c7b109d00de0028fe70fd204948998cdd0c3e016c01b8071013601741a59117025e14dc95481c106520ce419d8fb903360c8416e824d10b628bc45888b3114e46bc45c405d9fce1fa466e854f226605540698fe70c3e474403f854100360c8402e409b80e200dc0028fe70fd204947d184930c3e016c04d82150696445c09781c106760c8416a885b114a2304461836d1189026e01b805b2266282c03880051fce1fa40928cdd0a9e05541a583290672026c21b92290142037c7e288f9174602bc211828703cd037e295837104a102864e489cd050e271204dc3291416049429084db2172270406f80a1013601048e8818b04a2495c17140a18142033c0c5842b229a084417140df8846243c325409b81e64d4441d8c67081501c601b80051fce3e8c2498cdd0a9e44cc3f4861f00b6077c0f6923f01d2145c28d809b01a63ecc88b85370a7607041ca8071220a0d2430582dd03fa213c26987c927020334153911503fe02bc653842303ce0b2c2d58ecb146a38547268ec91da6337c06f838283ff049450288d512220b2c6f08a011d3d) (ReplayFast.packedGroup 6 0x6340da87bf126506d60da818d0fca18bc30086350926202449b891f11b218dc08c85a124de453a0e0c18d038223620e3c07b0d7907060e081b5836a063449a41c187ce07040e380970fca049400082e50c6a124c3f2818d123e0b5c1e681c386da026a0e0c18d0622231a0dac18d000a0c5447541a9862e02a600288bd0151063618d818c832b0014585418d831a00141898b0a83270c4c002831b12dd0636002831312ce0c4c3f281250c6a124c40480050136044c0c9818d160a2c245868af10aa616ac31b8df70b8e438c524836b0b42453a0c9c313000a0c5c4ea418d824a001435e908714921efc000809715c1062e00288bd032a23da0c3c73f0de227a20c2c36b18a9060e2b781738c5e18d430093e7096505ae2b2818081130e740448e7107423c143228f0882c31724161859282b74f0ca2a932d09a5027e2ce828105b6027a0acc2d91d0905567508f190a963c020a1cea30a923c0a06dc1d501b603dc8a64121886619549d44103824a04840818488824718243028487024504ee1c988730f2d04d624c809a822b143c0bf4105a70e03bc35e40fd84f2279426340d98ae21efc06c407380e6026a07ac87b04a903a64b7811915f9039618c8b0a81c30c5451040db899a50ba06bc4250e49034e3038609021d025604a80c7853e2e8a047c08f018e0eb41d28c9c818f396c1df8c9a817f001411040b98492288204fc32d036d026e5c180c7000a026c56789f3062a2e242b988091716298405c8b870b56168404f832d166902e60028acf062a2e241898909013627cc2b98ab516ee18d4249862f0c02202416b915d0a7a08544bf836b0799026e0028311159d024e03f856f0ae2035c002809a8103001404080bb253a0f72040c07f010214dc2b880931f660f8c1ee80cd01960e8a04dcadb062227fa040d3bb04a2022c03f856f0cf602ec2b88867041a14ac0038081041e4edc04d88d70153233c4ee409b8136188c41c409b8cf6032c9b78481275e060a04cc31115d9023e1dc8ca080ff17b40458421012214ac871912d011e19ec04d84571aee2194235921f0d7e072404c851f095201fa050c2050539026e04890e3225a108433d808f0a56024c6bb908f08b611ac90f80ef0136080435d869501fe04141f5871115e9026e002809121c61084295912d0cf635dc235808f243e026422d80ef211e00dc998808b0c461c9c90f91790136121c256885b232e231a04dd21f08d61a54015819a81331834103810b0d75024694a8de525b9023e049808f01222194343409188421dda047c42121c619ec27693308117022c81d842b21de16e425f8776811b15c404685411f6217aa046d08b0bd5022e045835906ce150429e85710119022e04583de811b3ecc9e7808ba63610b432e4083940a053c0fd408185ea321203fc0050c4501e68788f3d0bc901d6336820680e307340e7924680df04d4124405da48e3e5c2788a8680b731949c140378172436a014c2c1286a3e5a007d1f9000d0016002802923a6003c04680190122009c01b9133043a016c721800710c220fc44f88170fe6209404b8281042e35b202dc005001e030405e80b3017e3844049808f00b60cf43f3937d09ad016e0078005018202f405980bf1c220064013821d00b644cc8e9881d01062214262822f2499016e8998005018202f4059801910ba470c00387e70a0201f440b8917043d00de002802923a620c400780c1017e02f404985cb2466016c7f381f302da00dc411828301061e8c894405b800a00a48e980bf0182172c919800f0166006403e805c801f003c2bc800523a6003c0f9850b018202fc05e80930ba205b4a0e80371046009400c812900b651e43f788791b660aaa02dc08300b500de01280190252030405f85d1011a023c4518869056e226c3f9400f800a474c285808f0106030405f80bd0126023401280190122003c919833d0fce172c8e18571103a04a41a5809902e600dc26b400fa3a620c404180c1017e1744a0e8823001e207408a82832251003e06091d3017e1744a0e88231062020c42e91c30afe003c14188712251017605980c108be02fc2e580bd1c220064048802700e21f3c40588131032201c3ff94bd0b5e110475d4029800a02cc00c802900f2030405e80bf1c22009c02e806f00e3087446b406f8f760c6c40b405d800a009400c805d0242030405e80b3017e00a47088e47069a023c04984d7060a0cf48998fa30646124c03780b3003201e40418027043a034a037c0b3003201e43dd87fb100a1f8c4008e930d45017600280c1017a02cc05f80291c22391c059801900f202f40468025011e04840fb87b6805300a400291d3018202fc05e80b324660cf46fe85cb25760d2c28c81f6805300140128019024200148e980c1017e1744a0e850b00ea001406080bd00ba182c014405d800a009400c806f02420172037c005004a0cf4447405d800a474c06080bf0ba250742858075000a030405e805d0c0600a604780930a1601c426b8501003202cc03d91d3017e1744a0e885d091e11742bf85210692001406091d3017e1744a0e8029073202cc05e8e470a16020c037844d02b22a9c15a86450dfd01be29d806e80e30064059807b017e030405e8e47096e002c3e6405d800a02fc05980c1017a391c1848329004a43348e985d1283a00a41cc850b00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x144813401d803a009c03185710102001418c85bc8103009c2a780630c7201bc2b891290b3600142dd4063804e014e2b7857101010076013856f00a6007400c80510926148c2f186570cba18840eb835e80a7009c2b8856f0032014428f84ab0089010e3ef8cdd02c1009e0c6806f008612ac8ac801d00a2009c29f853d1f0a39040bf87b301be1592026c65b01f61832013c01d00a2009c029804c804f010c255806f004e4f7c297801d001204a410e80250d7a05a4031404d808612ac0378027003a4f7c297852d22b2013405f8030809b112435e821c804f006c0268543009e009c00e805102fe00142b24053834605fa026c043095e01bc0298007009a14b425594050a5e0074028817f034609dc3ef807d80fa267a04cd3c70a7d010e00c80510a3d007600e804180a200242f385ed089e115c002834b0442189a00ec01900a200748458520803b15bc04c85711e92010c00d801d008201bc0038051000a08dc1a5899f14424f040d240998032014429040938132283200cc0190ae2179c95d8457017e1a04013c05106950066013856f00320206510804b800a52ca013c0270102014402585e503b214543be818c804f0204004802681031294028800902420d2a025d0590bd9006603780070032014400493c5009613bc27880930102141a049c6a90d9e033c919841e80970024049802786e6053200cc0c1017a1404a2580c1017a140404e80270166006410e804a813b030405e92bd0a01024e2f5844f00a20eba044ca3b06222cb2037c4510bd6014495a806f010319541a5406f80a2114495a80091c8617ac5a182fa80a301bc2b881f300a20112037c1f3031901462b780510a3618d2028c56f0bd9012e3548e43000e2212023c0910a210116082818a8013474c0048451051e002422885eb008a011c20283d70a5645543df856f21de4ad4292942723a64d44280868106aa12d2023c0090a5601148aa87bf0ade11442a083fd0a4a16542f585cd005612d495d80410a1e001457b404580121efc22890ef256a14ec7c5854d00964d4404e40098a56474ca138009008e012c022806f00a202049df874315850206028852b0012011c029853d0bc620a4898834a80a3011c004806f234214ac029853d021a0204022804f284e0e5c02885e30a361464414914d03e644c4049835f0112108c848406f8012011c10d806e8103011c2c685b9229a44c40454051a3a60a3a023c009021a007429591d327fa001c2a087c9008e0dfc04085eb00a232441af84b5017101462958009021a4ff4003801d0f9215040238081133e0134028801f23a603cc03e80db0a410206004852b0a8201340288047021a001c00e93fd0f9214fc00d85e3105202044cf807d18ba066a040c52b0a820024023810d003a4ff43e481f311ae02a203ec2431441002600480d70ae201f40768f4921de02dc9df834b000a0d1a037c52b284e046a004c00900de14542f5851723a618c407982fa80df035c8e9806f0bc607e4290406f81ae15c42959427229a17ac0378c8907ba3ecc2a0406f9052035c2b89033001214ac763929b0956487c9e488290a82035c2b79427229a141c037903b0ae246c407b84150216020207bc52b0a8220a48d8820f01030c14646406f869e44c42a093bd06b2487c1c040098a56509c8e9806f01ee020471d868d001220a2040c0d70ae203dc28e85e3105246c48a6806f010220a47638dfb0702051207bc06f23a6146415e406f81ae147c29285e300de076c07b406f81ae15c429285e3105246c48a684570a3e15bc295942723a6022c09d83db09da033c14581450a760e04003801522ca288483a806f1269051629590330a8104ee2f188290a563224280854101923e0a07bc52b284e20a4283868a81af44b46c485e723a617b422b80f70a56219429e807f1aee4ef406b86fc82374e9c7d983dc820b052c0d440bb869617b42f38341058a194407786b8814f00145e3893e811f00bc189818d125900be0178005031a2c0a041caef087e2cca017c13b036a0014041862f0c6a180424980bb0bda026c0b9802f028a053c29e402f800a04ec04181b50c6a18bc30080bb0bda026c0b9802f07de029c12d853c805f18d431786010176026c0c8853d04b600bc04740bb831a0014998853d028e096c836885b1ee2099a041c13b036a063400281a9010604142f64083836a04ec0ab818d000a116404d84a102e6020c0a980bb02ba37bc08d8051213a058c05b807b1a0505760af815d1a061be47304153831a438c0a98183210e12dc12a418381763bc46c683ed1e2102ee0c684b68107026c0c68459036a055c0c19087029e438c05d808302a74a3425b82ee8177438c843809b031a11640da80050d1e3f9405d9277038e06ca0a7c04700f603b40c9825b02a637fc0a78dbe82a7054c0ae8d96832738ac0a98e608307063422c81b502ae029c088818304b6320408d41838136063422c81b521c603e49468e6d07d1055e002831b15d9046e0028e611bde3f4c3478e2b02ae046a0b9c43b10f904ee0da818d02e606a40c68183237a04ec00d81b5013612840c981e303c207020e3cc551812154c59841c1836a064c0c68005024a044c25c8dc112aa1a143934183836a0634002818303524f942f68455038d06d600288ea831b00140c688eb031a22bc0c681c1122a) (ReplayFast.packedGroup 6 0x14581823d000a2c245828af100522c340b1810c805300140148329157a06b44b34165801215da090c167027a00142578809108a059411e800502420b0491882370696139c12c4167847a014a0b2c311161a058e26e8b028243058c127812082c73aa41308e8c827b0c440028b00824324e4754403d867a00f2081c135125503ee2ce82d914dd03d695d806281cb001497640e1800a0c6418a89d6807b187432d88cb007a526205fc02f062a24d2049cfb3222e04f2046c48d024244a2031c02900a5009e4a889cb00c60eec013834513d900a6404856f1ea6124c404854f248e18740148135000a02344638901062223d404d88d30b420cd43388102811b4cf4923802928060d5427c40818b3e10fc89b85a50cba17641a54063800a024a029c05306220382029c00501ca2752014c34b00a602fc0b181ef03d20204031802913a215da040d23f1ea605942bb86010d520232014c163069607a40f78053005a0014031809b0aee02a47cb802918e2124c0cb808111ae14ec42540818c3a153c50f8707109a0cd407d406382c60d2c0f480bf03de018c01680050d523e5c32c865d0962180c30080810a8217ac9c183f91d1e4f5426b4053800a08840b18063069620240f7802d0962020413d853f0c02196c279805281030014867911704c60522029c80902c60d2c0f78063005a12c432c805324ce026c07a886705dd018e0b1834b000a211c1f0816700c61964a1a9197092e16dc51040638696058c0f481ef08d6470c0b68081150e193c26984d1220e018a0b6c163108e18041a5816703d207bc8e1865d09e6033c00280990a7e48c481982c682cf07a40f7846b238600b42bb86a90bd619749c18379195e05e424741658cb2014c2bb4163869600b409a8005008a231c90c80a90c3a3e5c2599435092e235a063c02d0c06181c239846b0cb6143c25880c70301058609a893482bf063429d848e82bb063c23e8731030d056e21f859f04a244b41b5854f0fda2a6c89b4157805a4c2a0a9c59d0451053e24f809a829b00b41444135862604d206bc5290f06035a09ac135062e00144ea814b0ae600ba0a2c4a9015104d618d8194823716442148594822f11ac82c41139152044c08b8964815345a40548145026a046a0a2d16901523e8c58440a99ea63e8c0548b0d01523e8c31a857313aa05142d586370a9e09ac52440a98c6a15cc1888f531446051418880a901362704096c5a1025902a631a8311015203ee2b98a18815303ec0f98135015103ee18980fa828b3e8c31a8573160a0c4450d413d87be52d209ac5730c69046e1888a1e80a3048408d8051254e1d7c21281f3092604d409e813b09fe48aa09ec11b0242014495381db06a904d60288121023607cc2498135224a04ee953875f20b205b49458a5c826b046c2bc8050824304d418a800515e1046e002888080a34be4142849301e6063429d8050822b0b3c02440e5800a0392086c44104450416482800502cd040e47780fb811e0c442b988c681ef040c24840f38936001a075c32d244501b603688d7118d027626d809d09a1037e0029346801b217400640db800a18ca056c0cb0159035e2a988b4816b217405a40d590ba1f5a063c1d9275d009601283b4818b18e409e4085810a035205ec601173102e62cd83f0815b03342c440a9895e3f9c292851f076e3d243be801b248502761e287ec81231af403b80bb03d21aa2043cc41133d018e9799162808321cc2bb402d9b3e13ac043804103da1ab40fa82af019e491c32d865d0b8a180ca1b9107220a00b41ef80630a3a07cc33c84b480c7021c275804103da0abc6cf86ad0cba07d406785c50cb6180ca1b9105005a0f7c00d91070c1e170405692471bfa07cc0ad851b1bf637941af807b01ba002c47a88f7160e23c462a82988083021c27593f500c60e1c32e83410d9e066c725802b008202267c8882880c74fd404484eb1c960f4c05b80ef079603146fe806309561ecc328860d08e64ebc08a4063811213ac72580c500c612d40b2864880c713ac6fe93f50112056c05b82af08ae09ec4298e4b07a603ac07783cb0c3a08fc222860d024a00a423984cf10b6024498886bb00c6235c44680c68123026c0d388ae81131bd4043c4eb0196021c9fa8421055d021e06584eb055e10b4455408189e610b489e4079817a1f9c110406fa2aa001a031c8a7048622ea028c051092101562cf897280a716fc35484f50d6101460278102808f187425a404187524402013c0050111002600480530081006623591588013011c2b8802700120064028805509b613ac3d1848d000a16d498087a680ab00640378007008e15c47d98055004e098c31280510a42147c15784d5211612d40e8881480ab01bc028800926364a54290404780c6009c004848d00de001c31280190a7a181c296943107a64fbc0408873033217b42f38079008e1454343812109b60b0c3d9835f00a90206004801900de001c031853d2862181c0289117296a515c048852080c701bc00385390a76009c00480191f0a45646bb8209010d009e037801908d6002401384891466123a013c06f000e0064013853b00de002452e85150bd9009e00c805100121c0200ec53b0319006600280190012009c031857125090066013806f00c615c42a7801d003218e400285bb1652166c89440198032)) (q (ReplayFast.packedGroup 6 0x13404a808b0147001409a871d144a16849834095824a4f146eb83b30c4a0c54002813511e60a040824093891a329c4c6859d2252001430a8112809b001400b862502ae049401684b9190e01346228dcd1bbe04d498382a11449013618a811280870a34148802b020d005e0168625009a005c25b80f2802f01348e1846b005a010c8b29171195e0ddc29c801713c20d5c327865310520d2c4aa8f828087010c026d1c308d616dc026853b22c645c40bc811d1d1e0d2c1a0833d0256487c329835c809b00b400880d508b216dc235809514ba024c026916302f63a3c94680f90135024e2358fb3222e024c62c8902812b16dc87184a3012a16dc8e18219009a0e3c8b24095a34211ac973903300ff20a4031c65100c501362db848706ee14ec00891c3043221cc61a807f000a0fac026827521120d2a03fc48706f220ec29d8493091a29e44a787eb226a26bc64140438c4a00b425b4037826a00a446340358272077407f817e804b15bc00485e70bda00d48b4803701de04cc3489387101218bc0be857b0c0618140b88025069500de01a856f254609d40218276806b02542b780350bda0024899862f265218049f3803705da01fa04ac0350ade179c66e94350bda002455a80a9026e18bc00f849316a6180430780990a7a200c1b5838107f2465c9c78a1b01c628441a98529142e17fa03fc0350ade17b42f38427001201fc01b938f0ba1007e00f8fb327c60e4c9ef407d8286151c2a28e9a80f3124c245879a80d712c449484b680b326640148a1b00f2013c0548493088a15cc300805917624f9c29e853f17a60dac10a83cc80b3013c0148a1b0a162c142b98999152201ac605805917fa18dc189892f156a2f4c0b7809a80b30164027407985b22d1a036c0a90c56125c259404f809e302202cc0a9095e0162035c61d088a00a450d4059826a24ba027c005062a2c1201ac56f004f026c02c804f004e0044045800903222024258877507fe01140a5802909621e6c2e9806d1a1a3a9c6c7803500d63b3a036c48d144101662a18fb30a7a1804132804f0022002404d8827101212c2027c8030a7a18042a1853d0c0e51d2013c5ad0fbd00460278379004e004400482f90bd9004601380110c3a014c31086bc8023022c027802700220de41bf80a306ee002402c89031b86062426582090f2a05cc32f8a5d227a00ac08585e7270e17b429385390b4a17041c680ef000e0c2411d827328fa016c463882b1476272c4f683532191016e04a8313136d016602d8341067a00240648079004e02b42f680ef0d7a013c1bf8027002200241bc80b300f2032402d833d068202b403685ed01de074c05192e700b214fc00386b501a6264c415807c80db17b40778341067a121c86b86bd193e075c973806c815b033c35480ad0bc9016e027800906f2196c02d80f480f3470c03c40b3803202cc06091c30d9e1b1200cc5e70bda17042b1401186ee0de400486070c1618b400c846f06b6120429f807910e6004420d880302920112013c04f06f20dfc04580090ae215bc29a853b00de033401386030c1611ac24080c90ce61f1c63c82391bfa1c6c3f38c651eb650840ec813120a224d2013c08b02da013c1bc92d90ae215bc1bf80a30a6a14ec03780090ce6009a0b6c04f0a6a15c41bc8377011605cc6e1816d227905ce1bc837712061d24199810b25e60822066c04f0a6a15c42b7853b00de0de41bf80a306ee022c0048485185a19cc96c8026809f022c00480cd238645c423591631d1e4a743ca86e9009e15bc25b8233125205e4103817308123eec7cc8651076105ce22a86af0695013e04580cd22c611ac747929d0f2a45c400480d527ce150c25b8601088a013c97340cd82e60cf406681830bc6150c2df86cf0a7a181c077852f091e1af49dc41838bda15bc95d805282e705cc00486c5069505ce06686010ca24b4c031416d8ca6018a066d49b283a014a013c029004d022e004852b0b1a16e4066941d011615048198f83234206fa045c0cd282a16341bf837901163e44015820f22764ef490f865312850336a0a85b90b1a14ac00480cd0a82080c7c18f91037e0c0c04540cd801250542c690ef07f200dc988828c81930324066833f0b82473208dc11b14f105a6617800682cf3ecc88b847482c7039c005412f825e47442a04153893e2f4203bd1e517a1013629582191f220d044148a8712921954328807702fe4ec4026403b932221a40a98c09151208540b4941d15fa16942dc8b4112fa0b5c5f4859d0a52160c0db90c90ece1db4195818f1f261b34189825700760a8a0a9c219257650741208bf10c6e2a245f4859d0f321d8c5f48bf1151230244be8152827b1cbc3b7847912ae16844c74121816a00242b880d5096d03f6376873b031e03f4893410d8232110c173404b8ab6026a014c319005100be25780a88053012c0028311062e23ac01488090ade026c30e8311000a3cac5818b09157a18f40904029847a04f4017810d005204de2b7862f0c06180492c853d01323ecc88b821d20660e0409b94b51bca17b2017c13d062215bc017413d86220014586809b027a18dc1888005161204860908a48827b04f40028311062e23aa09ec0a9095e0c440028b0282431584341410d895a02a2014c23d005202a40294029862204840b3856f095e12b4249809b027a) (q (ReplayFast.packedGroup 6 0x452a00cc61d00a5005e30e879a801f003c00b8573026a002c49a81f31806002c6048135126a07a40f78c71011607cc00b875513fa1164002852b0b223c9400d854f176a0064609401b988e31442a58c48803302040ad923304420cfc35787871f062fac36b401790120254007800525460fac13a8949105207cc871912d211205dc0579165140d003e00b800f06923e5a007c00f002e01c430e89490b8a170c344852b025e02a41a488090966008c01e86c5130601b423587490a82235ca36812300b6231a00bc00f01161164295800b18121d542bb912d0a7a05449ad80171292011200bc07d02a9003e0f681f518e2474c004802d0692196432e805d017a15dc00f400b8036006400b80050016024c296848d001e14e401c80490cf1003e007801c8017006400d805f0126002c00e806f0cf202d410c810109064dd200ec48d0071003e0378929001e0de408a401b800a14ac00d806f013609c400d825106d614ac0378c870116005c2ac8315003a1ec4072866515f62b1c08c815c803b1c3c314930d0f1229045258953269e03f200dc01b002e002c03a801b0a56022c00c82190c4a15dc9f3401b8032050404591d30a56189400d801d27ce11bc020401d803214ac5f283d123a6002c00e8677002e002c2b588290caa13c41668c70803b006c00b8019028211d4084800b0a56007410d856b1052039c3128079096200844a481808037006400591d3002e15ac41485c5003619541a586c5208a145c055401b80160064295860d05c204048af9117003602845f283d123a618943588e4b00f212c40dd8021804214ec04a40218a561894258808b0016005c62a80bb02c6240405140198016005c0038005003214ac5f284c90576081c2b587b88033001400c8009004d0066002802100320044013c017169a014453c848d009a44a2010c017000e281c005852b17ca1ee400282ba8033005c0038215001612345a6801914f2001404d876f0e9e00842d2865709b6009c5e8849f06160cd45d54027891a126415491290bea1854571810d12c5008653c8b4d091a008489485f10be6185401391512646107452280fb15d1009e03b8afa80433ca424c80768033009c00282210ae200640104027800e002c00b8061006200140138537003900c600b8007140e3ecc3dc8b4d091a002c0184061802e001c5038fb30f722d34246800b002200c653c800500a207142dd82530ede198200ed11700ea059c9ba400b811a005c301806b01660074003860117ca00c400580090c4a35dc2bb834b0432011e3288088806312ac0528488803b002c035803101623bd400e4031816601ac004860f0c02005c01887b9023612340288b7e806302cc00380171f064f1410185cd067e01ca00ec34b0ca6011c28f400b80d607cc31081ed028e07d405980070012183c30180170182086c03d803101623bd44108047003a315400589010e3a0c5405f401d803a001a018c0b3000e030403581f30c4207b40fa860f0c020e540188349003a001c10d807b028e002429e80f704d2124c28d85170cba169409a809b0e3a018403288e6806302cc00380c10436086403581f30c4207b40a38017024a08840cf93e90061030603581f30ad102ce03586210c1e18043018017044202cc0f681f503e60d240cf814701820de41ba837d05a2049403d804727d200c40558569043208b413740ab83ea07b42298c3d01561472060c1470012189462a853d0a82411420485192116146c22981650cba122413485c506be049406e8b4d001623d405fd30d11a502de18a8b08816701ac310822100fe0d2a056c5250f66011a03fc33f0682194c417406b8c1e180400b8625011a022c03f833f068219440cf914d10523e0c1468c87000e01bc128806b00561e6c287836b07fa0d243e1866b015901fe03f808d0116180400b8625069602dc0038be5140e0e444148be308b2252462a80bb25f212dc05940b7869602340458601016e15045f2904507a249a205bc601011a01fc1a580bf13fa050404591d30c42181430180170c4a0de4258879b018202dc0f780f1033e051c0928717018d03063128601011a01fc1bc879b09620d2c05f89fd0282022c8e986050c06005c0608f5b08be197438b85c5129206ac8388125018f043c4398c870145030606586d0817f474c00b80ed01760df403d894903d21b448e640bb84fa438a059c717014502b64c4813d249501fe046808b002e17ec503807e811b02343108093826a1894110805f0ae2024405f408d8c42005c5a68051091a010a039c0bd0cb9008605d86bc802f005c01686250962008402fc62500a500e602880390119008601080ad0a9e005c2b8800500a200e4021c093144900e631e863903960fec02f40218042005c312852b00e6001c0b480390606001415f89490b9a010c01580c7025205aa039c08b015a00b4312853b006611642bb826d13fa01ca056c02d002e2c8400b80ad01661232056c017015a02ce295912d17ca0f5c057d12d0a5635dc5f240ad8042005c002822118a60244046c0930119024601380910bcd024e18a8a4e811b0234026c5f10c1e185406f8abd01f62922010c017005a189425c80170c4a055c02680930116079c05780210c261544894863d0805024e0938092809b1894026854f012b04d405f404d802e18940ab8125188a) (ReplayFast.packedGroup 6 0x8601984db246e124c0ce84892876008204dc3c30135008626b802081670f5c01040b1a3a60da2057c025024102b6008915c812b110404d40918b4e013a045c0d1009d0186128836b092a026a008c005004a088400885710122025202bc2d905ae0182008c08b007a00440278529001e00a402b80fb008d006e1f383c5078e00843ae801a8007000c5ee4031800600c2055c00301d1029e001891c814b000c49a40878006021a051c003123102860018754813b000c621409980061412049c0030569023e0019394811b000c3a0408980062aba041c003112d02060018bd880ff000c609407d80062c2a03dc003169101e60018c0280ef000c5da407580062f02039c00312a101c600189a880df000c4ad406d80062bf2035c003154901960018c1680c7000c5f8406180062b2202fc003168101760018a5280b7000c4bd4057800627b202ac003136901460018a0c809b000c54b404980062882023c0031395011600189dc8087000c4cf4041800625ba01fc003132100f60018c0e8077000c0b0403388d60082016c6230575000e0028002803b1344010401b929e458a00bc13511b100567a984af0a06023c2b98f53095e00da003c02d0041000e04d805f000600240038493002e02d400a40078c4a017c0018571012a001c06a80158022002e004857105ed001e02f803b0006002c003857125460c5400a801d165d0056001805f0aaa000c01d805f062a001c6c987930ea61e0419492bb086e15c495180090bce4aec1a5824103be144c58e40078016457410a8315000e364c926878b0b3a1b6c3978a47105a254a003c00b15fe29544b8859d0b61000e00180150076001c021401580060142003c00b0449000e02f91d30a5600f40198007002a002c01d809b003607cc1a580032262015a00dc13501b60c541c5894b11d1005610c801b0c4a005433f803f02bd00ce01e805f0a56006c8e98625006601bc00683790432160401fc00b0c4651c2019c03b001600cc01f831516662bfc52a89710b4216c201fc09b09324ab2019c03d0076026c138803f0c2218a43c5872f062a1ec457d941902320dac2098033004100fe3088637062a4c345238953023200fc2098020807f14ac0a6403d862a02dc01d805f013600f4249849f002e02d4572800b087a167c5918833163500f601d809b007a002c01f838b249a2bfc1548aee807f00f400580b7007600fc57f8a550b4204fc1b580330b0e2ca4986403fa49a1684524403d816e474c02f81350c4a026c01e8369014e23c4469800b0882168498b80da807b00ec22c838b249a0e2c0058a5516462bbc041863112e2025c61f8b8c8077026c2ae855705721234312854f012a321c02f80090d7a007c5324039a54e076425591d680073e0c00140358aa6026a018c5ab1811008e21e809a804300140108022804f015404d4021804e4b0c2d0802100162fec30886370ede1e2c04d927109322bca010c00b17f6009c010809b0c2218dc2ae8315161e292c24f930c8043026c010800b17f6009c18a8a4b00620c6c18c88ed001a275a018c5a10aba18dc0038ae3042a1dbc21e80690ef24c4c2ee8279007e2c4a013c0270047008c5fc402780162fec01880e5062a00244b48b0f1496009c571403181ca002c5fd86110c6e002404d8031062a12345878a4b1626127c1e0403181c2007e295857127ce007a015c571003d009e0a7809b0c6e168c21d8d4f030a4932011c0a9004612bc0814023804600945fb40238046026c5f98059025a2a32011cbfb155a4c9a010c31512d100060738000803f14ac29f8219003b179c12092ba8037086c0b440178932054a007c00b0036005c016801d1796007400f801b0432003c023834a803f187400b801d0036002430085771aee018c2c7401d8c3a058400b801b23a60024016861d0c020074223857721c602648198591214e193c2e2873903d607c4394401d802e006c8e9801f0c9e170c2e28021003a1482010c01b003e1714327865123a6005c016860108a607ac010846d214e3cfc2a080bb006a21ca010c01b003e162c3108f250c022f9453b802b002e00b400d801f0b8a474c229825d0ca200840d08a4c804305d4137401f802e006c01686210c0216448a6801f1e7e150405d91310cba13c428c8385076d007e00b801b23a607cc03f80ac803b07ac355401b8016006c30e80170012304a00dc01b0c3a2a5a00dc017005a1874604862100362c1c58b85a70c3a3024294862112de0564564401b85ae005c016861d274230242fe8c0e802f002c30e801d003e006c00b8c0f1806187460485a70b3218e400cc09b0882154c89b401780321874300801700422fb200bc0270032187400b860118260b5c4cf802306d64b4a00fc01f004f18743108b0a803f1874601801d0032187400b8bd9176a070c30e8bb51812007c607859b004e304c2d38b49018a2a5a013c2d70c3a18044cf8023879a08549fe401f8c3a007c30e8bb50c06008c23c85f7013a0cc2011c61d176a180c399872f0e421d3c3b9886d246d008601d93fc803b007404d861d25ea4e8400c8c09002e188430786010042304c9fe92d300760dac23c872d1616186c607402198064bd49d08b0b181e0b5c06b401d8c3a007400fc08b1825007630e8bd90c3a4e8400b8bf90c76267c203928e803718043018c6b0c9e)))) (q (q (ReplayFast.packedGroup 5 0x1e00d8001001618f43cc86ed000e007c04680b709b6030c179834b078a01bc194801c803f002c31e87a10d4a1e64376873b0076052c0078bd1010601c42328fa70b2e063c44c842f098e06e41599143082e0212003c00f000e01e200dc03b001e07cc03c400f8076002c31e800905b2174c007801b00c60154030808f00d1006e007863d00161dbc3d5801f000a006a00fc0050012007c00580bd0081007e005863d00121e7c3b48005003e00f42d48619018a017200fc2d90c7a002c08c8060803316ac019400f801618f43cc86ed001e013400c800105b2358400e80b3007900661948503003218f400584db0696077c3cd91d8801f006426d800f0c7a002c3cc86ed0e76023426184c105e60f14037801d06520c7c32c85a50426022c01e401d85b242d46b08279214e00f200cc00f0c7a002c00486570b4a0064027401b8012018c018806c801301fc00e941d0b4a006c2b88009042a0044005802b007a013c2bd80c70a52036402b801f05ce028c02a805b013e02aa00fc0990db9007603f801b042a004400580990dba007200dc02900fe02b4024400b803600a400280c9013a007c2d1800b00a1007e01480050016011a00dc01b007a1674026401b803601fc00f8052803b001401480730089006e2d0804c800301ec000863d0022020403b807f009a46fc391802700850006000807b0c7a0324008807700fe46fc3918043010e01348a083c5237e1d4c391802100be0072000c01100fe000400d8135014a001401c800700220794026807b007a01dc01180cb0eda1dac3538723035e02e40e1803e803701ec0028001007a032403a806b15820a04066809100e2025c06782a30d921b1c7c986ed0ec6095c89385850006062400d40cf812e00f4172834b03be013c0d892b703790336000803d00f60ca49e686f30ed20312065c03d00f603160de804e800301e40028135014a031401c80870001031600881e48067028401a91368003003c29586310001008602f80c511250076019802100390326008809c80c31e147c982e7042a018202ac05500c5031e0088858808b0b9c01482d7008901a602780c7007900c601880ea80bf1e7c0ad8721042a224c4f3806880b7016c08c805e818f024c06840c5878e00f205fc07b017a01fa053c0bf007500e601c80a7018300bc05fc573031900e601c81190085015608c8054807300e404040bd8062186205bc00f24aa392c32d844b0d9d029e01c8037005e00a4039c0a700e500e60a280b70222051405e803b0ebe4fec01c8116817b13c40888005017a12ac18691d6817b051401d40bb800a002a025c0350096287a05bd2a70075) (ReplayFast.packedGroup 4 0x2c0088029088a287a005c001155a002c01489e28017000400780951012153c31e800b0b4200a44e0400b8002187405484930015003e01480010c3a11140008015143100360608000801744dc5d49092801300040548009095a0514005906d000a00dc00689d88017000405484ad006e002c00080a9095a005a005c13500160de4004400d800215d435e400b800202a4256800906d60514006800b0aea17b2006caad0001002e45789370c6e24cc496870b1229002600080a9095a00dc003c0010ae6000e8798001800e000c029800100220024a0e85712795000e0018001015e014a000c03b00a6001c01e804f0006002c0008679016a0de44948111023e05e410a801306960f1419e805705ce1b7c3b4888b00fd002e029800b00060de442e89292612086c2c0838f000a00b4009400b8012001c049803d0c72013c044803300fd002600380530006029c0058009001d002e05392a7095600443d981db0275001e01d8053000602c4003400980a6000c00680a6800f000c00380090016003e00281e48017001c027800b006a01fa005c001000e0284027809d00ca20cc03f40098002014c02780a7096e12f422c80a1189a019403b807f0b3e0062003c053000202ea001c07b0016003c0018005000e00242e98065017e01f2001c0390005)) (q (ReplayFast.packedGroup 3 0x400a800d00122f4400780a9092611fc1b58002803700040058015001a02a424987330e621c4c00d8035013600761b580068037309c54f863705e1004600080a9000a002400a800d0926004400b862f0c02000c1b5801b012a2f4423f87370dc214fc10a8ac105cd006e00b84370bda0004001836b0c5e180400280a909260024584899d17ae0b5c95c83cc803300540068c00802f00042b980148023000400a800f012a005c2ba8010802f003c04a84370bda004200ac0370002002c0178029143201645118013143e012c04a86431065004e0128000802300244ce811917ad003e01c80090cfa2f42005c0010c3a) (q (ReplayFast.packedGroup 2 0x4c000899d0016025402c89a112b2001601a85a110650006000800d00260014054849328320f3439885f905ae2c241788a48801b000410a80170c5e180429f40038022000400a8573000609dc10a801d00020054006899700122f4400280a909262b041e640038026000400a857300ce000c00d80188007) (ReplayFast.packedGroup 1 0x106d6001c00a400180060024000801317ad000e00480010006002c04a8059150200145ed40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33251 : (runProg 6 (evenMask 217) (s33251,get4 s33251 0) p33251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h88 h94 h96 h100 h107 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4152,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5137 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5799 u43 43) u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7198,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4614 u43 43) u107 107),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1032,(R (R (R Z5268 u43 43) u86 86) u107 107),Z1032,Z1032⟩,⟨Z2164,(R Z6753 u88 88),Z2164,Z2164⟩,⟨Z3384,Z7562,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R (R Z5473 u43 43) u107 107),Z1386,Z1386⟩,⟨(R Z2453 u107 107),Z6869,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3620,Z7825,Z3620,Z3620⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4995 u78 78) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1760 u100 100),(R (R (R Z5673 u43 43) u100 100) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2740,Z6981,Z2740,Z2740⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4240 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5163 u43 43) u107 107),Z926,Z926⟩,⟨(R u71 Z2007 71),Z5834,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),Z7271,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4724,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1089,(R Z5294 u86 86),Z1089,Z1089⟩,⟨Z2260,Z6791,Z2260,Z2260⟩,⟨Z3452,Z7625,Z3452,Z3452⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4863 u115 115),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5492,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6889,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3675⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5028 u43 43) u78 78) u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1822,(R Z5703 u100 100),Z1822,Z1822⟩,⟨(R u62 Z2787 62),(R Z7057 u88 88),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4420 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),(R (R Z5208 u86 86) u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2047,Z6095,Z2047,Z2047⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7303,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4756 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5424 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2316 u46 46),Z6816,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3519,Z7685,Z3519,Z3519⟩⟩,⟨⟨Z540,(R Z4896 u115 115),Z540,Z540⟩,⟨(R u96 Z1589 96),(R Z5549 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6911,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3738⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5064 u43 43) u86 86) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1838,Z5736,Z1838,Z1838⟩,⟨Z2860,Z7078,Z2860,Z2860⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z988 28),(R (R (R (R Z5249 u43 43) u86 86) u100 100) u107 107),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2082 u100 100),Z6723,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3318,Z7479,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R Z4782 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5455 u43 43) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2423 u43 43),Z6848,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,Z7780,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4954 u78 78) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1700 65),(R Z5583 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2685,Z6937,Z2685,Z2685⟩,Z3800⟩,⟨⟨Z762,(R Z5104 u93 93),Z762,Z762⟩,⟨Z1921,(R Z5779 u115 115),Z1921,Z1921⟩,⟨(R Z2904 u64 64),(R Z7127 u88 88),(R Z2904 u64 64),(R Z2904 u64 64)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5144,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5809 u43 43) u107 107) u115 115),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7222,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4619 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R Z5275 u86 86),Z1049,Z1049⟩,⟨(R (R Z2183 u110 110) u122 122),Z6760,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3390,(R Z7582 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4840 u43 43) u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u92 92),(R (R Z5478 u43 43) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2463,Z6877,Z2463,Z2463⟩,⟨Z3644,Z7829,Z3644,Z3644⟩⟩,⟨⟨Z599,(R (R (R Z5012 u43 43) u78 78) u107 107),Z599,Z599⟩,⟨Z1788,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1788,Z1788⟩,⟨Z2758,Z7011,Z2758,Z2758⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4334 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,Z5170,Z942,Z942⟩,⟨(R u71 Z2016 71),Z5850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7278,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4736 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z5304 u86 86) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2280,(R Z6795 u88 88),Z2280,Z2280⟩,⟨Z3469,Z7630,Z3469,Z3469⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4867,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,(R Z5502 u115 115),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨Z657,(R Z5040 u78 78),Z657,Z657⟩,⟨Z1826,Z5713,Z1826,Z1826⟩,⟨Z2827,Z7062,Z2827,Z2827⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4480 u43 43) u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R (R Z5213 u43 43) u86 86) u107 107),Z976,Z976⟩,⟨Z2055,Z6635,Z2055,Z2055⟩,⟨(R Z3233 u64 64),Z7329,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4763 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1194,(R Z5429 u93 93),Z1194,Z1194⟩,⟨Z2332,Z6822,Z2332,Z2332⟩,⟨Z3530,(R Z7717 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4907 u78 78) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R Z5557 u43 43) u93 93) u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2623,Z6919,Z2623,Z2623⟩,Z3756⟩,⟨⟨(R u71 Z733 71),(R Z5070 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨(R Z2873 u115 115),Z7088,(R Z2873 u115 115),(R Z2873 u115 115)⟩,Z4010⟩⟩,⟨⟨⟨Z156,Z4584,Z156,Z156⟩,⟨Z1000,(R (R Z5255 u86 86) u100 100),Z1000,Z1000⟩,⟨(R u57 Z2102 57),Z6731,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,Z7497,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),Z4803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5460,Z1341,Z1341⟩,⟨Z2429,Z6854,Z2429,Z2429⟩,⟨Z3586,Z7798,Z3586,Z3586⟩⟩,⟨⟨(R u28 Z566 28),(R Z4958 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1706,(R (R (R Z5654 u43 43) u100 100) u107 107),Z1706,Z1706⟩,⟨(R Z2689 u50 50),Z6942,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3806⟩,⟨⟨(R u96 Z790 96),(R Z5111 u93 93),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1925,Z5784,Z1925,Z1925⟩,⟨(R (R Z2927 u88 88) u118 118),Z7154,(R (R Z2927 u88 88) u118 118),(R (R Z2927 u88 88) u118 118)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4179,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5148 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R (R Z5813 u43 43) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7233,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4645,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R (R Z5280 u43 43) u86 86) u107 107) u115 115),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6767,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3427,(R Z7587 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z440,(R Z4845 u100 100),Z440,Z440⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5483 u115 115),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6881,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,Z7833,Z3651,Z3651⟩⟩,⟨⟨Z615,(R Z5019 u78 78),Z615,Z615⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5690 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7036,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4356,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z948,(R Z5183 u115 115),Z948,Z948⟩,⟨(R u71 Z2022 71),(R Z5868 u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7293,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4746 u78 78) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5309 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6806,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3475,(R Z7641 u88 88),Z3475,Z3475⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4872 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1576 u32 32),Z5506,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u121 Z2550 121),Z6898,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5054 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1830,(R (R (R Z5720 u43 43) u107 107) u115 115),Z1830,Z1830⟩,⟨Z2839,Z7069,Z2839,Z2839⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4488 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5219 u86 86),Z980,Z980⟩,⟨Z2070,Z6687,Z2070,Z2070⟩,⟨Z3255,Z7393,Z3255,Z3255⟩⟩,⟨⟨Z334,Z4767,Z334,Z334⟩,⟨Z1205,(R Z5446 u100 100),Z1205,Z1205⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6831 u88 88),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3546,(R Z7730 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z551,(R Z4919 u78 78),Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z5564 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,Z6924,Z2671,Z2671⟩,Z3760⟩,⟨⟨(R u71 Z742 71),(R Z5090 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,(R (R Z5754 u43 43) u107 107),Z1900,Z1900⟩,⟨(R Z2877 u115 115),Z7106,(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨Z165,(R (R Z4596 u43 43) u107 107),Z165,Z165⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5259 u43 43) u86 86) u107 107),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u121 Z2126 121),Z6736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z369 71),(R Z4808 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1352,(R (R Z5464 u43 43) u107 107),Z1352,Z1352⟩,⟨Z2437,Z6859,Z2437,Z2437⟩,⟨Z3593,Z7808,Z3593,Z3593⟩⟩,⟨⟨Z577,(R Z4965 u78 78),Z577,Z577⟩,⟨(R Z1735 u50 50),(R Z5659 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2705 114),Z6955,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3823⟩,⟨⟨Z802,(R Z5127 u100 100),Z802,Z802⟩,⟨(R Z1945 u46 46),Z5788,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2939 57),Z7167,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4188,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z894 114),(R (R Z5158 u43 43) u107 107),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u7 Z1993 7),Z5822,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z7261,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z268,Z4668,Z268,Z268⟩,⟨Z1080,(R (R (R Z5284 u43 43) u86 86) u107 107),Z1080,Z1080⟩,⟨Z2256,(R Z6782 u88 88),Z2256,Z2256⟩,⟨Z3445,Z7607,Z3445,Z3445⟩⟩,⟨⟨(R u26 Z459 26),Z4856,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5487,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2489,Z6885,Z2489,Z2489⟩,⟨Z3663,Z7848,Z3663,Z3663⟩⟩,⟨⟨Z638,(R (R (R (R Z5024 u43 43) u78 78) u107 107) u115 115),Z638,Z638⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5699 u100 100) u115 115),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u62 Z2774 62),Z7049,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4386 u43 43) u93 93) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u115 115),Z5187,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z2038,Z5872,Z2038,Z2038⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7298,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4750 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2294 u100 100),Z6812,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3503,Z7672,Z3503,Z3503⟩⟩,⟨⟨Z520,Z4880,Z520,Z520⟩,⟨(R u96 Z1584 96),(R Z5534 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u114 Z2596 114),Z6903,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3729⟩,⟨⟨(R u7 Z713 7),(R (R Z5059 u86 86) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1834,Z5729,Z1834,Z1834⟩,⟨Z2853,Z7074,Z2853,Z2853⟩,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5231 u86 86) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2077 u100 100),Z6716,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7466,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4775 u43 43) u86 86) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5451 u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2347 u125 125),(R Z6835 u88 88),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3551,Z7771,Z3551,Z3551⟩⟩,⟨⟨Z555,(R (R (R (R Z4928 u43 43) u78 78) u86 86) u107 107),Z555,Z555⟩,⟨(R u65 Z1692 65),(R (R Z5578 u93 93) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,Z6932,Z2675,Z2675⟩,Z3789⟩,⟨⟨(R u71 Z749 71),(R Z5097 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1911,(R (R Z5759 u43 43) u107 107),Z1911,Z1911⟩,⟨Z2888,Z7117,Z2888,Z2888⟩,Z4040⟩⟩,⟨⟨⟨Z188,(R (R Z4608 u43 43) u107 107),Z188,Z188⟩,⟨Z1023,(R Z5264 u86 86),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z6749,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,(R Z7518 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),Z4812,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z5469,Z1379,Z1379⟩,⟨(R Z2449 u107 107),Z6865,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3609,Z7814,Z3609,Z3609⟩⟩,⟨⟨Z585,(R (R Z4975 u78 78) u93 93),Z585,Z585⟩,⟨(R u114 Z1755 114),(R Z5665 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2719,Z6973,Z2719,Z2719⟩,Z3827⟩,⟨⟨Z811,(R (R Z5133 u100 100) u115 115),Z811,Z811⟩,⟨Z1951,(R (R Z5794 u43 43) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z7173,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4154 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5139 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),(R (R Z5800 u43 43) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2956 121),Z7203,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z194,(R (R Z4615 u43 43) u107 107),Z194,Z194⟩,⟨Z1038,(R Z5270 u86 86),Z1038,Z1038⟩,⟨Z2166,Z6756,Z2166,Z2166⟩,⟨Z3385,(R Z7567 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4822 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R (R Z5474 u43 43) u107 107),Z1387,Z1387⟩,⟨Z2454,Z6874,Z2454,Z2454⟩,⟨Z3633,Z7826,Z3633,Z3633⟩⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4997 u78 78) u100 100) u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1765,(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115),Z1765,Z1765⟩,⟨Z2741,(R Z6987 u88 88),Z2741,Z2741⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4244 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R (R Z5164 u43 43) u107 107),Z938,Z938⟩,⟨(R u71 Z2010 71),Z5835,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u107 107) u115 115),Z7273,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4732,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1101 u30 30),(R Z5295 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2261,Z6792,Z2261,Z2261⟩,⟨Z3454,Z7626,Z3454,Z3454⟩⟩,⟨⟨(R Z488 u78 78),Z4864,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),Z5493,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2505 u128 128),(R Z6890 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3677⟩,⟨⟨(R Z651 u93 93),(R Z5034 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1823,(R Z5704 u100 100),Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z7059,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4472 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5210 u86 86) u100 100),Z973,Z973⟩,⟨Z2052,Z6147,Z2052,Z2052⟩,⟨Z3211,Z7308,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z327 71),Z4757,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5426 u93 93) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2318 u46 46),Z6817,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3521,(R Z7705 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R Z541 u107 107),(R Z4897 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1597,(R Z5550 u93 93),Z1597,Z1597⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6912,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3739⟩,⟨⟨(R u7 Z722 7),(R Z5066 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1844,Z5737,Z1844,Z1844⟩,⟨Z2865,Z7081,Z2865,Z2865⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4552,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R (R Z5251 u86 86) u100 100),Z989,Z989⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨Z3319,Z7481,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R Z4799 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5456,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2425,Z6849,Z2425,Z2425⟩,⟨Z3581,Z7789,Z3581,Z3581⟩⟩,⟨⟨(R u28 Z563 28),(R Z4955 u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1701 65),(R Z5584 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2686,Z6938,Z2686,Z2686⟩,Z3801⟩,⟨⟨Z771,(R (R (R Z5106 u43 43) u93 93) u107 107),Z771,Z771⟩,⟨Z1922,(R Z5780 u115 115),Z1922,Z1922⟩,⟨Z2910,Z7146,Z2910,Z2910⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4172 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5145,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,(R (R (R Z5810 u43 43) u107 107) u115 115),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4620 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R Z5276 u86 86),Z1062,Z1062⟩,⟨(R (R Z2185 u110 110) u122 122),Z6761,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3415,(R Z7584 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R Z4841 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),(R (R Z5479 u43 43) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2472,Z6878,Z2472,Z2472⟩,⟨Z3645,Z7830,Z3645,Z3645⟩⟩,⟨⟨Z602,(R (R Z5016 u78 78) u115 115),Z602,Z602⟩,⟨(R Z1789 u43 43),(R (R (R Z5679 u43 43) u100 100) u107 107),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2761,Z7012,Z2761,Z2761⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4336 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5173 u115 115),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z5863 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3105,Z7283,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4737 u78 78) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5305 u86 86) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2281,Z6802,Z2281,Z2281⟩,⟨Z3471,Z7631,Z3471,Z3471⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4868 u43 43) u107 107),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1565,Z5503,Z1565,Z1565⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6895,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3696⟩,⟨⟨Z663,(R Z5041 u78 78),Z663,Z663⟩,⟨Z1827,Z5714,Z1827,Z1827⟩,⟨Z2830,Z7064,Z2830,Z2830⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4484 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R Z5214 u86 86),Z977,Z977⟩,⟨Z2058,Z6639,Z2058,Z2058⟩,⟨(R Z3234 u64 64),Z7334,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4764,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R Z5443 u100 100),Z1195,Z1195⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3531,(R Z7726 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z546,(R (R Z4909 u78 78) u100 100),Z546,Z546⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R (R Z5558 u43 43) u93 93) u107 107),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,Z3757⟩,⟨⟨(R u71 Z736 71),(R Z5071 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,Z5750,Z1894,Z1894⟩,⟨(R Z2874 u115 115),Z7090,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R (R Z4014 u43 43) u107 107)⟩⟩,⟨⟨⟨Z162,(R (R Z4590 u43 43) u107 107),Z162,Z162⟩,⟨Z1006,(R (R Z5256 u86 86) u100 100),Z1006,Z1006⟩,⟨(R u121 Z2115 121),Z6732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z7498,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4804 u43 43) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1346 28),Z5461,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2430,Z6856,Z2430,Z2430⟩,⟨Z3587,Z7799,Z3587,Z3587⟩⟩,⟨⟨Z573,(R (R Z4961 u78 78) u115 115),Z573,Z573⟩,⟨Z1712,(R Z5655 u100 100),Z1712,Z1712⟩,⟨Z2691,Z6944,Z2691,Z2691⟩,Z3808⟩,⟨⟨Z791,(R Z5112 u93 93),Z791,Z791⟩,⟨Z1928,Z5785,Z1928,Z1928⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z7158,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩,(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4180,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5155,Z859,Z859⟩,⟨(R u7 Z1987 7),(R (R Z5814 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7244 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4648,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5281 u43 43) u86 86) u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2242,Z6778,Z2242,Z2242⟩,⟨Z3428,Z7600,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z452 26),(R Z4846 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5484,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6882,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3656,Z7844,Z3656,Z3656⟩⟩,⟨⟨Z620,(R Z5020 u78 78),Z620,Z620⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5691 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7037,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨Z964,(R Z5184 u115 115),Z964,Z964⟩,⟨(R u71 Z2023 71),Z5869,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7294,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4747 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5310 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6807 u88 88),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3498,(R Z7642 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4873 u43 43) u107 107),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1577 u32 32),Z5507,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2551 121),Z6899,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩,⟨⟨Z705,(R Z5055 u78 78),Z705,Z705⟩,⟨Z1831,(R (R Z5722 u43 43) u107 107),Z1831,Z1831⟩,⟨Z2848,Z7070,Z2848,Z2848⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4494 u100 100) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z981 28),(R Z5220 u86 86),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2071,Z6695,Z2071,Z2071⟩,⟨Z3256,Z7398,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z335 7),(R Z4769 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u32 32),(R Z5447 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6832 u88 88),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3547,(R Z7731 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4922 u78 78) u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1672 1),(R Z5565 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2672,Z6925,Z2672,Z2672⟩,Z3762⟩,⟨⟨(R u71 Z745 71),Z5091,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R (R (R Z5756 u43 43) u107 107) u115 115),Z1902,Z1902⟩,⟨Z2878,(R Z7107 u88 88),Z2878,Z2878⟩,(R Z4032 u115 115)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4602 u43 43) u107 107) u115 115),Z166,Z166⟩,⟨(R Z1019 u88 88),(R Z5260 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u121 Z2128 121),(R Z6737 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩,⟨⟨(R Z386 u88 88),Z4809,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1358,Z5465,Z1358,Z1358⟩,⟨Z2441,Z6860,Z2441,Z2441⟩,⟨Z3594,Z7810,Z3594,Z3594⟩⟩,⟨⟨Z579,(R (R (R Z4967 u78 78) u93 93) u100 100),Z579,Z579⟩,⟨Z1743,(R Z5660 u100 100),Z1743,Z1743⟩,⟨(R u114 Z2707 114),Z6957,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3824⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5129 u43 43) u100 100) u107 107),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1948 u46 46),(R (R Z5789 u43 43) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2940 57),Z7168,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4208 u86 86) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z906 114),(R (R (R Z5160 u43 43) u107 107) u115 115),(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R u7 Z1995 7),(R Z5831 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z7265,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z286,(R Z4704 u115 115),Z286,Z286⟩,⟨Z1082,(R Z5288 u86 86),Z1082,Z1082⟩,⟨Z2257,Z6786,Z2257,Z2257⟩,⟨Z3446,Z7613,Z3446,Z3446⟩⟩,⟨⟨Z462,Z4857,Z462,Z462⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5489 u115 115),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2498,Z6886,Z2498,Z2498⟩,⟨Z3665,Z7849,Z3665,Z3665⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5025 u43 43) u78 78) u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1819,(R (R Z5700 u100 100) u115 115),Z1819,Z1819⟩,⟨(R u62 Z2780 62),Z7054,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4388 u43 43) u93 93) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u115 115),Z5188,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2041,Z6015,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7299,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4751 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5421 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨Z3505,Z7681,Z3505,Z3505⟩⟩,⟨⟨Z522,Z4881,Z522,Z522⟩,⟨(R u96 Z1585 96),(R Z5538 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u114 Z2602 114),Z6905,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3733⟩,⟨⟨(R u7 Z714 7),(R (R Z5061 u86 86) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1835,Z5730,Z1835,Z1835⟩,⟨Z2854,Z7075,Z2854,Z2854⟩,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4520 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5233 u86 86) u93 93),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2078 u100 100),Z6717,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7469,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4776 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5452 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z6836 u88 88),Z2401,Z2401⟩,⟨Z3564,Z7772,Z3564,Z3564⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4935 u78 78) u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1694 65),(R (R Z5579 u93 93) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2676,Z6933,Z2676,Z2676⟩,Z3793⟩,⟨⟨(R u71 Z751 71),Z5098,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,(R (R Z5760 u43 43) u107 107),Z1914,Z1914⟩,⟨Z2897,(R Z7121 u88 88),Z2897,Z2897⟩,Z4042⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4610 u43 43) u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1025,(R Z5265 u86 86),Z1025,Z1025⟩,⟨(R (R Z2159 u46 46) u58 58),Z6750,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,(R Z7519 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4814 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5470,Z1381,Z1381⟩,⟨(R Z2450 u107 107),Z6866,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3610,Z7815,Z3610,Z3610⟩⟩,⟨⟨Z587,(R (R Z4977 u78 78) u93 93),Z587,Z587⟩,⟨Z1756,(R Z5668 u100 100),Z1756,Z1756⟩,⟨Z2729,Z6976,Z2729,Z2729⟩,Z3829⟩,⟨⟨(R u1 Z814 1),(R Z5134 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R (R Z5795 u43 43) u107 107),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7176,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4136 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4160,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5141,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5801 u43 43) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7204 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4616 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5273 u86 86),Z1044,Z1044⟩,⟨Z2171,Z6757,Z2171,Z2171⟩,⟨Z3386,Z7569,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z4824 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u92 92),(R (R (R Z5476 u43 43) u107 107) u115 115),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2459,Z6875,Z2459,Z2459⟩,⟨Z3635,Z7827,Z3635,Z3635⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z5001 u78 78) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1771,(R (R (R Z5676 u43 43) u100 100) u107 107),Z1771,Z1771⟩,⟨Z2743,(R Z6988 u88 88),Z2743,Z2743⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4248 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5167 u115 115),Z940,Z940⟩,⟨(R u71 Z2012 71),Z5837,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7275,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),(R Z4733 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),(R Z5296 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2262,Z6793,Z2262,Z2262⟩,⟨Z3456,Z7627,Z3456,Z3456⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4865,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),(R Z5499 u115 115),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6892,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3689⟩,⟨⟨Z653,(R (R Z5037 u78 78) u115 115),Z653,Z653⟩,⟨Z1824,(R Z5705 u100 100),Z1824,Z1824⟩,⟨Z2825,Z7060,Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4476 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R Z5211 u86 86),Z974,Z974⟩,⟨Z2053,Z6155,Z2053,Z2053⟩,⟨Z3231,(R Z7309 u88 88),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z328 71),Z4758,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5427 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2319 u46 46),(R Z6818 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3524,(R Z7707 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z543 u107 107),Z4901,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1598,(R (R (R Z5552 u43 43) u93 93) u107 107),Z1598,Z1598⟩,⟨Z2619,Z6915,Z2619,Z2619⟩,Z3750⟩,⟨⟨(R u7 Z723 7),(R (R Z5068 u86 86) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z5745 u115 115),Z1871,Z1871⟩,⟨Z2866,Z7083,Z2866,Z2866⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4556 u43 43) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z990 28),(R (R (R Z5253 u86 86) u100 100) u115 115),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u57 Z2089 57),Z6726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R Z7490 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),(R Z4801 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5457,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2426 u43 43),Z6851,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3583,Z7791,Z3583,Z3583⟩⟩,⟨⟨Z564,(R Z4956 u78 78),Z564,Z564⟩,⟨(R u65 Z1703 65),(R Z5585 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2687 u50 50),Z6939,(R Z2687 u50 50),(R Z2687 u50 50)⟩,Z3803⟩,⟨⟨(R Z779 u32 32),(R Z5108 u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1923,(R Z5782 u115 115),Z1923,Z1923⟩,⟨(R (R Z2925 u118 118) u128 128),Z7147,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R (R Z4056 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4176,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5146,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R (R Z5811 u43 43) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7227 u88 88),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4632 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5277 u43 43) u86 86) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2186 u122 122),Z6763,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3422,(R Z7585 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R Z4842 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),(R (R Z5480 u43 43) u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6879,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3647,Z7831,Z3647,Z3647⟩⟩,⟨⟨Z605,(R Z5017 u78 78),Z605,Z605⟩,⟨(R Z1790 u43 43),(R Z5684 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2764,Z7027,Z2764,Z2764⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4340,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z944,Z5174,Z944,Z944⟩,⟨(R u71 Z2019 71),(R Z5864 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7284,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4739 u78 78) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5307 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2284,Z6803,Z2284,Z2284⟩,⟨Z3472,Z7632,Z3472,Z3472⟩⟩,⟨⟨Z499,(R (R Z4869 u43 43) u107 107),Z499,Z499⟩,⟨Z1566,Z5504,Z1566,Z1566⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6896,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3707⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5049 u78 78) u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1828,Z5716,Z1828,Z1828⟩,⟨Z2833,Z7067,Z2833,Z2833⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4485 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),(R (R Z5217 u86 86) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2059,Z6675,Z2059,Z2059⟩,⟨(R Z3235 u64 64),(R Z7352 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4765,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u32 32),(R Z5444 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2336,Z6826,Z2336,Z2336⟩,⟨Z3534,(R Z7727 u88 88),Z3534,Z3534⟩⟩,⟨⟨Z548,(R (R Z4916 u78 78) u115 115),Z548,Z548⟩,⟨Z1659,(R Z5562 u93 93),Z1659,Z1659⟩,⟨Z2635,(R Z6921 u88 88),Z2635,Z2635⟩,Z3758⟩,⟨⟨(R u71 Z739 71),(R Z5072 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,Z5752,Z1897,Z1897⟩,⟨Z2875,Z7091,Z2875,Z2875⟩,(R (R Z4016 u43 43) u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z4592 u43 43) u107 107),Z163,Z163⟩,⟨Z1012,(R (R Z5257 u86 86) u100 100),Z1012,Z1012⟩,⟨(R u121 Z2117 121),Z6733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7499,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z365 71),Z4805,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1347 28),Z5462,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2431,Z6857,Z2431,Z2431⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩,⟨⟨Z574,(R Z4963 u78 78),Z574,Z574⟩,⟨Z1723,(R Z5656 u100 100),Z1723,Z1723⟩,⟨(R Z2692 u50 50),Z6947,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3809⟩,⟨⟨(R u96 Z794 96),(R Z5113 u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z7159,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩,(R (R (R Z4086 u43 43) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5156,Z864,Z864⟩,⟨(R u7 Z1990 7),(R (R Z5815 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7247 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,(R Z4656 u115 115),Z247,Z247⟩,⟨Z1077,(R (R (R Z5282 u43 43) u86 86) u107 107),Z1077,Z1077⟩,⟨Z2253,Z6779,Z2253,Z2253⟩,⟨Z3430,Z7601,Z3430,Z3430⟩⟩,⟨⟨Z453,(R (R Z4850 u43 43) u107 107),Z453,Z453⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5485,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2485,Z6883,Z2485,Z2485⟩,⟨Z3658,Z7846,Z3658,Z3658⟩⟩,⟨⟨Z621,(R (R (R Z5021 u43 43) u78 78) u107 107),Z621,Z621⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5692 u100 100),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7038,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4376 u93 93) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u115 115),(R Z5185 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2024,Z5870,Z2024,Z2024⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7295,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4748 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5311 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6810,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3500,Z7659,Z3500,Z3500⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4874 u43 43) u107 107),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1578 u32 32),(R (R (R (R Z5523 u43 43) u93 93) u100 100) u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u114 Z2589 114),Z6900,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z5056 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1832,(R (R Z5723 u43 43) u107 107),Z1832,Z1832⟩,⟨Z2850,(R Z7071 u88 88),Z2850,Z2850⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4496 u100 100) u115 115),Z87,Z87⟩,⟨Z982,(R Z5221 u86 86),Z982,Z982⟩,⟨Z2072,Z6713,Z2072,Z2072⟩,⟨Z3257,(R Z7400 u88 88),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z336 7),(R Z4773 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R (R Z5449 u100 100) u115 115),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6833 u88 88),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3548,(R Z7732 u88 88),Z3548,Z3548⟩⟩,⟨⟨Z553,(R (R Z4926 u78 78) u86 86),Z553,Z553⟩,⟨(R u1 Z1674 1),(R Z5569 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2673,Z6926,Z2673,Z2673⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R (R Z5093 u43 43) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,(R (R Z5757 u43 43) u107 107),Z1903,Z1903⟩,⟨Z2884,Z7113,Z2884,Z2884⟩,Z4036⟩⟩,⟨⟨⟨Z178,(R (R (R Z4603 u43 43) u107 107) u115 115),Z178,Z178⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5261 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2131 u107 107),Z6743,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,Z7511,Z3357,Z3357⟩⟩,⟨⟨Z387,Z4810,Z387,Z387⟩,⟨Z1359,Z5466,Z1359,Z1359⟩,⟨Z2443,Z6861,Z2443,Z2443⟩,⟨Z3595,Z7812,Z3595,Z3595⟩⟩,⟨⟨Z581,(R (R Z4969 u78 78) u93 93),Z581,Z581⟩,⟨(R u114 Z1744 114),(R Z5661 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2710,Z6958,Z2710,Z2710⟩,Z3825⟩,⟨⟨(R u96 Z804 96),(R Z5130 u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1949 u46 46),(R (R (R Z5791 u43 43) u107 107) u115 115),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2941 57),Z7169,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4120 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4216 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z5161 u43 43) u107 107),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1996 7),Z5832,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z7266,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4712,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1083,(R Z5290 u86 86),Z1083,Z1083⟩,⟨Z2258,Z6788,Z2258,Z2258⟩,⟨Z3447,Z7615,Z3447,Z3447⟩⟩,⟨⟨Z470,Z4858,Z470,Z470⟩,⟨(R (R u28 Z1419 28) u32 32),Z5490,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6887,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3670,Z7852,Z3670,Z3670⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5026 u43 43) u78 78) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1820,(R (R Z5701 u100 100) u115 115),Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z7055,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z5189,Z970,Z970⟩,⟨Z2042,Z6031,Z2042,Z2042⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7300,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4753,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5422 u43 43) u93 93) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z6814,Z2310,Z2310⟩,⟨Z3506,Z7682,Z3506,Z3506⟩⟩,⟨⟨Z525,Z4886,Z525,Z525⟩,⟨(R u96 Z1586 96),(R (R (R Z5542 u43 43) u93 93) u107 107),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z6906 u88 88),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z5062 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z5734,Z1836,Z1836⟩,⟨Z2855,Z7076,Z2855,Z2855⟩,(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4540,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R Z5247 u86 86) u100 100),Z986,Z986⟩,⟨(R Z2079 u100 100),Z6719,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7472,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4780 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5453 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,(R Z6837 u88 88),Z2404,Z2404⟩,⟨Z3566,Z7777,Z3566,Z3566⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4936 u78 78) u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1695 65),(R Z5581 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2683,Z6934,Z2683,Z2683⟩,Z3795⟩,⟨⟨Z754,Z5100,Z754,Z754⟩,⟨Z1919,Z5772,Z1919,Z1919⟩,⟨(R Z2899 u64 64),(R Z7123 u88 88),(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4044⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4612 u43 43) u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1027,(R Z5266 u86 86),Z1027,Z1027⟩,⟨(R (R Z2161 u46 46) u58 58),Z6751,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,(R Z7520 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R Z4816 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5471,Z1384,Z1384⟩,⟨Z2451,Z6867,Z2451,Z2451⟩,⟨Z3611,Z7823,Z3611,Z3611⟩⟩,⟨⟨Z590,(R (R Z4978 u78 78) u93 93),Z590,Z590⟩,⟨(R u114 Z1757 114),(R Z5671 u100 100),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2732,Z6978,Z2732,Z2732⟩,Z3830⟩,⟨⟨(R u1 Z817 1),(R Z5135 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R (R (R Z5797 u43 43) u107 107) u115 115),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z7185,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4142 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4164,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5143 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5808 u43 43) u107 107) u115 115),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7211,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4618 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5274 u86 86),Z1046,Z1046⟩,⟨Z2177,Z6759,Z2177,Z2177⟩,⟨Z3388,Z7577,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R Z4838 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u92 92),(R (R Z5477 u43 43) u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2461,Z6876,Z2461,Z2461⟩,⟨Z3642,Z7828,Z3642,Z3642⟩⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5003 u43 43) u78 78) u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1787 u43 43),(R (R (R Z5677 u43 43) u100 100) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2757,(R Z6990 u88 88),Z2757,Z2757⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4252 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,Z5168,Z941,Z941⟩,⟨(R u71 Z2013 71),(R Z5846 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u28 Z3091 28),Z7277,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4734 u78 78) u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5303 u86 86) u115 115),Z1129,Z1129⟩,⟨(R Z2264 u43 43),Z6794,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3458,Z7628,Z3458,Z3458⟩⟩,⟨⟨(R Z490 u90 90),Z4866,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5500 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,Z3691⟩,⟨⟨Z654,(R Z5038 u78 78),Z654,Z654⟩,⟨Z1825,(R Z5706 u100 100),Z1825,Z1825⟩,⟨Z2826,Z7061,Z2826,Z2826⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4478 u43 43) u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z975 28),(R Z5212 u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2054,Z6431,Z2054,Z2054⟩,⟨(R Z3232 u64 64),Z7320,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4759 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1177 u88 88),(R Z5428 u93 93),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2320 u46 46),Z6820,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3527,(R Z7713 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R Z544 u107 107),Z4903,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1605 u93 93),(R (R (R (R Z5554 u43 43) u93 93) u107 107) u115 115),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2620,Z6918,Z2620,Z2620⟩,Z3754⟩,⟨⟨(R u7 Z725 7),(R Z5069 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z5747,Z1879,Z1879⟩,⟨(R Z2872 u115 115),(R Z7084 u88 88),(R Z2872 u115 115),(R Z2872 u115 115)⟩,Z4008⟩⟩,⟨⟨⟨Z141,(R Z4572 u115 115),Z141,Z141⟩,⟨Z999,(R (R Z5254 u86 86) u100 100),Z999,Z999⟩,⟨(R u57 Z2100 57),Z6730,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),Z4802,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5459 u115 115),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R Z2427 u43 43),Z6852,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3585,Z7792,Z3585,Z3585⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4957 u43 43) u78 78) u107 107),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1704 65),(R Z5586 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2688 u50 50),Z6940,(R Z2688 u50 50),(R Z2688 u50 50)⟩,Z3805⟩,⟨⟨(R Z783 u32 32),(R (R Z5110 u93 93) u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1924,Z5783,Z1924,Z1924⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z7148,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩,(R (R Z4068 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4177,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5147,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R (R Z5812 u43 43) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7229,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4644,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u86 86),(R (R (R Z5278 u43 43) u86 86) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6764,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3425,(R Z7586 u88 88),Z3425,Z3425⟩⟩,⟨⟨Z436,(R (R Z4844 u100 100) u115 115),Z436,Z436⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨(R (R Z2477 u46 46) u64 64),Z6880,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z7832,Z3649,Z3649⟩⟩,⟨⟨Z609,(R Z5018 u78 78),Z609,Z609⟩,⟨(R Z1791 u43 43),(R (R Z5688 u100 100) u115 115),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7032,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4350 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z5175,Z945,Z945⟩,⟨(R u71 Z2021 71),(R Z5866 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7286,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4742 u43 43) u78 78) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5308 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2287,Z6804,Z2287,Z2287⟩,⟨Z3473,(R Z7639 u88 88),Z3473,Z3473⟩⟩,⟨⟨Z514,(R (R (R Z4871 u43 43) u107 107) u115 115),Z514,Z514⟩,⟨(R Z1574 u32 32),Z5505,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6897,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5050 u78 78) u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1829,(R (R Z5718 u43 43) u107 107),Z1829,Z1829⟩,⟨Z2836,Z7068,Z2836,Z2836⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4487 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z979 28),(R Z5218 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2064,Z6683,Z2064,Z2064⟩,⟨Z3254,Z7392,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z333 71),Z4766,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1204 u32 32),(R (R (R Z5445 u43 43) u100 100) u107 107),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2339,Z6828,Z2339,Z2339⟩,⟨Z3545,(R Z7728 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u28 Z549 28),(R Z4917 u78 78),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1663 1),(R Z5563 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6923,Z2666,Z2666⟩,Z3759⟩,⟨⟨(R u71 Z740 71),(R Z5088 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,(R (R Z5753 u43 43) u107 107),Z1899,Z1899⟩,⟨(R Z2876 u115 115),Z7094,(R Z2876 u115 115),(R Z2876 u115 115)⟩,Z4020⟩⟩,⟨⟨⟨Z164,(R (R Z4594 u43 43) u107 107),Z164,Z164⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5258 u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u121 Z2119 121),Z6734,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z7507,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),Z4806,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1349 28),Z5463,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,⟨Z3591,Z7804,Z3591,Z3591⟩⟩,⟨⟨Z576,(R Z4964 u78 78),Z576,Z576⟩,⟨Z1725,(R (R Z5658 u100 100) u115 115),Z1725,Z1725⟩,⟨(R u114 Z2703 114),Z6954,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3818⟩,⟨⟨(R u96 Z801 96),(R Z5114 u93 93),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1937,Z5787,Z1937,Z1937⟩,⟨(R u57 Z2938 57),Z7163,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4088 u43 43) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z875 26),(R (R Z5157 u43 43) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1992 7),(R (R Z5816 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z7260,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z267,Z4665,Z267,Z267⟩,⟨Z1079,(R (R (R Z5283 u43 43) u86 86) u107 107),Z1079,Z1079⟩,⟨Z2254,Z6780,Z2254,Z2254⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z456 26),Z4852,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z5486,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2487,Z6884,Z2487,Z2487⟩,⟨Z3661,Z7847,Z3661,Z3661⟩⟩,⟨⟨Z625,(R (R (R Z5022 u43 43) u78 78) u107 107),Z625,Z625⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R Z5698 u100 100) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R Z2771 u125 125),Z7048,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4384 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u115 115),(R Z5186 u115 115),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7296 u88 88),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4749 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5312 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6811,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4875 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1579,(R (R Z5530 u93 93) u100 100),Z1579,Z1579⟩,⟨(R u114 Z2590 114),Z6901,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3715⟩,⟨⟨(R u7 Z710 7),(R Z5058 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,Z5728,Z1833,Z1833⟩,⟨Z2851,Z7073,Z2851,Z2851⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,(R (R Z5224 u86 86) u93 93),Z983,Z983⟩,⟨Z2076,Z6715,Z2076,Z2076⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7412 u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4774 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5450 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6834 u88 88),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3550,Z7769,Z3550,Z3550⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4927 u78 78) u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1689 65),(R Z5571 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z6928,Z2674,Z2674⟩,Z3786⟩,⟨⟨(R u71 Z748 71),Z5094,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,(R (R Z5758 u43 43) u107 107),Z1905,Z1905⟩,⟨Z2885,Z7114,Z2885,Z2885⟩,Z4038⟩⟩,⟨⟨⟨Z184,(R (R (R Z4604 u43 43) u107 107) u115 115),Z184,Z184⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5263 u86 86) u115 115),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2136,Z6744,Z2136,Z2136⟩,⟨Z3359,(R Z7517 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),Z4811,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5468 u115 115),Z1378,Z1378⟩,⟨(R Z2448 u107 107),Z6864,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3606,Z7813,Z3606,Z3606⟩⟩,⟨⟨Z583,(R (R Z4971 u78 78) u93 93),Z583,Z583⟩,⟨(R u114 Z1746 114),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6963,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3826⟩,⟨⟨(R Z806 u78 78),(R Z5131 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1950 u46 46),(R (R Z5793 u43 43) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2943 57),Z7172,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4220 u43 43) u86 86) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5162 u43 43) u107 107),Z917,Z917⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7267,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4716,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1088,(R (R Z5293 u86 86) u115 115),Z1088,Z1088⟩,⟨Z2259,Z6789,Z2259,Z2259⟩,⟨Z3451,Z7624,Z3451,Z3451⟩⟩,⟨⟨Z481,(R (R Z4859 u43 43) u107 107),Z481,Z481⟩,⟨Z1461,Z5491,Z1461,Z1461⟩,⟨(R (R Z2503 u110 110) u128 128),Z6888,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3672⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5027 u43 43) u78 78) u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1821,(R Z5702 u100 100),Z1821,Z1821⟩,⟨(R u62 Z2786 62),Z7056,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4416 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,Z5191,Z971,Z971⟩,⟨Z2044,Z6083,Z2044,Z2044⟩,⟨(R u62 Z3181 62),Z7301,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4754 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5423 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,Z6815,Z2313,Z2313⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩,⟨⟨Z531,Z4887,Z531,Z531⟩,⟨(R u96 Z1588 96),(R Z5547 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6909,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3737⟩,⟨⟨(R u7 Z719 7),(R Z5063 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,Z5735,Z1837,Z1837⟩,⟨Z2859,Z7077,Z2859,Z2859⟩,(R Z3984 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4541,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5248 u86 86) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2081 u100 100),(R Z6720 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3263 u125 125),Z7477,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4781 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5454,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2405,(R Z6838 u88 88),Z2405,Z2405⟩,⟨Z3568,Z7778,Z3568,Z3568⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4952 u78 78) u93 93),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1698 65),(R Z5582 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,(R Z6935 u88 88),Z2684,Z2684⟩,Z3799⟩,⟨⟨Z758,Z5101,Z758,Z758⟩,⟨Z1920,Z5773,Z1920,Z1920⟩,⟨(R Z2900 u64 64),(R Z7124 u88 88),(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4046⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4613 u43 43) u107 107),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1028,(R Z5267 u86 86),Z1028,Z1028⟩,⟨(R (R Z2162 u46 46) u58 58),Z6752,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3382,Z7561,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4817 u43 43) u93 93) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5472,Z1385,Z1385⟩,⟨(R Z2452 u107 107),Z6868,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,Z7824,Z3613,Z3613⟩⟩,⟨⟨(R Z593 u92 92),(R (R (R (R Z4993 u43 43) u78 78) u100 100) u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u114 Z1758 114),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2735,Z6980,Z2735,Z2735⟩,Z3831⟩,⟨⟨(R u1 Z823 1),(R Z5136 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R (R Z5798 u43 43) u107 107),Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u58 58),Z7197,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4144 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33251 ok33251)
