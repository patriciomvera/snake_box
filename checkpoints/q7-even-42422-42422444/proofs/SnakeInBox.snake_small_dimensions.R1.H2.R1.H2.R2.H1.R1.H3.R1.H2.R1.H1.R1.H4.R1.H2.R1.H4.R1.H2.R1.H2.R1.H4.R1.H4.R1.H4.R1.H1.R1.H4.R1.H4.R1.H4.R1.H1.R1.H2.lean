import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s22606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150395803058917769260) (lf 155653) (lf 155653)) (node (lf 20401496108) (lf 1130517867088445482) (lf 20401496108) (lf 20401496108)) (node (lf 1794139) (lf 101162049536048) (lf 1794139) (lf 1794139)) (lf 3539277)) (node (node (lf 7527046286980976582794) (lf 8412724202890844700724) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1531963) (lf 7453250292487068925960) (lf 1531963) (lf 1531963)) (lf 57731139018789) (lf 981868290979348504)) (node (node (lf 31338296188951) (lf 8265105227498765598796) (lf 31338296188951) (lf 31338296188951)) (node (lf 179226167271490) (lf 7010591487311040937996) (lf 179226167271490) (lf 179226167271490)) (lf 1933520) (lf 116557561708628)) (node (node (lf 11476967587) (lf 8634103170363527299168) (lf 11476967587) (lf 11476967587)) (node (lf 1712335) (lf 8191048005539336503318) (lf 1712335) (lf 1712335)) (lf 14093884494345342271550) (lf 8412724187497681911832))) (node (node (node (lf 1597587) (lf 9150503889449974857772) (lf 1597587) (lf 1597587)) (node (lf 1387139475112869908) (lf 1130511271360757822) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14832853197) (lf 3440987)) (node (node (lf 1812127763) (lf 7822338321638029361206) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 5903624713299868942348) (lf 12685107373) (lf 12685107373)) (lf 108203214782563297027211302) (lf 1053928084040663068)) (node (node (lf 10805780617) (lf 1035940072937799756) (lf 10805780617) (lf 10805780617)) (node (lf 1613961) (lf 6125012668180596998164) (lf 1613961) (lf 1613961)) (lf 2023603) (lf 1053968765970890854)) (node (node (lf 15369412773) (lf 1117021358905032810) (lf 15369412773) (lf 15369412773)) (node (lf 14698586323) (lf 720660605996105754) (lf 14698586323) (lf 14698586323)) (lf 3227927) (lf 7895981168451274506268))) (node (node (node (lf 11074183301) (lf 8634103141776224976940) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091751) (lf 630578717843881992) (lf 105015777091751) (lf 105015777091751)) (lf 122610245099727) (lf 3359083)) (node (node (lf 117108525670547) (lf 981884782781349942) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685090977) (lf 6789077436038792790028) (lf 12685090977) (lf 12685090977)) (lf 1630363545429098538) (lf 981883684142137396)) (node (node (lf 18143888236557) (lf 9150611997831264501844) (lf 18143888236557) (lf 18143888236557)) (node (lf 8634058124478159274122) (lf 738671709728833556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800679) (lf 8633850929201975492632)) (node (node (lf 101166211170440) (lf 134699302060040) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295802005) (lf 6789167521225479897124) (lf 14295802005) (lf 14295802005)) (lf 3457325) (lf 8264961085922410414108))) (node (node (node (lf 1155211) (lf 8265060178308352278580) (lf 1155211) (lf 1155211)) (node (lf 66524279119897) (lf 6125012661583527231496) (lf 66524279119897) (lf 66524279119897)) (lf 1013431976714698912) (lf 3449251)) (node (node (lf 1252030384833749010) (lf 8265105217603160948794) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 15235375299) (lf 7453205258689818394636) (lf 15235375299) (lf 15235375299)) (lf 1941709) (lf 963872584167505978)) (node (node (lf 8117414155484147122316) (lf 9150621006130030886998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8707854109071898083468) (lf 7674674278363839266836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056427) (lf 8265060162915189489688)) (node (node (lf 1351104630041640972) (lf 1130496975293464602) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16711950551) (lf 8781478932684030279718) (lf 16711950551) (lf 16711950551)) (lf 3506491) (lf 8412724189696705167388)))) (node (node (node (node (lf 1106053) (lf 8264961094718503436332) (lf 1106053) (lf 1106053)) (node (lf 3959873587) (lf 138001057775664) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 891813888269008952) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342673)) (node (node (lf 1695883) (lf 1008905281033994292) (lf 1695883) (lf 1695883)) (node (lf 1414162721943142426) (lf 7453340364479616499720) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1603338648727093284) (lf 1116976279800709144)) (node (node (lf 31337759285257) (lf 8265123241897275113548) (lf 31337759285257) (lf 31337759285257)) (node (lf 14430036163) (lf 7231979437793722482700) (lf 14430036163) (lf 14430036163)) (lf 811091) (lf 1008926172627337306)) (node (node (lf 12013887651) (lf 1035951068054077536) (lf 12013887651) (lf 12013887651)) (node (lf 15101206733) (lf 8191093041535610290198) (lf 15101206733) (lf 15101206733)) (lf 3195139) (lf 1008889887871205400))) (node (node (node (lf 872488965) (lf 954857687458938924) (lf 872488965) (lf 872488965)) (node (lf 99517816152213) (lf 1130525565012131902) (lf 99517816152213) (lf 99517816152213)) (lf 15101304989) (lf 3318163)) (node (node (lf 14161191059) (lf 8633995060882726027318) (lf 14161191059) (lf 14161191059)) (node (lf 1548445) (lf 666609713886167052) (lf 1548445) (lf 1548445)) (lf 1108016365720846534) (lf 819749699509993516)) (node (node (lf 1270064576834265106) (lf 8043744303011894837332) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 58829979623499) (lf 7453178241490100633620) (lf 58829979623499) (lf 58829979623499)) (lf 1859763) (lf 128652189614186)) (node (node (lf 1368103) (lf 1130493675550572552) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 6272640667264605274138) (lf 14430134467) (lf 14430134467)) (lf 3424537) (lf 774704906270769180))) (node (node (node (lf 1122439) (lf 1035922480751755308) (lf 1122439) (lf 1122439)) (node (lf 135802505322663) (lf 5534689829625983565832) (lf 135802505322663) (lf 135802505322663)) (lf 123160269340878) (lf 3539307)) (node (node (lf 99516339626117) (lf 1008906380545622070) (lf 99516339626117) (lf 99516339626117)) (node (lf 12752191648) (lf 5903651734897633214476) (lf 12752191648) (lf 12752191648)) (lf 131407411765419) (lf 98965375664180)) (node (node (lf 1279039888305635340) (lf 9150639019429028773972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 42336231399437) (lf 747678908983590932) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 8412526029114077249560)) (node (node (lf 58827831877675) (lf 1130504670935449612) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 8781415881189735350308) (lf 52232641372183) (lf 52232641372183)) (lf 3391797) (lf 8265060165114212745244))) (node (node (node (lf 1155085) (lf 8265096207105371308084) (lf 1155085) (lf 1155085)) (node (lf 101717107974297) (lf 6789122469836043321352) (lf 101717107974297) (lf 101717107974297)) (lf 7181492323) (lf 3219847)) (node (node (lf 118209782161559) (lf 9150593969139103825978) (lf 118209782161559) (lf 118209782161559)) (node (lf 11953940561512599404548) (lf 7453223273088327909388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15906480301) (lf 1053944576715079738)) (node (node (lf 158331889221656) (lf 1117010363788755030) (lf 158331889221656) (lf 158331889221656)) (node (lf 16040730831) (lf 8191210134026410508308) (lf 16040730831) (lf 16040730831)) (lf 2056413) (lf 8265096191712208519192)) (node (node (lf 1062944631225090188) (lf 1130507971080994852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711868569) (lf 855777391849898026) (lf 16711868569) (lf 16711868569)) (lf 3162439) (lf 9150611967044938924060)))) (node (node (node (node (lf 1597573) (lf 7527109346167288709164) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 138001997414448) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 999900279326097464) (lf 120410684874907) (lf 120410684874907)) (lf 3473749)) (node (node (lf 10805715085) (lf 1035926878798266420) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 7674728314962298044424) (lf 105015911211163) (lf 105015911211163)) (lf 9003074083391570215076) (lf 819740903416971292)) (node (node (lf 10330428900450345598996) (lf 8486511192379956658252) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023109831) (lf 6124994653782087483412) (lf 127008023109831) (lf 127008023109831)) (lf 2023669) (lf 1053965467436007520)) (node (node (lf 11611185315) (lf 9150621013826612281444) (lf 11611185315) (lf 11611185315)) (node (lf 15101206673) (lf 828744801788035094) (lf 15101206673) (lf 15101206673)) (lf 3514795) (lf 1035911485635477528))) (node (node (node (lf 4630683653) (lf 8265123224305089069100) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 1130517868967493702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8265136760400524181660) (lf 3391845)) (node (node (lf 14161240211) (lf 8265096208204882935862) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (lf 1108016365720617126) (lf 981879286095626284)) (node (node (lf 120409073868947) (lf 8265123246295321624660) (lf 120409073868947) (lf 120409073868947)) (node (lf 129206375243971) (lf 720657307461222420) (lf 129206375243971) (lf 129206375243971)) (lf 2007269) (lf 6715317487938654404632)) (node (node (lf 127005875298467) (lf 1130504670667014152) (lf 127005875298467) (lf 127005875298467)) (node (lf 186922681647172) (lf 8191120065332397817882) (lf 186922681647172) (lf 186922681647172)) (lf 3375389) (lf 8264952078723155656732))) (node (node (node (lf 1122313) (lf 7896026217641687826484) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 5682272789415183171592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510223393) (lf 3391859)) (node (node (lf 7822122132367603810436) (lf 1035927978309894198) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5033746499) (lf 693631311650439180) (lf 5033746499) (lf 5033746499)) (lf 9224444023324234301610) (lf 1008906381418037302)) (node (node (lf 88521223397517) (lf 9150566962934502342742) (lf 88521223397517) (lf 88521223397517)) (node (lf 1495237412451287052) (lf 7231889370199221420052) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130743) (lf 7527091320773662916632)) (node (node (lf 1053944578930204810) (lf 1103475377126588436) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14967038151) (lf 90166933192740) (lf 14967038151) (lf 14967038151)) (lf 3522869) (lf 8265096193911231774748))) (node (node (node (lf 95118293082253) (lf 954862085505450036) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515701) (lf 6272640657369000624136) (lf 1515701) (lf 1515701)) (lf 15369789603) (lf 3441023)) (node (node (lf 7896026202252887867526) (lf 9150620990736868098106) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14295867589) (lf 6789167508031340363788) (lf 14295867589) (lf 14295867589)) (lf 16040943823) (lf 1008918476045942860)) (node (node (lf 10805813393) (lf 9150612001129799385178) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 8781532965983954173972) (lf 16040714439) (lf 16040714439)) (lf 2007229) (lf 954846692342661144)) (node (node (lf 401447) (lf 1130507971215212582) (lf 401447) (lf 401447)) (node (lf 2040021) (lf 7305739408983605051434) (lf 2040021) (lf 2040021)) (lf 3293511) (lf 9150638988642703196188)))) (node (node (node (node (lf 1204363) (lf 7822338316140471222316) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 16845176880) (lf 12550824099) (lf 12550824099)) (node (lf 9224362949183415074970) (lf 8781560015069509140550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408215)) (node (node (lf 14027071633) (lf 7527109351664846848054) (lf 14027071633) (lf 14027071633)) (node (lf 9224218816401005428890) (lf 7674755336560062316552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 61029942616135) (lf 963856091493089308)) (node (node (lf 12416393367) (lf 8486529206778466173004) (lf 12416393367) (lf 12416393367)) (node (lf 14027382921) (lf 7453160227091591118868) (lf 14027382921) (lf 14027382921)) (lf 2007219) (lf 123154631475296)) (node (node (lf 12148121765) (lf 1117018060370149476) (lf 12148121765) (lf 12148121765)) (node (lf 5839167571) (lf 7674755344256643710998) (lf 5839167571) (lf 5839167571)) (lf 3227913) (lf 6641602571436743295004))) (node (node (node (lf 11074084997) (lf 8412724198492798189612) (lf 11074084997) (lf 11074084997)) (node (lf 31339772698647) (lf 5460866824533992112136) (lf 31339772698647) (lf 31339772698647)) (lf 69825498701911) (lf 3539301)) (node (node (lf 46732801155093) (lf 9150548930943806783542) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325111) (lf 666609717644263436) (lf 12819325111) (lf 12819325111)) (lf 197920146923622) (lf 819754097556504628)) (node (node (lf 8043618171440365453450) (lf 8486511196778003169364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8043708269824413548682) (lf 7453205263087864905748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523817079) (lf 702645113209454616)) (node (node (lf 12416508041) (lf 1130512367248523272) (lf 12416508041) (lf 12416508041)) (node (lf 14295916741) (lf 8191183115727181119514) (lf 14295916741) (lf 14295916741)) (lf 3522845) (lf 810733703289798684))) (node (node (node (lf 17716936713) (lf 819754096684089396) (lf 17716936713) (lf 17716936713)) (node (lf 1515577) (lf 6789077433839769534472) (lf 1515577) (lf 1515577)) (lf 123710025113761) (lf 3539315)) (node (node (lf 7822230220957885309060) (lf 9150503897146556252218) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 13624729795) (lf 6051252709085342334988) (lf 13624729795) (lf 13624729795)) (lf 15906726117) (lf 1116992772475125814)) (node (node (lf 6936696433977169445004) (lf 9150593984532266614870) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8117504253868195217548) (lf 882786895388868628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2039929) (lf 819738703521300504)) (node (node (lf 26941055131685) (lf 1130496975025029142) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101255893) (lf 7453250308979743342630) (lf 15101255893) (lf 15101255893)) (lf 3277113) (lf 9150539909450900865052))) (node (node (node (lf 112711552966797) (lf 963869284760207412) (lf 112711552966797) (lf 112711552966797)) (node (lf 136901614280857) (lf 8191102041038283653128) (lf 136901614280857) (lf 136901614280857)) (lf 15772442819) (lf 819738704393715736)) (node (node (lf 18143619768341) (lf 1116994970625966138) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543813) (lf 765688909446594572) (lf 15369543813) (lf 15369543813)) (lf 15973843152) (lf 1117004867103031372)) (node (node (lf 15100813465) (lf 9150639022727563657306) (lf 15100813465) (lf 15100813465)) (node (lf 22549241932) (lf 936830093333495828) (lf 22549241932) (lf 22549241932)) (lf 1126034063100707004) (lf 963853891597418520)) (node (node (lf 516139) (lf 1130504672948715562) (lf 516139) (lf 516139)) (node (lf 1843353) (lf 7305793452179133595690) (lf 1843353) (lf 1843353)) (lf 3375437) (lf 7822230229749414133804))))) (node (node (node (node (node (lf 286725) (lf 810742499382820908) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 1130525563669954602) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 8191210153817619808312) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 7527046286980775231620) (lf 8486511179185817124916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576050203) (lf 8191120055436793167880) (lf 34638576050203) (lf 34638576050203)) (lf 1603338648727339076) (lf 1008889888743620632)) (node (node (lf 31337759301641) (lf 8412679180088710447180) (lf 31337759301641) (lf 31337759301641)) (node (lf 179227241013314) (lf 8191183108030599725068) (lf 179227241013314) (lf 179227241013314)) (lf 974947) (lf 1008923973604081750)) (node (node (lf 12013838499) (lf 9150612004428334268512) (lf 12013838499) (lf 12013838499)) (node (lf 15101206735) (lf 6051252714582900473878) (lf 15101206735) (lf 15101206735)) (lf 1040505) (lf 8486511163792654336024))) (node (node (node (lf 1597603) (lf 918828890439909420) (lf 1597603) (lf 1597603)) (node (lf 11363446580124630417428) (lf 1103490773108179006) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832853149) (lf 3473755)) (node (node (lf 10134659219) (lf 8265060179407863906358) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 6051198665889813790732) (lf 12685107357) (lf 12685107357)) (lf 131407143526567) (lf 1116978478823964700)) (node (node (lf 12416458905) (lf 9150639015030982262860) (lf 12416458905) (lf 12416458905)) (node (lf 1712265) (lf 6272586620770541846548) (lf 1712265) (lf 1712265)) (lf 2056419) (lf 1117019160754192486)) (node (node (lf 15369281669) (lf 1103463281693196296) (lf 15369281669) (lf 15369281669)) (node (lf 14295916739) (lf 7010483408616565243930) (lf 14295916739) (lf 14295916739)) (lf 3277079) (lf 8264916049926136627228))) (node (node (node (lf 13221666949) (lf 9150611975841031946284) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 7231754255613330292744) (lf 105015777091735) (lf 105015777091735)) (lf 1008928926708973774) (lf 3441003)) (node (node (lf 99516339658901) (lf 8412724203990356328502) (lf 99516339658901) (lf 99516339658901)) (node (lf 12752224440) (lf 7231799293808627335180) (lf 12752224440) (lf 12752224440)) (lf 1630363545428901930) (lf 1008905281906409524)) (node (node (lf 15944730714125) (lf 1026937271729553492) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 6272640663966070390804) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 9150359763266782461976)) (node (node (lf 12349390984) (lf 137997836943368) (lf 12349390984) (lf 12349390984)) (node (lf 9003002017000365523092) (lf 7010528450110397169700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522861) (lf 9150404801462079504412))) (node (node (node (lf 1269899) (lf 8486421107193269551156) (lf 1269899) (lf 1269899)) (node (lf 1405189058262908980) (lf 6272586614173472079880) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 1859683) (lf 3473785)) (node (node (lf 1252047977019793426) (lf 9150548933142830039098) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1613893) (lf 8191075021639542636556) (lf 1613893) (lf 1613893)) (lf 1941677) (lf 981886982677020730)) (node (node (lf 8117414157133615890572) (lf 1035945570495938646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027448523) (lf 828743702276407316) (lf 14027448523) (lf 14027448523)) (lf 2056411) (lf 9150503878454858579992)) (node (node (lf 130303739076749) (lf 137999044444186) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255833) (lf 8191210143922015158310) (lf 15101255833) (lf 15101255833)) (lf 3350935) (lf 8634085118581622439964)))) (node (node (node (node (lf 1138821) (lf 8633895976193365557292) (lf 1138821) (lf 1138821)) (node (lf 12282405043) (lf 138001460478000) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224209946) (lf 8781541992974418231352) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375445)) (node (node (lf 1695879) (lf 9150611980239078457396) (lf 1695879) (lf 1695879)) (node (lf 105016045559987) (lf 8781505937789120135176) (lf 105016045559987) (lf 105016045559987)) (lf 1099008066820260036) (lf 83572212875288)) (node (node (lf 31338296188937) (lf 9150566957436944203852) (lf 31338296188937) (lf 31338296188937)) (node (lf 15503777987) (lf 8191264172823892541452) (lf 15503777987) (lf 15503777987)) (lf 811059) (lf 1117012563684425818)) (node (node (lf 15235113123) (lf 9150639026026098540640) (lf 15235113123) (lf 15235113123)) (node (lf 123709085556881) (lf 7453250300183650320406) (lf 123709085556881) (lf 123709085556881)) (lf 3318163) (lf 9150611964845915668504))) (node (node (node (lf 2483101701) (lf 8265105209906579554348) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 138001460822078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 3440993)) (node (node (lf 10403111059) (lf 9150503894947532996662) (lf 10403111059) (lf 10403111059)) (node (lf 12685058221) (lf 6789068428839538032652) (lf 12685058221) (lf 12685058221)) (lf 1108016365720846502) (lf 837764098019508268)) (node (node (lf 102814874558611) (lf 8265105231896812109908) (lf 102814874558611) (lf 102814874558611)) (node (lf 1486237360156401730) (lf 7674539170375017906196) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1728691) (lf 136348502573176)) (node (node (lf 12282290339) (lf 1130494775062216712) (lf 12282290339) (lf 12282290339)) (node (lf 14430134419) (lf 8191102050933888303130) (lf 14430134419) (lf 14430134419)) (lf 3473689) (lf 6715425576528734748700))) (node (node (node (lf 1237127) (lf 9150638997438796218412) (lf 1237127) (lf 1237127)) (node (lf 135801968320663) (lf 5903624711100845686792) (lf 135801968320663) (lf 135801968320663)) (lf 122610177982670) (lf 3285391)) (node (node (lf 117108525670533) (lf 9150611981338590085174) (lf 117108525670533) (lf 117108525670533)) (node (lf 12617973920) (lf 6051225687487578062860) (lf 12617973920) (lf 12617973920)) (lf 129207851638955) (lf 837769595577647158)) (node (node (lf 1279038238836817932) (lf 1053958869493825620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535388872717) (lf 765693303735009300) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 8486313005409049673752)) (node (node (lf 102815948431523) (lf 1130507969470382092) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104422856248672326) (lf 828752495148138532) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424565) (lf 9150503880653881835548))) (node (node (node (lf 42334217805837) (lf 8412670159695316156468) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515703) (lf 6272631650169745866760) (lf 1515703) (lf 1515703)) (lf 15504023779) (lf 3416479)) (node (node (lf 118209782145171) (lf 1008908579568877626) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295802051) (lf 8191093036038052151308) (lf 14295802051) (lf 14295802051)) (lf 1957999) (lf 1116994971498381370)) (node (node (lf 158336117121048) (lf 8412724223781565628506) (lf 158336117121048) (lf 158336117121048)) (node (lf 13893198023) (lf 7305793440084505690132) (lf 13893198023) (lf 13893198023)) (lf 2056381) (lf 8412670144302153367576)) (node (node (lf 1062952877763674252) (lf 1103503965503078436) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843413) (lf 909820588183650346) (lf 1843413) (lf 1843413)) (lf 3211591) (lf 1026906485403975708)))) (node (node (node (node (lf 1204359) (lf 8043618180232095678508) (lf 1204359) (lf 1204359)) (node (lf 12550856883) (lf 138002265882672) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 8781650079365475319864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490133)) (node (node (lf 14026940557) (lf 9150639001836842729524) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 7453376393276635529224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1099008066820014244) (lf 837755301926486044)) (node (node (lf 88520954929301) (lf 8634085144969901506636) (lf 88520954929301) (lf 88520954929301)) (node (lf 8486466157489704943750) (lf 6272568606372032331796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056437) (lf 1117015861950873696)) (node (node (lf 12148056227) (lf 1035953267077333092) (lf 12148056227) (lf 12148056227)) (node (lf 1712273) (lf 8191210135125922136086) (lf 1712273) (lf 1712273)) (lf 3383707) (lf 9150638986443679940632))) (node (node (node (lf 4630814725) (lf 8412697176895033917484) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 134703462809670) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3424613)) (node (node (lf 1220629) (lf 9150539923744552026166) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 7453151215494289850380) (lf 4228341815) (lf 4228341815)) (lf 9076870067985174806694) (lf 1008900883859898412)) (node (node (lf 837755303000948874) (lf 9150566961834990714964) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 129207314784459) (lf 6789122476433113088020) (lf 129207314784459) (lf 129207314784459)) (lf 2007253) (lf 8412417942723020161048)) (node (node (lf 1035927981061849222) (lf 1130507969201946632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186922681647124) (lf 7305739400187512029210) (lf 186922681647124) (lf 186922681647124)) (lf 3391773) (lf 8412526031313100505116))) (node (node (node (lf 145137145552900) (lf 8264961099116549947444) (lf 145137145552900) (lf 145137145552900)) (node (lf 9076626847213796245654) (lf 5903633718300100444168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457250336) (lf 3424627)) (node (node (lf 7822230220957885309074) (lf 9150639002936354357302) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 13624713411) (lf 6789095450437302304780) (lf 13624713411) (lf 13624713411)) (lf 9224435015574619766954) (lf 1026920779927552054)) (node (node (lf 121506840682651) (lf 981902374967394390) (lf 121506840682651) (lf 121506840682651)) (node (lf 114912724082885) (lf 765693307493105684) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 8264961083723387158552)) (node (node (lf 8633913990596238000266) (lf 1103489670777962516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14967038103) (lf 828752498369429540) (lf 14967038103) (lf 14967038103)) (lf 3359031) (lf 8412670146501176623132))) (node (node (node (lf 112710479126669) (lf 8043744285419708792884) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622745) (lf 7010510420318724866056) (lf 12416622745) (lf 12416622745)) (lf 15772475619) (lf 702645114081869848)) (node (node (lf 963870386017198214) (lf 1035930177333149754) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 15369609413) (lf 7010528436916257636364) (lf 15369609413) (lf 15369609413)) (lf 16040911055) (lf 1026932874555457612)) (node (node (lf 123705863938193) (lf 1026940570264436826) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040845519) (lf 7674737328758622568468) (lf 16040845519) (lf 16040845519)) (lf 1941725) (lf 8043744270026546003992)) (node (node (lf 516145) (lf 1130517866820010022) (lf 516145) (lf 516145)) (node (lf 1745049) (lf 7453313361573549899818) (lf 1745049) (lf 1745049)) (lf 3342663) (lf 1053928083168247836)))) (node (node (node (node (lf 1335435) (lf 8043699245025388494892) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 1103489673193881656) (lf 12550824083) (lf 12550824083)) (lf 9224371956382669815962) (lf 3424599)) (node (node (lf 936836693155217544) (lf 8264979114614571089974) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227823600260169882) (lf 8191264170624869285896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 61029942616103) (lf 981870490002604060)) (node (node (lf 88520954912905) (lf 9150611993433217990732) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630345) (lf 7674521155976508391444) (lf 1630345) (lf 1630345)) (lf 2056439) (lf 1117018060974129252)) (node (node (lf 11611185285) (lf 9150639029324633423974) (lf 11611185285) (lf 11611185285)) (node (lf 6107603027) (lf 8191264178321450680342) (lf 6107603027) (lf 6107603027)) (lf 3326217) (lf 6715389547731715719196))) (node (node (node (lf 10000375941) (lf 8634085127377715462188) (lf 10000375941) (lf 10000375941)) (node (lf 34638307581975) (lf 5534653800828964536328) (lf 34638307581975) (lf 34638307581975)) (lf 69825364451415) (lf 3457383)) (node (node (lf 46732801187861) (lf 963870384271835190) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819316918) (lf 8781316788803793485836) (lf 12819316918) (lf 12819316918)) (lf 1925227) (lf 837768496066019380)) (node (node (lf 981886983751221386) (lf 8634085149367948017748) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8634004080183119200394) (lf 7674566191972782178324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147495) (lf 6641602569237720039448)) (node (node (lf 12416491657) (lf 1130514566271811592) (lf 12416491657) (lf 12416491657)) (node (lf 14295916693) (lf 7231862355198526914592) (lf 14295916693) (lf 14295916693)) (lf 3244321) (lf 7527091322972686172188))) (node (node (node (lf 1122437) (lf 8264979113515059462196) (lf 1122437) (lf 1122437)) (node (lf 31339772813337) (lf 7231799291609604079624) (lf 31339772813337) (lf 31339772813337)) (lf 15101304993) (lf 3252619)) (node (node (lf 1237015) (lf 8265096210403906191418) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 6272613637970259607564) (lf 14161600707) (lf 14161600707)) (lf 15906726093) (lf 100064887291958)) (node (node (lf 8117288054694580748428) (lf 1008923972731666518) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8707800064226900869260) (lf 81370840170516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121032761) (lf 8264979098121896673304)) (node (node (lf 26941055131661) (lf 137998776008726) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761493) (lf 909818389160394790) (lf 1761493) (lf 1761493)) (lf 3359035) (lf 954848891365916700))) (node (node (node (lf 6346382602072256233604) (lf 8265123228703135580212) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515673) (lf 8781397851398063046664) (lf 1515673) (lf 1515673)) (lf 8634112179769926238370) (lf 837753102903230488)) (node (node (lf 13745439023113) (lf 8265096220299510841420) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377247941) (lf 855760899175481356) (lf 125908377247941) (lf 125908377247941)) (lf 1949932) (lf 112159515197516)) (node (node (lf 15100813457) (lf 1053962168028708954) (lf 15100813457) (lf 15100813457)) (node (lf 22549364817) (lf 6051225692985136201750) (lf 22549364817) (lf 22549364817)) (lf 8523735135) (lf 8265123213309972791320)) (node (node (lf 516135) (lf 1130507971483648042) (lf 516135) (lf 516135)) (node (lf 16711950489) (lf 7453376411968333201450) (lf 16711950489) (lf 16711950489)) (lf 3440973) (lf 8264952087519248678956))))) (node (node (node (node (node (lf 548899) (lf 7527091331768779194412) (lf 548899) (lf 548899)) (node (lf 3691421747) (lf 138000118644778) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 8191237175415384080440) (lf 50033349713947) (lf 50033349713947)) (lf 3260753)) (node (node (lf 1187979) (lf 8634085131775761973300) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629418) (lf 7305739390291907379208) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1603338648727339044) (lf 1026904287253135384)) (node (node (lf 18143619751945) (lf 9150548943038434689100) (lf 18143619751945) (lf 18143619751945)) (node (lf 179227241136199) (lf 828739304229896204) (lf 179227241136199) (lf 179227241136199)) (lf 974931) (lf 1117010364661170262)) (node (node (lf 15235063971) (lf 1026943868799320160) (lf 15235063971) (lf 15235063971)) (node (lf 15101206733) (lf 6272613643467817746454) (lf 15101206733) (lf 15101206733)) (lf 1040481) (lf 8634085116382599184408))) (node (node (node (lf 7158066364012550996100) (lf 8265096202707324796972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387137825643986964) (lf 1130514569895690302) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305045) (lf 3490139)) (node (node (lf 10403094675) (lf 8412634131997808754742) (lf 10403094675) (lf 10403094675)) (node (lf 1548469) (lf 6124985642184786214924) (lf 1548469) (lf 1548469)) (lf 135805726941351) (lf 85771236130844)) (node (node (lf 1269787) (lf 1053954471447314508) (lf 1269787) (lf 1269787)) (node (lf 114362498449544) (lf 693635709696950292) (lf 114362498449544) (lf 114362498449544)) (lf 2056371) (lf 126453166358630)) (node (node (lf 125905692565637) (lf 1103464381204840456) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916691) (lf 6272631660065350516762) (lf 14295916691) (lf 14295916691)) (lf 3326231) (lf 8486276978811053899804))) (node (node (node (lf 13221798021) (lf 1026915281496997932) (lf 13221798021) (lf 13221798021)) (node (lf 105015642841255) (lf 7453115184498247565320) (lf 105015642841255) (lf 105015642841255)) (lf 123160269373654) (lf 3457387)) (node (node (lf 117108525703317) (lf 8634085132875273601078) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222612640) (lf 7453160222693544607756) (lf 104466222612640) (lf 104466222612640)) (lf 1630361895557480490) (lf 1026919680415924276)) (node (node (lf 18143888187405) (lf 9150621005030519259220) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388921925) (lf 6789149498030877360148) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 774702707247513624)) (node (node (lf 12349374600) (lf 1103463281961631756) (lf 12349374600) (lf 12349374600)) (node (lf 1761367) (lf 7453250307880231714852) (lf 1761367) (lf 1761367)) (lf 3309873) (lf 819740902544556060))) (node (node (node (lf 1400971) (lf 9150503893848021368884) (lf 1400971) (lf 1400971)) (node (lf 12416639157) (lf 7305604282303086018568) (lf 12416639157) (lf 12416639157)) (lf 6913040483) (lf 3539321)) (node (node (lf 1252047979033067543) (lf 9150566947541339553850) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 46734412128323) (lf 6789140486433576091660) (lf 46734412128323) (lf 46734412128323)) (lf 15906676941) (lf 1008908580441292858)) (node (node (lf 1318945) (lf 9150639020528540401750) (lf 1318945) (lf 1318945)) (node (lf 14027448519) (lf 7231979442191768993812) (lf 14027448519) (lf 14027448519)) (lf 2056379) (lf 918817895323631640)) (node (node (lf 846771849111306380) (lf 1130507970409906202) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2040023) (lf 7453376409769309945894) (lf 2040023) (lf 2040023)) (lf 3547567) (lf 9150593952646429409308)))) (node (node (node (node (lf 1204357) (lf 9150404810258172526636) (lf 1204357) (lf 1204357)) (node (lf 12550840499) (lf 134703328297008) (lf 12550840499) (lf 12550840499)) (node (lf 1558295504352788506) (lf 8191264197013148352568) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 113259362467974) (lf 1026919679543509044) (lf 113259362467974) (lf 113259362467974)) (node (lf 105015911276715) (lf 7305793433487435923464) (lf 105015911276715) (lf 105015911276715)) (lf 1099008066820260004) (lf 774704907143184412)) (node (node (lf 84626873552489231146975240) (lf 981896877409255500) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15503909063) (lf 5682272796012252938260) (lf 15503909063) (lf 15503909063)) (lf 679987) (lf 119856096591962)) (node (node (lf 1351717) (lf 1053965466563592288) (lf 1351717) (lf 1351717)) (node (lf 14027432081) (lf 8191120063133374562326) (lf 14027432081) (lf 14027432081)) (lf 3416479) (lf 1026904286380720152))) (node (node (node (lf 4630585349) (lf 9150548925446248644652) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 1130534361105285182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832803997) (lf 3514795)) (node (node (lf 14161207443) (lf 918834387998048310) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 7010429357724455305228) (lf 12685058205) (lf 12685058205)) (lf 1071983720075411622) (lf 954857688331354156)) (node (node (lf 120407060603027) (lf 9150548947436481200212) (lf 120407060603027) (lf 120407060603027)) (node (lf 1486246157188948034) (lf 6125039689778361270292) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 9224480056518695862450) (lf 136348771008632)) (node (node (lf 15503515811) (lf 1130496974085505032) (lf 15503515811) (lf 15503515811)) (node (lf 14698569923) (lf 765696602269892634) (lf 14698569923) (lf 14698569923)) (lf 3522841) (lf 7527082315773431414812))) (node (node (node (lf 1368199) (lf 1053936879261270060) (lf 1368199) (lf 1368199)) (node (lf 7010591510958326464662) (lf 6789068426640514777096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3482023)) (node (node (lf 117110136348821) (lf 1026920779055136822) (lf 117110136348821) (lf 117110136348821)) (node (lf 4765294659) (lf 6125012663782550487052) (lf 4765294659) (lf 4765294659)) (lf 9224444023324234498250) (lf 918834388870463542)) (node (node (lf 1279039888305586188) (lf 1117009264277127252) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1495239061920104516) (lf 6789167512429386874900) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712130791) (lf 9150395792063801491480)) (node (node (lf 837764100167843978) (lf 1103492968776024076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104422856248672278) (lf 855774093315014692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473717) (lf 918820094346887196))) (node (node (node (lf 1207006484530044932) (lf 8486457135990288580660) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12416639129) (lf 738665108900970504) (lf 12416639129) (lf 12416639129)) (lf 15772459235) (lf 3359103)) (node (node (lf 819738705199775878) (lf 9150611983537613340730) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15369543875) (lf 738667311682322444) (lf 15369543875) (lf 15369543875)) (lf 69826438324327) (lf 102263910547514)) (node (node (lf 1297089471455658008) (lf 9150593986731289870426) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14966972619) (lf 8191237155624174780436) (lf 14966972619) (lf 14966972619)) (lf 2007277) (lf 8486457120597125791768)) (node (node (lf 1062952877763625100) (lf 1130496976098770982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16711950549) (lf 93465468076074) (lf 16711950549) (lf 16711950549)) (lf 3227975) (lf 9150620974244193681436)))) (node (node (node (node (lf 1335431) (lf 9150422824656682041388) (lf 1335431) (lf 1335431)) (node (lf 12282388643) (lf 138002668585008) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675162) (lf 1071957873766760504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539285)) (node (node (lf 10805715081) (lf 1053941277307781172) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029082) (lf 8191246156226359771144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892455) (lf 918820095219302428)) (node (node (lf 10805780631) (lf 9150593979034708475980) (lf 10805780631) (lf 10805780631)) (node (lf 1630405) (lf 6789077440436839301140) (lf 1630405) (lf 1630405)) (lf 2007267) (lf 1117015862219309152)) (node (node (lf 15369281699) (lf 9150639028225121796196) (lf 15369281699) (lf 15369281699)) (node (lf 15101206673) (lf 7453367393773962166294) (lf 15101206673) (lf 15101206673)) (lf 3178761) (lf 1053925884144992280))) (node (node (node (lf 9463472261) (lf 9150566939844758159404) (lf 9463472261) (lf 9463472261)) (node (lf 34638441930791) (lf 1130525565817438282) (lf 34638441930791) (lf 34638441930791)) (lf 53332690034775) (lf 3457381)) (node (node (lf 29139004497941) (lf 954863185017077814) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705591) (lf 7674512144379207122956) (lf 69823216705591) (lf 69823216705591)) (lf 66527500755045) (lf 1116987274916986924)) (node (node (lf 981870491076804746) (lf 981901275455766612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 120410416439491) (lf 7010483405318030360596) (lf 120410416439491) (lf 120410416439491)) (lf 2007221) (lf 8486204919017992585240)) (node (node (lf 12416508069) (lf 1103489669972656136) (lf 12416508069) (lf 12416508069)) (node (lf 1531270608053633044) (lf 7453313352777456877594) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440925) (lf 8486313007608072929308))) (node (node (node (lf 145137145552900) (lf 8412535051706494795828) (lf 145137145552900) (lf 145137145552900)) (node (lf 9076653869361651826838) (lf 6051207670890045292552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321425) (lf 3473779)) (node (node (lf 7822230218758660702340) (lf 1053942376819408950) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 14161584323) (lf 7010456379322219577356) (lf 14161584323) (lf 14161584323)) (lf 9224444022773874507946) (lf 1035927979182309430)) (node (node (lf 88521223348365) (lf 8412724221582542372950) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713566560397) (lf 828743699055116308) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943) (lf 8412535036313332006936)) (node (node (lf 1053944578863022218) (lf 134700107366420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430036119) (lf 7674728330355460833316) (lf 14430036119) (lf 14430036119)) (lf 3408183) (lf 8486457122796149047324))) (node (node (node (lf 112711552868493) (lf 8265105214304626065460) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622837) (lf 7305658325498614562824) (lf 16711622837) (lf 16711622837)) (lf 15504007363) (lf 774702708119928856)) (node (node (lf 963870385950048390) (lf 9150639005135377612858) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369674949) (lf 7453250294686092181516) (lf 15369674949) (lf 15369674949)) (lf 131407411994831) (lf 1035940073810214988)) (node (node (lf 15100813469) (lf 9150621008329054142554) (lf 15100813469) (lf 15100813469)) (node (lf 1712209) (lf 8191264177221939052564) (lf 1712209) (lf 1712209)) (lf 1941693) (lf 8265105198911463276568)) (node (node (lf 909361) (lf 1130534359494672422) (lf 909361) (lf 909361)) (node (lf 16711852185) (lf 828755796904312874) (lf 16711852185) (lf 16711852185)) (lf 3195211) (lf 1116978477951549468)))) (node (node (node (node (lf 1597579) (lf 8265060173910305767468) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 1103490772705525816) (lf 1482805) (lf 1482805)) (lf 15101305051) (lf 3359067)) (node (node (lf 1204243) (lf 9150422830154240180278) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 5534689831825006821388) (lf 1548475) (lf 1548475)) (lf 57731273252903) (lf 1008892087766876188)) (node (node (lf 10805780629) (lf 1026932873683042380) (lf 10805780629) (lf 10805780629)) (node (lf 1712325) (lf 675621314945531924) (lf 1712325) (lf 1712325)) (lf 2023651) (lf 1117018061242564708)) (node (node (lf 15369347237) (lf 1053968765098475622) (lf 15369347237) (lf 15369347237)) (node (lf 6107619411) (lf 6051252716781923729434) (lf 6107619411) (lf 6107619411)) (lf 3195149) (lf 7527046286976412385308))) (node (node (node (lf 11074117765) (lf 9150593961442522431532) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 6051162634893771505672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123710025195735) (lf 3260777)) (node (node (lf 99516071190675) (lf 8265123229802647207990) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819341473) (lf 5682272791614206427148) (lf 12819341473) (lf 12819341473)) (lf 61030076604459) (lf 918833289358835764)) (node (node (lf 1286173) (lf 9150593983432754987092) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456714) (lf 6272631656766815633428) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147479) (lf 7527046284777389129752)) (node (node (lf 12349391012) (lf 1103503963624030216) (lf 12349391012) (lf 12349391012)) (node (lf 14832804037) (lf 8191237162221244547104) (lf 14832804037) (lf 14832804037)) (lf 3277089) (lf 7822239228152575868956))) (node (node (node (lf 1187977) (lf 9150422829054728552500) (lf 1187977) (lf 1187977)) (node (lf 66524279136309) (lf 7453160220494521352200) (lf 66524279136309) (lf 66524279136309)) (lf 123709890896033) (lf 3375481)) (node (node (lf 30238247673875) (lf 9150539925943575281722) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235342531) (lf 7010483400919983849484) (lf 15235342531) (lf 15235342531)) (lf 15906726061) (lf 918836587893719098)) (node (node (lf 8117414157133615939732) (lf 9150611998930776129622) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8707854109071898132620) (lf 7305739396888977145876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693419988264484920) (lf 9150422813661565763608)) (node (node (lf 24741897609229) (lf 134700241584150) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711868629) (lf 7305739406784581795878) (lf 16711868629) (lf 16711868629)) (lf 3440955) (lf 9150548916650155622428))) (node (node (node (lf 7526974222789667537028) (lf 9150566944242804670516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2039993) (lf 765686706665242632) (lf 2039993) (lf 2039993)) (lf 1876069) (lf 918817896196046872)) (node (node (lf 31337759301653) (lf 9150539935839179931724) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412670172895966150788) (lf 999876089398820876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15973843152) (lf 1008922874092453972)) (node (node (lf 1008894837687255184) (lf 1117012562812010586) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027448525) (lf 6272586621870053474326) (lf 14027448525) (lf 14027448525)) (lf 8523735103) (lf 9150566928849641881624)) (node (node (lf 909351) (lf 1130512369530224682) (lf 909351) (lf 909351)) (node (lf 2039961) (lf 8191264189316566958122) (lf 2039961) (lf 2039961)) (lf 3457357) (lf 8412526040109193527340))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7896026213243641315372) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3959857203) (lf 1130534359763107882) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 882806689014251576) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293521)) (node (node (lf 1695889) (lf 9150593965840568942644) (lf 1695889) (lf 1695889)) (node (lf 1414164371814629402) (lf 7305766411889671651336) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1603336999258325028) (lf 1053925885017407512)) (node (node (lf 31338296188949) (lf 963882478899740748) (lf 31338296188949) (lf 31338296188949)) (node (lf 1468229559387742274) (lf 8781478918390379118604) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 974899) (lf 117657073336406)) (node (node (lf 11476983971) (lf 9150621011627589025888) (lf 11476983971) (lf 11476983971)) (node (lf 1712333) (lf 6789122477532624715798) (lf 1712333) (lf 1712333)) (lf 991329) (lf 9150593950447406153752))) (node (node (node (lf 1089541) (lf 9150539918246993887276) (lf 1089541) (lf 1089541)) (node (lf 1387139475112755220) (lf 1130517868430622782) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15101305037) (lf 3539291)) (node (node (lf 12013707411) (lf 8486421108292781178934) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 6272559594774731063308) (lf 1548461) (lf 1548461)) (lf 131407143297191) (lf 810742500255236140)) (node (node (lf 50031738724379) (lf 1117004866230616140) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 7010456383720266088468) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 1117021359777448042)) (node (node (lf 8412526040113556504708) (lf 1130488177992351752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698602707) (lf 738675004505620506) (lf 14698602707) (lf 14698602707)) (lf 3408153) (lf 9150359765465805717532))) (node (node (node (lf 7231862348606289805445) (lf 9150620983040286703660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642742935) (lf 7674476113383164837896) (lf 105015642742935) (lf 105015642742935)) (lf 123160269373646) (lf 3506539)) (node (node (lf 99516071190661) (lf 9150593966940080570422) (lf 99516071190661) (lf 99516071190661)) (node (lf 12752224416) (lf 7674521151578461880332) (lf 12752224416) (lf 12752224416)) (lf 131407546245291) (lf 1116991672963498036)) (node (node (lf 1279039888305635348) (lf 1035944470984310868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535388921869) (lf 8191102047635353419796) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 8264952076524132401176)) (node (node (lf 1400875) (lf 1130484879725854732) (lf 1400875) (lf 1400875)) (node (lf 65427317907527) (lf 765702103586127908) (lf 65427317907527) (lf 65427317907527)) (lf 3375413) (lf 9150422815860589019164))) (node (node (node (lf 1663115) (lf 918833288486420532) (lf 1663115) (lf 1663115)) (node (lf 12416639157) (lf 6051252706886319079432) (lf 12416639157) (lf 12416639157)) (lf 7181475939) (lf 3187075)) (node (node (lf 1252047979033059346) (lf 981886981804605498) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 55531042086981) (lf 7010501415318493364236) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 1035930178205564986)) (node (node (lf 53328528777241) (lf 1053959969005453398) (lf 53328528777241) (lf 53328528777241)) (node (lf 14966989007) (lf 7674701299961603538964) (lf 14966989007) (lf 14966989007)) (lf 2056429) (lf 8043735262827291246616)) (node (node (lf 1062952877763674276) (lf 1130496975696117792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761433) (lf 8781559997477323096102) (lf 1761433) (lf 1761433)) (lf 3195205) (lf 1008892086894460956)))) (node (node (node (node (lf 1335429) (lf 819749698637578284) (lf 1335429) (lf 1335429)) (node (lf 12148170915) (lf 134703462531120) (lf 12148170915) (lf 12148170915)) (node (lf 121510733373595) (lf 936849884542795832) (lf 121510733373595) (lf 121510733373595)) (lf 3424597)) (node (node (lf 9731940489) (lf 9150620987438333214772) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 7453367386077380771848) (lf 105015911276699) (lf 105015911276699)) (lf 1099004218327990436) (lf 810733704162213916)) (node (node (lf 10330320810210796666888) (lf 8412724216084984234060) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 127008023044291) (lf 5903633724897170210836) (lf 127008023044291) (lf 127008023044291)) (lf 1666396739890462770) (lf 1026943869671735392)) (node (node (lf 55528894341157) (lf 1117015861346893920) (lf 55528894341157) (lf 55528894341157)) (node (lf 1843409) (lf 7453313350578433622038) (lf 1843409) (lf 1843409)) (lf 3449251) (lf 9150620972045170425880))) (node (node (node (lf 4630618117) (lf 963864886713696300) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 134703328591940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832738461) (lf 3375461)) (node (node (lf 12013756563) (lf 8043735279319965663286) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 7231790286609372577804) (lf 12684992669) (lf 12684992669)) (lf 1108012517094375590) (lf 963864887586111532)) (node (node (lf 120409073885339) (lf 963886876946251860) (lf 120409073885339) (lf 120409073885339)) (node (lf 120410416455883) (lf 6272613642368306118676) (lf 120410416455883) (lf 120410416455883)) (lf 2040053) (lf 6346382606463792283672)) (node (node (lf 15503646887) (lf 137997836484616) (lf 15503646887) (lf 15503646887)) (node (lf 14698569875) (lf 7010528444612839030810) (lf 14698569875) (lf 14698569875)) (lf 3195163) (lf 7896017197248293535772))) (node (node (node (lf 1630343) (lf 1116987274044571692) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925158) (lf 7305577260705321746440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332689952801) (lf 3359091)) (node (node (lf 6641530511650192507012) (lf 9150620988537844842550) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5033730115) (lf 6272586616372495335436) (lf 5033730115) (lf 5033730115)) (lf 9224444023324234498218) (lf 981884783653765174)) (node (node (lf 88521223397525) (lf 8265123247394833252438) (lf 88521223397525) (lf 88521223397525)) (node (lf 1495239061920104460) (lf 7010528441314304147476) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712130775) (lf 810731504266543128)) (node (node (lf 1053936882281627786) (lf 1103503963892465676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12618104419007622332438) (lf 909817289648767012) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3506485) (lf 8043735265026314502172))) (node (node (node (lf 86321394720901) (lf 9150539922645040398388) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622839) (lf 8191093033839028895752) (lf 16711622839) (lf 16711622839)) (lf 15369789635) (lf 3383707)) (node (node (lf 963853893275631750) (lf 1026922978078392378) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 125908377182403) (lf 765688905688498188) (lf 125908377182403) (lf 125908377182403)) (lf 16040943847) (lf 963882479772155980)) (node (node (lf 10805813401) (lf 1008926171754922074) (lf 10805813401) (lf 10805813401)) (node (lf 16040714443) (lf 882786897804951572) (lf 16040714443) (lf 16040714443)) (lf 2007261) (lf 9150539907251877609496)) (node (node (lf 401451) (lf 137999849750566) (lf 401451) (lf 401451)) (node (lf 15101239449) (lf 7010591503803715354666) (lf 15101239449) (lf 15101239449)) (lf 3260743) (lf 1035913684658733084)))) (node (node (node (node (lf 1597575) (lf 837764097147093036) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 138003608223792) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 8191264200311683235902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359063)) (node (node (lf 14026940553) (lf 1116991672091082804) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150619963546) (lf 8781541966586139164680) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 57731273482311) (lf 954848892238331932)) (node (node (lf 10268893321) (lf 1008918475173527628) (lf 10268893321) (lf 10268893321)) (node (lf 1712327) (lf 7010438369321756573716) (lf 1712327) (lf 1712327)) (lf 2007251) (lf 123154363039840)) (node (node (lf 125905692565667) (lf 1053967665586847844) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 7674728322658879438870) (lf 1728595) (lf 1728595)) (lf 3211529) (lf 1116976278928293912))) (node (node (node (lf 10000343173) (lf 981879285223211052) (lf 10000343173) (lf 10000343173)) (node (lf 34638441930775) (lf 134705073422430) (lf 34638441930775) (lf 34638441930775)) (lf 69825498701915) (lf 3506533)) (node (node (lf 46731190542357) (lf 8265105215404137693238) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 8191020978444014092300) (lf 8523341879) (lf 8523341879)) (lf 1621361843598311524) (lf 94567329153068)) (node (node (lf 981886983818403978) (lf 8412724220483030745172) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 129207314768067) (lf 7231844334202947633172) (lf 129207314768067) (lf 129207314768067)) (lf 2023543) (lf 9150287705672744402968)) (node (node (lf 11208532105) (lf 1103490769484300296) (lf 11208532105) (lf 11208532105)) (node (lf 186922681532436) (lf 7674674281662374150170) (lf 186922681532436) (lf 186922681532436)) (lf 3490077) (lf 9150395794262824747036))) (node (node (node (lf 17716813828) (lf 9150404814656219037748) (lf 17716813828) (lf 17716813828)) (node (lf 9076653868811560468630) (lf 6272568599774962565128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321377) (lf 3506547)) (node (node (lf 7822230220957683957892) (lf 1116992771602710582) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15235326147) (lf 693631315408535564) (lf 15235326147) (lf 15235326147)) (lf 1941739) (lf 1053942377691824182)) (node (node (lf 121506840682645) (lf 8634085150467459645526) (lf 121506840682645) (lf 121506840682645)) (node (lf 8707854109071898132676) (lf 855765297221992468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577650871) (lf 9150404799263056248856)) (node (node (lf 1417261) (lf 137998642249748) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 7231889380094826070054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424567) (lf 8634031075386093895708))) (node (node (node (lf 95118293049477) (lf 9150548929844295155764) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622745) (lf 7453232278088559411208) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 810731505138958360)) (node (node (lf 1253401) (lf 1053944575842664506) (lf 1253401) (lf 1253401)) (node (lf 14295801989) (lf 7674611223571009454092) (lf 14295801989) (lf 14295801989)) (lf 131407344877774) (lf 1053954472319729740)) (node (node (lf 10805780625) (lf 1035947769519194202) (lf 10805780625) (lf 10805780625)) (node (lf 184724396580940) (lf 909808495569223700) (lf 184724396580940) (lf 184724396580940)) (lf 1810621) (lf 9150548914451132366872)) (node (node (lf 352295) (lf 138000118186026) (lf 352295) (lf 352295)) (node (lf 2040033) (lf 7453340383171314171946) (lf 2040033) (lf 2040033)) (lf 3244363) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335443) (lf 8633995055385167888428) (lf 1335443) (lf 1335443)) (node (lf 1387139475112869924) (lf 1103489673596534846) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14832853205) (lf 3391835)) (node (node (lf 1543675923) (lf 837769594705231926) (lf 1543675923) (lf 1543675923)) (node (lf 12685107381) (lf 5682263784414951669772) (lf 12685107381) (lf 12685107381)) (lf 61029808136231) (lf 1026906486276390940)) (node (node (lf 12416393365) (lf 9150621000632472748108) (lf 12416393365) (lf 12416393365)) (node (lf 14027366537) (lf 6051225691885624573972) (lf 14027366537) (lf 14027366537)) (lf 2023635) (lf 125353654730852)) (node (node (lf 12148056197) (lf 1117019159881777254) (lf 12148056197) (lf 12148056197)) (node (lf 14430150867) (lf 6272613645666841002010) (lf 14430150867) (lf 14430150867)) (lf 3162391) (lf 7822194192156302082076))) (node (node (node (lf 13221601413) (lf 1008900882987483180) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 6272523563778688778248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123710025195727) (lf 3309929)) (node (node (lf 99516339626131) (lf 9150566945342316298294) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819308705) (lf 6272568601973985820684) (lf 12819308705) (lf 12819308705)) (lf 1630363545429098570) (lf 954862086377865268)) (node (node (lf 18143888236565) (lf 1008922873220038740) (lf 18143888236565) (lf 18143888236565)) (node (lf 8634058123378647646346) (lf 7231862348601457147924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147447) (lf 7822194189957278826520)) (node (node (lf 11141415048) (lf 1130525561388253192) (lf 11141415048) (lf 11141415048)) (node (lf 14832803989) (lf 8191102056431446442020) (lf 14832803989) (lf 14832803989)) (lf 3326241) (lf 7896026204447548293148))) (node (node (node (lf 1253513) (lf 837768495193604148) (lf 1253513) (lf 1253513)) (node (lf 66524279136281) (lf 8191029983444245594120) (lf 66524279136281) (lf 66524279136281)) (lf 15101206689) (lf 3408249)) (node (node (lf 47832447000599) (lf 954865384040333370) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 7231844329804901122060) (lf 14161633475) (lf 14161633475)) (lf 1941733) (lf 954865384912748602)) (node (node (lf 8117414157133615939724) (lf 1026938371241181270) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8707854107422429315212) (lf 7453313349478921994260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905708437688) (lf 837753102030815256)) (node (node (lf 26941055082509) (lf 1130494776270176282) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843415) (lf 828753597881057318) (lf 1843415) (lf 1843415)) (lf 3473723) (lf 9150566931048665137180))) (node (node (node (lf 7527046280383705464964) (lf 981883683269722164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 7010528434717234380808) (lf 16711622809) (lf 16711622809)) (lf 57731139264581) (lf 954846693215076376)) (node (node (lf 18143619768329) (lf 954875279644983372) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630279) (lf 76972793659404) (lf 1630279) (lf 1630279)) (lf 1949904) (lf 1117009265149542484)) (node (node (lf 11208532131) (lf 8486529217773582450784) (lf 11208532131) (lf 11208532131)) (node (lf 15101206735) (lf 6789095455934860443670) (lf 15101206735) (lf 15101206735)) (lf 8523604031) (lf 981868290106933272)) (node (node (lf 909375) (lf 1130514568553513002) (lf 909375) (lf 909375)) (node (lf 1117015867253227672) (lf 891813885987192880) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3490125) (lf 8486313016404165951532))))))
set_option maxRecDepth 524288 in
private def p22606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a4505856b0ac6159c4fd81e703b220cc2408a2a88ab076440941fd864614020fdc373191d07461b3808c82d305a40fc81f713e105a60fd89fa827707f409d856505760904666856b02d2018c6468c7f059605c422a8cde82d307444f081ef13c504ee0fe85630ac2159415d82330ad2018c6418c8d0276329c09e801f013a075467b81688ad3074466b89de83fb07f42e2856913e117160fe81f1141515a666685c483fb15a40fe8ccd140d07f62b481fc8ccf112c1ef84468bd30e3c28045698bd215ac2b485630aca199c0318c8d0276004c0528cdf011a026404981628ccf074466045e986d2337a2e2ccd513ea27da0b4c9d902d2279a0fdc1fb13d91696648859488ab0da415f8c8087a316bc2f541d198fe0f440f785c50aca0aec11983d119e617a41b48cdb03a2199c516824708aa16944fe466787a233cc2f4836903a232ba2f4ca0100ca32640f889f28b8b171466689f507a117160fe8cd519e6171451885e919d227ea2f4c1f307a1171617f85c506d232d22e2ccf313e607ec51343d198fe0f446798a1506d207444fb85c519a627ba2e2ccdb14260da42b084f7092a159415d85230a360bfc1688ce1095e0c0c4ed82410bd22824333810319dd0f4663f8cf3142a0da45058c530ac615942e28a1119d20f446678cdd142d17166798a1505fe32cc66a89f687a3158c1e845a585fe280c4ff89d905a217141e485a50be60c0267bccaf13df07dc4f74a3186d20dc45184cef8b2a016266ec57f11cd17d633485f4867b019c19e4c5399de158c66e84470ace314a67ac24705751156666856308aa111a1a0c06706813206640808c99df33741b98cee99e7159c678c3750a0133be2b3836709f90f461e8844a99db0d9c2254ceb83e607ec4f74ce98ace0744280445588aa2802673c37509f9338e672834099bb337463f4cdb80ce0dbc2b1856119b5337666f836919ba285c0e88ce699bb100c66f836903a2338c2b1856100ce336e1a0801719b507462b0856500ca075400a81d099b7158c2b08cdc83a315ac2b385610aca01940e881d5011a060466d4ce783de280a672c0170119338e50981ef13fd33861b485230a3615842b282bb09ee091c2574cdf8ace140266ec067067a0e340464cdb812607b2659c3690a46146c2b08065193232ca669ca2d1421281e0fc8a06945b1584669416981fe05a24faccd503e627ea0fec9f503fa07fc4f849f593ea07ec51646518cd619442874cd9823e0572029c02b00a5335e0f889e299ab07e40f78a0a99a7129c27b4a0783fe281a668c56b058d17ce2f185f2999f27dc1418a0a999b019464c45a1873a10d4204416982d203842d085ba999705bc0ae4cc9990e268230fc66b0c3d1836335860c998f081c1104cc5840e0a1a661c0930a0133060f989e2997f06d41614cbd840e087a63dc0630ac2159463d4cbb84b20b2a63dc1d3003e31ea65cc26b0585321e2c3898c98ef321c63b8cae996f0c642804cb58a46146c2b08cb3895e13da658c369011932be0f781f113d932b61b9844698ef159415d81af18ed171650189fd0b8a326a651c08f194532ae2b28ca88cb7081c65545998cb61662655c21f18c60a1a2edc66f0bb532a613582ba994f1594292851b057e094c15d459d8cd21672644c50f191218ba652c1750595328e030803500f517b632d85ec99430b441814c9f85a20f241834c8380c6320a2e2c09d014231ec4f045a18cb616822c5c58b0b89327627687fe8b3f199c2cf4c9b8792039a64cc5650ac2061c0ea415182a2323264bc26b059516be33485ae992b15ac2b385650ac207ac0f68c9380ca06040ea4c918cce17a2647c457088d32362b28563026f018c09b4c818a4a146c025804d04a63202645c59f0cce1652644c66f0c9d321e2b28561190b01940e84c838aca158c055813a9903159415d4c7f8ace13ea63ec1a1186d31ee2b2856318f3018c09d4c778ace158463ac4fb0a0231ce1b484f698c7318c2ed4c47855210bc6234c7181d2094a637c127028d31b6110865f0b9319ac2e44c698a6a31a2635c393011931a6105822c98cf08540124c658306009213cc2a3018609e22e9c66f0ba509e6297820d04f208b2631c66f0b8d31861cd83b298bf037c11f46538ca6143a41cc3f7107118762da860f8cc2183a2d8c61d0cde16c262ec0df0b1b102430f858d0c320f322afc52f0abd18962ba84fa8b27164c30e84068bc3189431685e098b7182c62cc66f0c39163e30d84070b1e188262bc50f0c42198432943cb8796315630586178cde185a629c4550a01314611085918b9e164430983b2989f09f41654c4d8442312e2da85cb8cc2172a624c29d08ae0b1a0b9c39d081101ce217807302e6057a623c17100e6057a622c54b1887037c1e64c41855215e261fc42b09ca0bec1ab4c3d87320ec261dc29900ca06040e74c39884a05f261bc53504e20a9411542998aca0a6261ac2a70af130ce043817c986317bc2d1c64b0b4530be14f820d045530b6044808b0049060e0c181850a5926fe2a7844493770dcc0464459880211644dd8403137d116622c8367088d30ae2178578898f131c0e84c29830e0732613c65f0c6319ac3184c25884e15e2611c32908190e462538c1c86ff0dfc1c8808c8cdb19bc3364c21816204d260fc3a3074a009260ec1870365306e21a839d080d) (ReplayFast.packedGroup 6 0x1be43938d4388ce07246a0c329098934fe21684230dfe1c2c69ec39b1a7702e46284d39844234be2e8861493f7018400c800b00c627ea696cd2d0d4609c43638d391a5e34ec35a49fb93f6056269dc06700c201940318ba7031e1c744ef872703922b3c0ef8bac974f0184032806315962e940ed8ba69a7309c436386d904120964033800b00ca006c0c68cbd0b8e176c1448d370d6a069c0e489df0e4d34de1548d3580c201946944d338e1634c61d084189a5f018403281e49a5b34b409e80610032002c032806304f609c434480cf0d8e02d454f8b2503b62c8a696c6d904121ad4159825900c2019414385dd0b9607940c68cbd04e21b1a695c7150b0a1cb2694c4e303d5349e31f85de9a4b01840328063159e2e7c0a28b229a471b5c15a87289a431c3415a86ce9a3f00a45124d1d822a0b2a68dc0670d62281c3594d098b0e1c4263dc5870d652c9e030806315ba2c9a59ac01901da046408a82bb05912b766848b3502862b725d1c5830d492c9e5938ba28b7714d463d45998b3216ea68cc5870d39345e21b84089a2b019c0318d13874e1062688c5870da1343e2c186da9a1b15dc1654d0b8b0e1b92593cb27028a2b52684c13f02822ab20c4c189031614b2683c52d03160a62682c4570891340e14881329a0306040e64c29874e30a267fc467090d33f61a38345155d33ee25381b28b2f01940464007800e165a67cc045004933de23a85550a5933ce15384e900ea07aa675c0ab01e933a610582ad0459338614881cc99bb0ae4109829294630ac45184cdb88ca121266bc39907653356061822c99a710942bc4cd1874e105206cc0a50265034e06c800d01a5333e2858486999b137c2804cc1812601fa65fc5d1043d32ce3118caf8bfa0d42653c20d053132663068631090614241d84c8f87420f0a118c273046132362ab83d69907183c1db4c818c7e131263dc2a50af1124617d849098a7318c6634c398aae03a41284c2f884630a609784148bcf179c301446f88e211bc0124c218742104a60ec2a10af12fae2db8bdb8176052a59cc5c303c12b861038288946305941624a2d88ce1312515c27d0abd28a61cd840c944f108420c459d8b3a17aa512c2d1060616962d2805683a302640e84a218792327c61880e6942f10a40b14a15805a0c0c509c5a500a9284601a807c941711041d38412941302ac0994a07874e107421e841280db02940a78132805f00bc1a5806c93bf13644ef4a03826604dc0588412940300ac02b49ff88f614b216ec42d0af10b6e16e82db0a5927f6213835693f70354216815e93ef18b44fac621080d27ce105822a93e3136c26949ef89ae15e24f6c46d091527a6025808c93cf119424349e5859a0c024f1c4f1011927860258cb093bf11b426949db89ae134a4ecc207050919be1cc81e88cd714bc2bc46698cd22f6c0fb8bea8cd307bc0f88bd88cc302fc0c980248cb315d42804657885615e2329c183034d07a62c485c683cb07a42ba81e48c9b0e1c280464b8b3e27622ccc59900a9191626e81ea85af0fac06842d585ae0b5429646418ba6171a12ac2a902bd0936126852104a918ce2168c388c5b1984329461b8cc2186a2ebc6610bad16a633085a88bcb198431945b38cd616ca2e8c5e50ba1170e2f285c28b7317942dc45ad8bca16b2309c62d0c2517fe31685fe8b6f18b42db463f8c9a191231dc64d0c7517f632685fc8c6b193431a45898cde1622304c66f0c81178e2f186088c5318a431f45d98c9617622dec64b0b79001e33480068bcf19a42f3450f8cb2143a32ac6570a1d193e32a850e8b13193c28740078b12001a4ecc0a101c10ce6033833881070184041407f80c201fa246c531091908be29a822e872301341c8433b80ce0cea19fc067067d133e2b084ce836701340d941d580ca07520e6c0650399073e03281ce9387019461441d380ca074a14ac565052910562b1841489a7158426944178ac6105a20cc5630831104e2b18412898f019426340f3809603ca07ac04b01e901f6030807c80f7018403d408180c20202078c04b01e103be02580ee891714c424544938a62124a247c531091d12462988490878714cc1e144d18ac2134226ac56109a913362b084cc845b14d411642318a6a08c2115c53504550a6e2b2829a852f159414b42938aca0a4a4dcc063184104d603181348267018c099413980c604e220dc563083526ce29a8c2e9363013460e413b827626e24d7c13b136126b609d89ae935704ec4d549a9827626ca4d3c13b138503b602580ec9067136c2bc45c18c9a1702409c4d70a0117162bc84e504e2069a2b4c2a703cd056e272857882b3056c2bb81588a4715d40fe445988b2050409f8ab288b32b840a18b3888ab115c0be4313809e0c4a0fdc44708920e9c20c41bb8aee0b0a0b4c38706ad05462b582c303f615ac2b38455037206ec668815103da31ec0b44455827626cc09d81f3135d07ee09d856b03f6115429189a688ab07ec09d856b08aa148c4d9445583f615ac2918569050633440fd8ccd0ad6116465f813b135e15ac2b185670aca26a40f3845488b304ec22c8cde8ad307ec666813b0ad626b4291c1b90585144e01182fc83f707ec67589e483f733ac5128cd118fe158c0fd856b1452100c161813b1366144c29185670376337c18f8a21092215a418c8cb28ad3)) (q (ReplayFast.packedGroup 6 0x1b3e5dc8b8104722eaa355c1450abd1a7e0a283c50abe1a36044806700c6147c224841a8d071a0c36885850db51a0e0ad83f70db1056e6878d4b028a1aac2c3868302b62e8c2c186bf0d1a109438c468d8b061a3438c46839a960514355858702b61a0c5d185830d9e1c642c1814500ce0064005806500c61a34503841708321c1c15d8433072e149c699868b02f20b142ba82a509a6035c56d468d8b061a7c38686fb024e0184031868c8d9f160c380468d80d61a342ad8ad68d43160c38c46838aee1a820adc2a90b8a1b440ad86830d4f05bc16546838b8a1bf436882090a7e019c032868304be1a9c2b9842f08461bc4384839b0d9e1c440e4832917e51b3e033806513be134c38784630d830b9c35dc6550d63184c1d846a78b8a1b44104853f0552156403080190016018c0b080b301aa14d4356870f0d4e1bf423383ff1a2a1c241cd83b30d5f184c32a46ad89be15e20adc5c50552019c030806500c614cc35f842d0e12057c0b0816f019a1a0c12f86ad13be1c440e48bf30652056c37846ad8d86002c032801b0e1e069c0c78bc103921a9e2bc84d70e211a860a2869b85760b0a34cc4ef09f51a3e0bc82ca8d1b019c030806315a62ed41a3838f176d0ace213869e828b2cd412c827d1a52051434786810d5209ec138868d0d3210b415946998d4e19d410480190016019403186ad01aa02e411085c70b9e174c3098b170d360eca346c2710d4e09ec33a820904b21a3435686a11a751a3634c82b38d7e1ac413886a704f619d4031868d056602d40938b0d01be1abc2c383d90d651aae2c186b68d43019c031839707361064358469f89c22cba34dc39b0d5e161c68d46998b8a31ea34bc4850d2318d42e6468f828a1a043554687833a0792340c2a71a6919ce10280b5044119a6102822085670064005827b04e2033a0a2c27d1a522cd40a282b30d951716154806100c63522202c06100c6108c0b08d150166335c37042b38a7e096403380190016019413d82710cf61aec10282b3019e1a4c05a82210b8e173c30b86130b0e1b9420286df0d7e1b8c1ec86e101be0e741e68b131632100c592440580ce0ecc66b839b0dc2281c37142b3855227ec0ba8d0a828b09f46948d4b166a09ec1388145055227ec0ba8d1104f609c415489fb057e05d420285c5056601840328be903be2bca2e2c27b04e20aa44fd82bf02ea101403285c505662f0a2e2c58700ce01940eb800b0036069c4ef8531036a0aa44fd8175057e018400c80630cd217140b086f101aa1afc5fb4669885e108c5fb86f0880b075c03380610016019400d81c90cd20a0c57d840515cd19a60e481d700ce002c032801b15a22e9c202cbcd034d0516138827b03ae09f46948d4b166a021403380610032002c032801b00c6033c0a282bf058205f45d18405039219a43398b2515a219fc5d38533084a06d40d385c5159a277c03586f68ce7006400580cf00c2049c1418673155a076c5ab46698392075c03380610016019400d86b90cf21b5c05a89df164a069c3698283031e2b9a202c08502fa0b0415f80190016033c0eb806100ca006c03184050d7219e405a89d116462a9c5a5812700d6077c36786cd167a10742e244058032002c067806100ca018c202812715de19cc55381df0cd119ce33f86bf0d0202d436046698d2e2d3c59e823b036a2d0a202cacf16fa2eb45d7823b03be2ea40da8ba4828b006413d800b04e2033c13e8d2904b22cd40338065028a1a4434786730a7e08243438ac903920a0c35089df0d3e063c65e85c70ba608fc11e858701be06a434e86990cd2281c34d84050b12118c4ed4ac98ce6006400580cf00ca2b2458980df0d320f7c68c4ac98ce6022403380650cfe1afc34d8ac9170a037c1ed8698959303e45c58403171a0f6c1f584428d0f019c03280630d0e277c35081c916fa2c8c07c8b9e8d0f1a3c0eb800b0036018c0d3869f031e2c7c5ce80f916f5051600c827b001609c406781d7166a019c03080650036018c09f81c915ba2c940a28abd159203e4343867713be069c342818f15952b7613d82710032002c067813f00c20a0c15d8adc828b076c0a28ba0964b01840318a9f03b62c92566cabd159a08ec56a4aef80c20194577814316952bee0ee81d915f52f364ef8d0895a3018403181dd03b22b42573cae703b62f32597c06700c20e241ae4b2788ce121256dc13f03920aec6918b26827f0194692813f0282050c597413f9a4a01840328aa7027e2b6a6a5c067057605426a4c42902ea057a5fbc06700ca1b443848bf70e21351623381c9098134c6194840689870ca40e484c2962f08246a446bf80ce018c20f8d308d2f35146a382bf162d19fe34b86bf0cee02ec33f46bf816e02d435f46978ce61a3c05c86969a93152c06f8d45047d351e5868a9d02822c3a6a2cb1305062c32696c54b18bd34a63758d2d1a521a8c093870b1a8a10746954d458dd634b469486a3024e1c2c36c820904b2019c0318d15082e10643828433072e0e8437f8d330d1209cc36380bb044234fe2e7861319ad34ce2a580df016e0f3462a83b29a531b64104806100ca0aa46998d290d692fde0e4832917ee2e2c11d8bd89a670aa412c806700c20064005806304f609c434486c713f60afc0a88d3f02c202cc06a82210a6617342bc863f1a66137c27084d70e3a) (q (ReplayFast.packedGroup 6 0x35be44b8585110d35b60e581c7064e161c2c18889122e1f9c4c282e7017628b44e98643183a172c2078d0b15aa23220d2c1a5004235ae68d833a834b11ac246848b034a0b4c616833a9ad3107460e4d1b86c6346a6b3c3af026210526b2c36306751ebe28084fb06c613da3d6c7ad0f5e358e1738c3c9ac315941098cf69abf0a342964d5d85b20dac19d4d0f884604bc6874d5b824a102a6acc2a7058d30762b28c1c9aaf0d041b183608bc317841444d558042004406a4d538c7e28b26a8c3990c59353e1d4802498c7318c4ec4d4d8c2618da0c5c18b030212326a5c2f30db9352632f85c90c1a088469dc50d076534d660d8c5b19ad2b5615c8acc870b0e1423045b18b6205324b3c97b129623544b38795086a2b52699c54d145534a621b84391251349605d80b90e71348e1d5852c9a430e6c5148c5b076132361d580eb1919320664086229a370dbc27e4ae195c2318c65e4d198c5a190c2624d118b0a2252687c4150a2e158c60e4d0b84ba19a2684c5d10cd133763168642967b2cf41db4cd5830e075265fc93d0b0624fa63dc5830fcd31562c188888e2f1c5c2c18712986b1d34615c5830e9d19860cf8660937f14cc4df4c29873234ca326c4e10c992f362118bcc9757107c5d54b25855a33524d5c423185109a60248b25009a07c44d540c3818609a2609c4e309ae13846018c13010e020403f8bc300220cfa609c4e309ae1384601833d06762f0c008808298072ebc5f4807e97ef00f40d34bf3867a0cec1d082d307852f8e1b18be297d3003c0e74be386de13fa5e6c12f082d2f0e2ba8573177304bc5dbc4150a560a625d7c087175b073c011833a83c3063c0f046e382ea1b8a5d5c12f17152ce659c86489753084c1274ba782ca0b2a5d2c529095d2e8623684d909192e7e106829f05292e760498080972f0b9c67f4b9381760b9c4e94b8d8a8e14f42a1899e9423023c5084b8b874210525c3c47700492e163ac874f04ba1e5a167c2cf068a0caa5c0c2bb053a0a62174c187039d00ce019848105d12cbe21482af165d2df60bf81b2807f00fc03d4b7b8a2e14441eb4b5787360ec25a7c3890a012d2e29383c28cc7198c2ae4b43858215e259ec6150ba2089a599c34906552cbe2718578964b01244d64a99854e07b2523ca990692291a591c4eb09f512c6235848c895b12c428e84ac963f13a461a4b198a621ab2266c3330999022e045801709c2135c19d4afb85462bea58bc4df09152c4e15382ca961f1544137855e942b0b3450a41e983d2087a52cc69319b529260808a48821303e452c41058212042c07f8105162904260848b3302062c3a084c0fb02122e1a586c54f14552c2613e804d0092070a57dc423025e0572579c5c904412bc614e82c695df108c2bc4ae781722b4456ecd2f198d2b6e23584ae95af02d46a34ad587322b4462a8c4495a302e466b44cb8992132c2544acd83aa073c10982a105292b2e04384f686730b4c19c4ac9854630aa094c40302512b1e1d48abf85c214b2089c11301dd21ae210832f14150e2e0bd838b08c11f4e31f86228f6718242e3476b853a337223fc5c70ba21624332847f0ab91cce3d9876b0e6602e43e9476b816a02ec3b547b38e921ecc05b886a957b119c23489188d9f01ac36749d18aca0a742bc49bf873e1c262ab852c8e07119c24145058a0a141c62846e388521182134c26919d11b862ba85730dbf057c0ae803b00fd1b76235848a8da717fc31b46d188ce18bc30484be8d9f053430e83b48d9700fc041469f88ce1214349ccbf0c711a360308065080b06640f242838d02056e0ad870305061014375461f80be0712202c38f1a150fb65fa8b0503b63002141c15b0506051434f83ed0abe1b2c59a80890a9e15343468707137e1b8437382bb0dda1b4437484f709da1b4c11b8c1287db056c1f683e50dc10fb60ad82830dca1b2c59a854b07da0aa430f840507e21b7a30fc433086a1b3c371440587321a4c0b2806100c60f3430c861b0c1a187c315840507660ec422986e301660b8c1ba8c1b02c21aac21786dc8d270184031815902be02cc21684230dbe1b8c1cc8cd7086a19ee305861707990fb61f8815b05062cd41fe86df0d26021403080190016018c33d817d01a202dc6a342838d962cd403380610032002c03185c507c21a4c37083ed07f61b7c068867b073202dc06f8d33161a2c646a384330806116c20b86e282b70a0c1fb815a8e0f019c032851d13b51a0e05b8cd682b70a0c2e2868302b6051435a86a305662cd4033806100ca018c37c806b0e0e072439389df13a21c2438549d18e3a1be4030801d00161afc37f82fd05761cb417382b516111c1e59a806100ca1c1a384c127157a2b4c11b82bb15a90a0e0ad82831a551c1e5788abf046e0aec5794703828a1b6e28084438aea1a6a141c14508860a0c36d46f781660eca36dc7030b0a1c1a221c54f0abd0a0e221828308661b44367c06700c6108c20b46ab8d562b1c1a28ac28d570d1c1a48b968507110c34182a9078a051434f8b3501120aec22482c502de0a0a34fc01b03661a2e2a6855e8507019403186cf0da60ad4141868b01be2e32221c3c50d06051459a80890036018c34f84430d5615340d982bb0da21b3c36982b51a42049c35246d398062e4c11c8be28da31b4438484390e191b4621a843b0e31) (ReplayFast.packedGroup 6 0x34e456846d38ab61212259c89709da223a207c1dd14590b8664e8802851b0d44369848683530b9c0358bda834b2eb455f8565051a06943ed85830b0a1f646c487d0834b0a340d2894b0aca160c2c28949053a19ac20e893a834b0b841468bad1aba06942b28327035212cc5dc85850ed60a7468584671ad6063c591806b139e19ac20e840f11620a64102852113d617ec321834f19ce12fa4f5c5cb1b3a087a4e7c565053a35ac2c28b2300d61dac55f88b30f5e081420e8bb70af204946bc84bf0af6273c4f58d8b807a020a6bcc6430c92172c2dc821f029209645d34b2391fa2c8c47d4d6b904e2c8c6c24d0b92822c8c49b4bb9851a0c9c0d28d5d175a06a42b2894d053a19ac20782990f47148451544b390e221bc2c2852f1b2621a211ec34f06ea13fa0d4c5650ab21ebc2c1876b053a10744388829128622d42bc8467031e081429f825d0a32144428a821f052617342e382b10c6a18fc2e9823d090a12fc0d4849b09d612cc4a3428d975a2afc14687a30fe6160c3f8852f0b0a364c3f147a385c206945d68abf051a2ee42b283271a161e8c14e8d6b1af2119c0c782e7172e18bc31b86090bfe12fc1a68ce789d6339a6bcc7e116461fa26b5c7c916461f2a3d1c5650f4e1ea42c28d890f45342e55f85830ed61ea43e687eb0f8a063c102825d0d271a4c5cb4caf840a097410f4bb98f7215942c187b70b0a36243d84abf88460a8c5dc428d85c206945d6828d1a1602ec2b283271ad62afc6c5806b195e16143b5829d1b2e063c1738bdb06a210742fd88c50b9635e26cbc99516462602657c0bb195d362e2b2884d1096161441d8d89853a2c8e20e866a957f3604591892285bf0b7c55f4d6b8176160c4928caf932e1dac1738cae9a1722542c1858511262214591c52f1b250a36170828c8e37213c2c2883c851b35ac05d8bad1aba06941938b231a1636242c2871b0aee1074207829705320ac410185210a52084c6c5806b051a260c46185451b3a08842e685c70c7e174c6c8823d12fe06a42574d8b8b0a24546b988a31afe119c2a285c70b120e641f289008e3706945d68d6b1b12342c1938b23017615940338d8b00d60a3414e866b1aea1c6c1c7846102f6346c0464d8b975a35742b283271b2e119c0c7876b053a274433585110a2a22ac10282250b9a18fc6c884bf1b16247a6cbc5651b36246a6c4cd0b064e06945d68d6b164602ec6cb8577083a103c14c82030a42084c6cc806b051a26146c482210b9a173c2fe85b71b3f0d3c228814c9b1309646c44d99924e24746be85cf0c26335c1f289069b2f342c19381a5175a35ac5918d9900d60a346cb89989b33365c4934d0b864e06945d68d6b164602ec6858d990aee10742078299040614846cf8585145620f26cfc84f108a0b9c6d08d9d84b2157a6ccc1a5175a35ac1938b231a1602ec2b28d990b0a3674173876b053a19ac406883d040a367c6d0cd950441367e12c825b0d1e1d0a6cec5651086366e14e866a9b3306944278d978a5e27425edc0bb06a217ec300860f0b720ed45ed8397024a1052685c823104216142978d9310392c8e05d85870b06365c591806b051a261420e8bea851b063c173828c97d702ec3b5829d119a2edc685812517d6173a591c91d0ed6119c6be85cd0c7e2c8a6cbc58301762114411876b05ce203c6858d9593a6173a6c4c55f133135ae6c482e185c235aa6c9c41d13a1364623484ed097d36260d283271b1210746b48d6d08ce0b9c6c88d709b1336240d28565064e0a74335888b10ca200423382e71b2301ac1a885f90c122c8e59184be9b1f01ac1a84d8d8b0e31526c5c4eb095136260d283271806119c2c385831006219c444806b05ce0d442fc8609097e13ac6c3c38f09f1300e2c1888c96cb2d945f48c03054604bc0af816102de03526c2c8290b0a20925d6c1a517592ce66bd8b391b07160c4a54b398b0623fc4148b39128535ee2c188708f931f342c287c88fc31fac2c287e098f7161c63d4caf909a35ec0358caf0b9936064898585124935ee4268d7b11a935fe6be8585114635ec40e4d7d904622b46bdc18f1af308141124d77922a16144934d75933216144c14d73921e161448e4d71900616143fd4d6d90ce16144304d69911a16144404d0f853a084c15c829499cb15545d44cc3831e2e5a59cc18f00d62ce45164bad9a362eb25b2c01f039d0b8617082d3091506963268d0f034a2d92320c23d0c8219a25c9c69104492d961508b6496e318dc31c85d10c262b5656a822496db06bc2574b6583ce07ac01e8cc300f92b5628683b493a7184c1db428d972e1b4c1a841a58c9a069414682a11a360cec16f87af083a2b523d7ccbf0b0a161c4a641a5834a0a3669987ae839716144c541a5851a19340e581a50f5d0a363268d0f051a346c19d802100220b4c06b8b65132a268444989230fe20b9c2c280bb13a635a44c54b658b0e160c4c68997112a24943f98b931ad10a3632682a1051a10746b4851715ab10541488067058e346c0bd8ce506750a360e5864d1a1e346c19d802100220b4c06b8d6d1ade0a3405d8ac78fea16143f2428d86760b4c0e383271ae2260c48a898f08ce28b4173864316da15fc2bd8b6516e20a3427b829105be159420a8ad50ade231c10285450c5a0e644ac8553158d35c62c28999124e28b41738c830c85)))) (q (q (ReplayFast.packedGroup 6 0x359c1938843123601ac2ff8d911322104446586470f160fbc6ba4647840a02d412d8c4d029517fe32486470b7217fc41c428d883e0e84193884f124e26640c7806b08ce0a3417183c307d60fcc4c78797019e059c00887fd067630cc56c49198b061ee23a0c741034a240e1f586288e8306943a08bab114b0fac63d4741834a160c1f587408f4b309c2ae47418742107c20a853313a2138426f808b09c604946b383270f4a119c45284110b0e245c41f88c900d6063c102825d043e1d042e648a588ce14cc4e884e109c6161c48b883f131201ac0c784b5051a336c1718637078616dc059814a90d311c40ca848c90c7137c36e4841993a33fa41cc06b06a2052c40fc2e301660f0a405c98f1b22261a3fec41f074201143fbc04107851f8627184fc8d631ac431b440f85ce1e6a1a6c5fd0c7e2e5c2078350834b06941a684e10f932f8c19e47a593321e862c389848cdf159456446299b1a35ba2fcc2e7193112de0d78ce4839733242c181ca869b19341a644b3816e1d3a1a6c1a50353346c19e41a5835206944a585830b0a25241fb893a834b069427184e1178606a41a687db0b0616143ec83f70fa10d361a681a509c613845e181a91aba15cc6b38c13064e12cc25b84670bf2063c314806b0cde1eb43d0858500d60fdc3a088b10b9a081411280b507fa1da23d0c06b116a08143a085cd044a02d41fe87708e8317f431f87fd069d19be3d783f907be034c3b7892d01de02d454e8ab107922ada314c4e111fe23f42c283f711f517e62718d8507ee209a25bc4df128625042c283f7126d12ce1a681a9034a138426f84e30aea15cc193858311fe250c414806b08ce063c2598bb70ed6049445a820504ba35e410f84bf0b9a13ac2fe823c8967071c59c43fb871e13fa1a6c1a910e2160c437858507ee21a2170c1c7145906a60d284e109c60c9c5e182e103521fcc2c187f10b0a0fdc3f141a989c215cc172834d07f606a44928d810b060fdc49143fb89be265c2c18585132a0fdc4c0434d8176138426f84e3103e210442682e70b061614425883b0f5a0fec405874104b61e82172c8950b06161444983f711090b8619382e1096617e41728467031e0b9c5cb862f0c6e18242ff834c84ff153413f855e85cb069427184e11786137c17287eb0fc2160c1fb87e885cb17e417084b3034a138c2708bc31aba304c2b98327017601ac5ed82e50cde160c2c287a50f5a1f2424a854d0abe09fc0698ab115720c0c25b86290be11f261fb84df118625fc102854508d236441f286431aa225523d2c0bb09be15cc6ba838f08c205940bc83df029a1e2c4ae85b50c1e2b42337c1a505c212cc2fc832700d602ec26f866f13320fdc1f2898512be335c30886150bfa16e46cf466f8bf206942b982e1096601ac26f84e3182613845e180bb1aba359c2c38beb130a2fa41c780d708c22ac455b817907be03bc4af83c9153917e60d284e309c22f0c2fc87cd0b061f241fb87ca8bf30b8425981a509c6138426f808b0ae615b419380bb0bf21e94233818f0fee34cc2c18d671aee104445582050a8a0f7c112866f120920761cc85888fef138427187f70f5a0fdc2c289111afe1ecc6c847f78b06138448f8d9113d6190a3d2c0bb064e35cc2c1891b0f5a229410285450f4a1fdc2a6855f0766096468486148fef2af45dc89188f4b0e641f089028bf302ec27084df0116138c2b9891d0bf2249c1f2890719ae18543d685d11af91e6e05d8b7119fd17e60338587122e0e3c23087f702f60dbc04644b385c2069427184e1178617e425987a90b0634cc3d344b389661e6c173846705c20c9c05d881c8f433654334479b834a138c2708bc305c217e441185831a662082259c4b3034917e627183270966119c2fc82e710721e943d485411b22190c2f28483096a1e9c58783e50f361e841028d5090730c9c05d82e708ce207664185fb0c860d361a687fd897e0dd427584fe8f5b084c3b582b90aa209bc174824e8c03274c31b45f989c2138c41185830b0a20841fb881c8967137c27188450b06161441c884285c3069427184e11786304c19382e1096617e43dc85831a661eda2fcc327034a15cc2ba84e31826137c2708bc305c212cc3d687fd05ce119c03583510bf617e430085e50c1216e45cb8a2d097e07640e38bb7024a052c0a480b702ca2bf42ba874f0fff09ec16547fd864e304c25984e110ce160c69988648fef019c27f836318d51eb644685831a66222a259c4e10aea15cc3fb87fd09661ee43da8d910c86191c2f2860f0bfe34ec515854f0f5912ce173846700d60d442fd85f90c02179430485b9172e120c51684bf03b2071c5db8125029602dc3ff84b310c62bf62bd8afc90c70ff43a747ff8b0612d444847fd8fee138443388631b22190c32385e50bfe35b41fb8d3a8fef137c685888c882315542b280671a1e1dac2088be90312358401242e1834a138c27084df064e1ff43fb880305ce0b842c18d3310010b8627184df0ffa119c17087ff097e190c2f28483096a20041fb8d70978715cc5b28bc29a7711a469d82e709060d4425a806b0f6d34ee2708d3990ce160c4324d0b8b0635a41fb888a99cf081410f4c9d8d22089a5dcccdd1b212eb62948c3a96db15541294b238aaa2db2563cc7b158d2afe1748ba893d7172c3078d3b0449069632681a4939f) (q (ReplayFast.packedGroup 6 0x1e145e187a287bb1eb43358d0719d60f744c688311056228c4048853116e22c419482e7031e10ec1ce859319fd20ae3d6866b1a0e33ac1ee8831131a11143aa82a30fc615142338c5710f6081447d839b0b1218b4317860b0c4224244158cc3120124261cd843b15a2101c194876091f723ec4958d350ed121ee43083291acd20c62338831129e24c445e887b1212152c1cc8d80931b256c4c6896f111224fc1ce846712b620fc46489170a96063c1028c89172d273e37b815c8cd70fc4335496797520f741d08d728cd70f943d682a30aca33ac21781a50cd61f8e0b78c4e8cd716146ce89670cd61f8c45688bb116a1d6419489ce92cf259c44a47e38b0a3674233866b040a367c69e87650fc61de26cfc585125e23fc3f1c3290fc5367643f89531182366e49a877f1b33081412d87a29a9b35345cb4d97831e0b9c5cb8d930c6d36563488cfe93eb10ec4fa4d938c262d5a6c4cd89131936466a68cfe8fc7152c1ce87e28b27164c31746b18d622e5a683c2a30aca10ba5d4c2a3041a033413a822c9077088441d83cc87bb14bc1518565025e108c0d2854f13560e9c1f4844103f6341c10d83dc8d5f1abc1da490990f6330c484429384260a4c5d449f5975627d26c4c96f122e0b8449f412b8546007c0954ce380ce338a6c2c20504b602e411046e1872e10420d2c2a3025e35e42958741074214bc21189d10aca06942178bcd1a161b842244bab840a152c31643dd867600441ee8baa99d70a8c1068275181a08b40a782ca98af33ac078801f10e7086c3a047e398ae306a335c87910ce0e7419487e310e510be217866a8dc305bc04386e09b0308146444d7f85c6121a3b9c43708721dca335c4e10cd535f623384c09a0f1594683874096cb108c0978b65082d35e6211812f185e320e64184189ae704bc5138c2f065e11226b8c18f0d3d35be2e485a69adb1f4c25f4703876a35343814d3d840a096c69e4d21831e339a170c32905ce2d5c6908611024a18fc170829898fb3164317418b85b60c4a0a9c1530316083463e4d6b92de160c41c4d35865234d26b3c88910a621d43a38d3581be10ec5cd4d0b801e007c5d54c0d841a09d46064c51840a0e6c628415f82ba057c684c03b01a9054e29882a302a51ab605c8b3c82a7137c4e886ad02a6313a439c8790e9e21644398c4499bb0ca469a467b873219ea660ccc103a2057a5d7c423025e159415f89d10dc2021c5d781fb17991f8e3f18c1a964b09cc5924cd9875214b219ec3630679303661d822a977331642044bab81aa339256cc39d086a31124e7c0b91a69123e17c848e8f4702e44e7412382463362356c4df0f4634220c5c18b08461ab255fc36d0675062e0c58628832b097c3a3418b831620e42c1858712dd062e55f8cdd17560a8c29887af039635dc1cd8329032a1614395872d09be274468588d7040a2b6417182f905da062c5f58299024a348256cc4df10c62b642a4899e832b072c6bb832917561ebc1cd82a30a621c54389898f09be274468588c7040a15145dc8ad909620be41768195181933762c3858317562afc15185310f5e072c48b839b09be27441948d0b1192081429f825d15b20b8c66e4ad995b2122c092846318ae308a685c2a31a1e0ae46854d6184da30e26a8c5551aa1355e26f84b08927137c2494d51861a12ba6a5c16f0ffd2ee64c38bb9101533761518b571a42184430a81250bfa174466e83510442087c03480b3031a05842b9848c9a77197c2ae4d1b8bfa184268bc915199225b4611898a99cb05740b0809100fd28a66728a29124e0ca44d04d118736308a685c153058d342666e8c3b091933961cd8d1699bb14a42388740999325b41cd893c993b0ed449e4c9986ce0cbc1ab41a5834a320e1b684488317062c0e74c6b802a0232626c06300361d02613c5390a7e14ec4684c1d857203bc12648518a7e14f4428487390e621fc21a887890e710e421b887298270a8c3a0815d02c2003c0b8807e981b0a8c5f58025025704ac3a04c05906a16844164beb8432086c0124be980c601840b04be386522e6a5edcd5706bd2f0e3c2825b11892ee62348cdc976f14f429f88b685a70b4c19d4bad84ba09843a94bab885a1ab615185310aca1ab259cc26117092c0e6068c0506922c0a57ec2b90426095c5d48aeb84da03ba56cc48b175a124a564c4e51a952afe29884e50cdd27ae15c876b0aae09ac55f492599460c9241dc5c90c311f8e30d86208f9314e429f88d48eab1f240d2c1a507d6069420f83a1082a04945d5808b0a6627ac3aa89d30f5a0fd43f18d1111091f8e41d87e30b0a1fca41dc83b1b02161442688d5124a1e5255ec167028d20ee489883b118a24943c249eb8116072a4e9c4e31839022e0d283f10115249603586468117022c3e4c7550f9120e64b6858512f9207e21d843712b11d562ff81a485270ba414944a98e8214842544741839e0a62324c25d04c21d522ffc53309c210ac4e8428d80be0c92045c1a5120606945d5808b07d62b1a045c741034a107c29989d109c6022c1f5871a811706943a08bab083e359c29989d109c6304c26f84e107421054146808b08ce35740928327031e0fac6bb806b0bfe364425f858509d615ec4c38aeb0ffa069c0bf84ac8823172c2f28225103e121a045c3a1083e105429989d109c2137c04584e3024a) (ReplayFast.packedGroup 6 0xd566ca821e843308bc2168467018a04ac109820d040614ac0d282a3107a1c543898887118e063c20885fb0c42190c4c785450bfe23ec48a835512da0e741948959097e202c275857b0432102c1e1812505c624040b04355818a0694095820d110e14ac117842d107a080c233818f0822190c3898715054604bc6178d79083211041938355097e202c2758218845f0d3411780c50256084c28c8203034a160c3d7883f119209e40c7825d0d26245a1a6c12b041a069431440c5818a0d321cfc18f172633fa062c5870189086610d82190a520a8c0658025061e12a41478936818b03141ed822e818b08bc21684670256084c101852b034a0a8c6bc839f101a20b441a854b086a0e74328862d0c3218846228c05018a1d0a1cfc2a3034a04ac101820d0426119c117852b1af20e7c216818f082218842c2883912d2306c2ff83291aed0e7e216885710ee152c43e8435073a194431686190c4231142d0874d018b04940628cca86ab10b41e1816106aa2fca095c12b069b06940e5412b82560f6c1cf858308ce0d34095888512ae178c41f4957834a1dac68781c7024a256c6b585ff073a245c1948c811845178e2f1818f073e119c1a6812b110a06944aacbb70b06256c6b588c9073a07a21cfc4670256221421685e3069a0694151883d12da063c4aa839f131e17fc48a832912ae104410289eb118d255e3108643098a12fc0e3857b1ab60a624aac5e3069a069441e818f025622144b6846712b20e744aa88c70a9623ea4aac34d034a04ac442896d12b20e743b58d0f038e04944c7881f0bfe102448a86230652354a47dc2a3040a143c2e8821f04b6352c3c3482b8aa614b423a8b8682d313841788168825706940e58467045e178c1a6812b034a0a8c41585830f5e35ac6c4883f04f20e6c0c7851111f627ac464865d8a7e197247dc22f12b614f40f488c90ed60ba457e482b88ce08bc2f1834d034a04bc4158d0f1af22edc1cb85830f5e1974464486b88ee06b425745e38bc6160c435488590562212435c8fb069a21ac44448fb869a0a8c444853504f223ec6c4481d831a30da2f1c34d034a0a8c117881d110d0d362c3834c8b7f178c2df4937829e0b1a1a6c22f07b60d32487c5e50b96089c10f80b30a1635fc1e1434d85460d34484c2b919710d362c28909034a0d3409582a3121e225c09289690b4218844d0839d08ce2eac46b490f880230ec14c844512d2225c4d0884f11ae0ba421a839d08ce063c102854b01ea2efc2878b890ba208e410f4909834a242441c882b85463134097882b0e8124262c281a5045e25f4442c3a11af10d361a6886b85462076066827104591eb60c9819f00490c2e2aa81af08ea0c2c25745179876053c116434d8b0e08be0d281531aea069415187ad045e145c4c7898b107a221c233818f069a14ac28c85290432084c4638279103a24546648b97025e108c20c862f064e3574304880b097e13ac254434d834a145c41e822f110e063c4c58467131e1eb4151812b069a332440e88c71a1e0494442876b05d221aa40ec2050a8a143c2e88225043e02e412c86a70f0d0d360d2883d031e262c2338715131e0a8c097834d1a1e1d0448a88c710562e5c102854512b220743174517834a145c38d490180d20d42440c2050a8a18b2415c12f0046108c4d583a7088210646358c470675145e3d6822f034a0a8c28b82030a32084c31481cb0b0a063c13c8d7705ce2e5c31b86390c26174456a821f0172352c5c245178f5a08bc0d2812b0c52072c2c2818f0a2e20e441588d71a1e04944808d77110228a2480c76b05d209e4435c51113d62bf2415c1a50a2e20e42c2822f0c521eb41518d3d1a961e5a28bc1a50b0a1cac1518c4d045e1eb40a9812f08460a6461d8741001e008c1a68b651aee342c17e8cc105ce05bc5ea845117750d36151812f0e823134623827918d6145c4358d78845f06943d682a30a6a072c38d8467105609e448a82e711f635ac194822f024a0d3468b48fb841a14d4151812f173e0a6461d8baf136520ae10681a5039614d43d682a30b0a20ac4be8279116f0b84493488584f2245468b888198fa2e5a43dc4e106c10a4e1068b2502560a8c149483185ce18045cb482b841a0a8c0978c3b186d1f8e1d48cf68f5b06943d742938ed60ae413282e90526155c60e434d8c42188c2f2834c845f0834664898b053230ec0e3822f098a02cc321860f193919ae28184848cbb081412e85890d7611fc32e821f090215720f4c20504ba07a22c6c64d11550f76326890a84ff0e4c27f427989c219ba13ac54b18b906961f283dd0f5a054c1518565034a0fd45d4896718ae111413a8981118625544c2878112d610bc3aa80df08762f8c4874275854615942c2895f119a265c3c6897301be10d4217875517360ca448e41a587ba1eb40a982a30aca09d44c088c312aa261449b866b073210bc4878279110206944b583290876101c310860f17562b44234878104fe25fa13cc39907ba1eb40a988c3054609e46068781024a04bc06f896b0876163213ac3dd0f5a054c15185650b0a257c4668943085e247413a8d69034a25cc69e83fd0f1909d64cb82a3041a09d4606822d025e02cc66e897287bb0fc41ee466b8a8a152c4ad43dd87ca0f722c9cbb90b8d0f7633587ad054633ac1ee893b12ae22143f188c5040a))) (q (ReplayFast.packedGroup 6 0x100c549416d8b3205b2169c36305a5041e0838165020a292408440f981f204045554bc3815603ba1b5c03701a90b661b582d906252efe26f84fa899f13642674bbb854e0b0a2b4c4e30ad12ee61998a2695e702e45794bb7817619a25d7c20504ba1e8a289c0450a26069a5d4c16f05521ffa5cfc045034d2e6e1078025017a08b223ac1a11aad0c3e23a830f095d2e4e15281a113e52e366ab850109f612341b4846d09ed2e2e1328c6893e709944f94a6988ce18d431f8a6909092e2624f849b181100ce1a2803286030b441804b87857a15e2267c46d099d2d9620f8b8a969f069c0df4b259896051a57ec42d18812ba617a8b1695ab15d41614acd840e162238bc20b186d015e5848716800f001c02b4a699afa06340e381e6949b138c27d41ed80fa07b24bfc4df0dbb0bd436e496383122b3245bc4d712c50cbe152832e82d310ac0b4449189ca12421adc41d12fd0d6614f88b68227028c089400586b615cc1ac4003800600142d283009453259c0624a17855606641154a0b8176331a4fac099196118761cd80b707661874637435f80c2019c1af49eb80c6019c20c47738d821dca047c08f00fd273e1548ca492db108c4b649bf8a52147412845178552145a13cc53904f126b6252852c93570aa40ba8a16931b0e6c1da496d9416023240fc555095d0e961d083a518f112ae66a84ab09de075232ec81f0cba25b24c0c55719b1163e5c6858e92ff10f46684109820a29a40848a4c92d731dc4d649678aca0a8c28b43a38ba219942ae42ef85de0e8c1e1496389de133a4abc5531a4525560318065053125465748bcf03b62f1249bc4df09191c262b186c1074e1c22498c1fb082d24be0e4828492570114245490189be1a6247dc18103a522de106822c81c702ac076409f813e038a44ac1d503cd1f4e3e988008097012c0568d4f01e9224e0778252910b149c20c4279971a09e23e4c7c9109d178e1058708825b108c1d7812d0bc6213655f84188bc7108c2f18415067604b4616480b84a602b429647d390ba072444947c99342072447c47738aae348a3a4c0bf0049083e107821100491b0610a86c08e27323463389be8def20fc41b8435105d1b0610b80248d6313dc27f465d8872254230ccd290c31195648b832912dd19462ab8c708c5b14ac1274619925610ec49846038ee61dec21d8774814f029c054852c8bff13742b08578845f14e411745e38846104a2d0c207040a226a2c7c53b12c5145e214857889530a8c28b822a88ff00641a642e18b060a4e42c825f0e9d005606283eb002909d62a5839d065210ec2c7827484f315044b0421b908e063c447415f88ce12fa091c36f19c500562f185ff002a09e40af8d830f92160c44a884d11aa25ec0c7820504ba0e6c23f4015818a005410d812284eb10ec13a4279818a057c2c182930406146410d820d042609e4091860305c2203c46088591b2e22b2170c619073612a42d0429382be160c2f180c508520a8c2ff80150c06194440788c110b20b840c788ad052613841c482e30dc618b41ab4651818a0a8c30c82e1073612a4433864989c22d3a316c36d07be112a30cc87f09520e64307c3df12a5180e2338871116a20a449a818f0a7e07a41ce83df125d17fe062817505460cba2d0c39b08ce21642d088668bc703140ba82a3057209ac1624015825e00542f145a18a7e1b0223fc21f0b9e11fc6c944a988ce1972220c2051ae10f362aa84aa87631eb41154275873a310a0afc0c5054609d410185190436083410984a904f205d40af812307620f34425892312f2063c1738b570c2a174465d821e879b05d41e683df0736119c22082930d76063c117884e888310a4173892707f2180a1e6c8351216063c1738cbb06a90ec6432889310ae21f444b82e708ce0e6c2a286ba82bf03144a488fd10de22cc4a68467024624cc19483df125a054c4fa412382ea10a4151812f0246057a1a6c00b01aa2fa2197c271059509d613a83df01890a4e6c88b5684eb031421482a3079a12a40ba82750b420a4c4b28923134225e41cc82e708760ec43058c590812049468785e311a62c941978792852703140ba84290546119c2ff82930bc604941a682e105ce20d44a8844110f90d36151890b120a21940a9843b0a8610241a686211156183c15c8ad1058a09b43b14293818a05d421482a3164a0a4c30182e105ce25441cc83b10c2218d440e8b968c07242c4828763115610ec19745ff916e25f22f1c0c502ea10a415187411a16048e09182ca8b4303141e68175054610a409785a084eb0f34254892d129a252447e84670bc60494097893302a610ec1948c230c42188c31f8a2d038e1dac459827517561dbc592886e8bc703140ba84290546168661d874118260b2c08f8c371a1512a606282a302ea313a220c399031e1ac21e6c0c5085205d400a838908c2112c1b980c50712138427e434d9756081431086550812184c09289ce865f0e642a580df04ea0f34092861902ba183437b422f8a86151445c41a58bea180a039c087089500561518c4d018a04bc3a08073002a0234197843f1799054e1cd839d125904ae3e98c22818b03140a9812b034a260c2c189848433192442a825f0e9104ae2c380c5034a054c6ba40c5834a072c10c822f08ce031409582130a5606941a68583107e063c1ed8d7912a9) (q (ReplayFast.packedGroup 6 0x4ec36386d900ce018400c800b0d1203b412d80290d46033c05a8a7501ba0afc0038b1516ba2aac5af80a1000503760308063027e351c07f81ef166100a6086813b0d8e1b64344825b003203b40288065003629d415489fb057e070c0d9849500522fc40f78bfe8053043402881c5031a04ec363868904b6019c0308029171e347c56040298d8e1a2412d8205003203ec06f82230e0a173c1ed86130dfe0d3463084230e15001e033806100c62dfc5da8ad317660374001c0df05a200a40018006827701940318b0f145629d42908b80821b0434238813b046b02240f2413b827604342358b228277043423880890276079627b8bbe82770a2c0868531060e04ec0ad81e5065a0a7435a872d046a137c0da89d10596140422e8a64860f01940318307170108d60308065046a0d8c51e81d914810d8e0ed81dd14d90a2e145810c865b137c14dc46b0a9a12bc25881b50abd0a2e0308065147e1a1c0ad41e5836e355a09dc06100ca1a1a086c01b0276043414d805f03ca06cc53a828300c2002c032801b053e0a2c0d384e3054207aa145c29f0d8e1a2400c800b037a0afc14e89fb0d46033c05a828a83cb017c14d8a750d121b64030806500c62e0415d8307053e06e40db86c703ca096c35a859917822f2c0ed8ae4860f14845d2429b811209f42af854d0e0e0c8c358428b80c2018c09f81f783ee2922131c00b0032033c076806100c61b3437786950cfa1af406f8ad68477107420c410d961e04ec086811b89ae07f2086c7270e5a022400580650036018c68786810dd61ad40e4810d0b32069c590872309ee13b45e4410d80c6343c37586810d6a072409d826b0e3a08cc10e820b054a0cbc4f98b8b02ca06dc059811b0c9a1a2437c823b0e4612e42aa84ad0c7a094c27585d901b635f4131810d0b52190a11dc28b06c608ea145c06700ca2fec24e8bd884770d0c38e801d0016019437f82fd05ce2fe424e8bd6827704ec5878a6b0e590516587871c8277051409d823b051612745158722851702240328063051613dc1958529170229d2145c01b0366019c53b806300ca29c41838a7b09321c8426a8529170207e4539423b8a3a148400d81b300ca018c5c0829b04760cac14586d68657019c03289da85171c8439486e9093a0ad4539423b966a006c0d9808900ca12ec27b823b05160c1c24e86d50e4a0ad4373430794e212f453d428b94fe12f4545423b803606cc0338a8914ba29dc549823b0da905160328063028a0a2c290855517010a2e195832d0516036c0a2813b00ca018c18385270a520f5c5c08b0f08e6019c396870b0e4e1c141e48a9b06521be41598a64860f0cac196828b01b6051409d800b003612bc183852b048a0f5c15d8681053e34cc2cc81a70e0a0f24537430780ca12bc0a28063060d0cae0a2832b1a6634aa195c06700ca018c20e84190a3e149c29584af060f06bc5c0428b892a04ec044828b06560cb418381fb08910c1e35f840100ce29741688061147600740058063078a0e9c1838a270bd60bf42fa8b3314b50cb60448666865705141e9808900ce006403180f50892112c123841d110a207a145c14500ce0194031828b14c62a0452b8a8308060cb2145c32b028a0cb4033801905162a6c20d80ed01ea0fa4396843707c61c5220dc067048e07dc53b428b828a0a2c196c06700320194031832d170203b407a83e90a56106c385432d80ce018c2aa8243048e207c293841b0abe1c2a145c01900ca018c1968b81057603b414581191a390cb612381f714c2100c53c432b8276297c0338a5d05a2018c528840300c228ec24a85ed065a0cac1a183490aa210e452d45ed8bee17b4181455180ce29740308a3b003a002c1a1834914b60fc417e4145828a154253aca3f050529ae0fd8a658b0a1c522a8ca650aaa1542532ca3f1776056a51fc06500c60a5a2a8c1af095e14a4127414580ca018c1358145052f0a7414b429f80ca018c14f8ca687a3327c1e88128846b28fc53581df14f904ee11a8d33027508d611a813b04fa154209dc1fb027510e600e800b0df20bf41b1c3290d7e1c2a0fdc01d00160e3c1598be3064904ee396871d02760224033801d0016018c38a836303f6111c21086bf0df20bf437f82e715190d8e0318a6500ce2a541b184390e161c141d3841a8aa3157c044801b0e0e154427b81b3152e126c53a42358e46006c58781b30daa29d413e806500c6157c5428521170208d454349df873a0ca45d58643097d124621582fb16961242238c06500ce277a0cbc471032e1242623c2ab0332079a621c571059530f661e886e970b160c5c245198a3215c42b6806500c225540f5815a988315b42804c3d85ce2192617c5831285308e285821e8fff05e43ff493d8fca02ec49e4c1d8f0e16143cb4c198e9a063c3c54c138fb202e43db4c0d8a3215c44aa8b34980b0e4c2804289840e07241444bf384e20b0a16ec533055e0b725f3c03b01052f9604a817c8ee71dcc0124be387d60bf2047c5330ac6107c2bc4035806a023a1e5cc3d07320f2a5eac2b504120a125e7c39d1a6122de23988b693fb10b41e14389871227f25e6c06513e92f1615482c28c5b147c3164b2d8aa621ac1878024964309ac0d781bc95272a4c5f2849917cd2a4e24e849b183129265528b2102822cb22ccc71d0d6a063c3634363952a) (ReplayFast.packedGroup 6 0x2aa402580e70156025c07b8033147233bc08c80ab01d20f1401980ad092a0de2056cc91060902ae02580f515520b540708aa4812f0f54558400195520004026c1f1154900060008ab5009a2ae45548003011a0da40764001809a2aa40198a391572000c0468097015a2ac40fa8abb01620dcc1b781b3156e2acc119800101c22a72000c3c901560c0400085a4812f2aa404b8ab1094e03b60fa8aba812f125455481f515760dbc27a8ab3194217c42c581ef04022a9c0eb82e880672aa422c81f1154a06e40198aa101da2a7407c81b71572000c02481f51576045c2278ab713760b2c2ba8096822f05ac2df837a81db07c4552804b022e039e07680e1848e10e2058c18703de2a9a056c375088d02761b98d048097012c2038abb003e0d4c04e84ef036502761198353013a2aa40f98aad048e090454e8aab015a114451c40ad82060382025c04b083502ae05680e680970d4c04e801f00960dc41b9836f15622adc55980b1036608cc0558a9d0792326c056cc31060102ae00f8353016206cc4e389c5015602b41258247155a258c23940b180960dc4558836f15660b441b98ab706a60274010800d002600644e389c5092a0c0c2f585af03f20a045f5812907a202c454f41f9809612541b78ab306e62adc1b88ab106a6027400f81d5154e07e455682bb19ea08cc5108a9c8097007c1d581d500950eae00c801306a6008400689c7138a2fac1d584f707a3128c4d643ab80420a041a9809d015a0ebc05883ab153a0d0454f8ab309ee12542538ab107a2112c55b40e188ba0382239c1f9154d1176645805888a30c8c2288ab486270dc4189402b805612544d8804b88ba2a9a015caa905a20c0c2f9859b0006271c4e281ef144a016455380270056061c4d88aa3094a128c0da8aab02062a7467a804b1abd11760f78aa888a300cc550845d0c0a11441bd445d80662a8408085bd08a205aa019c03306a50d9655681f315510d4e16a8aa48067025402481b715462ae40018365011a2ac420d8369156a00cc1a9445986462ad21b2c049012a000c0468365088f0dc427f40e59922167c2238233048e090454e8aab02060392223c39113622ac424a8304860f2aac0da8aa285ab07c4554405585aa33e2029c04d138e271402980551546009c0bf802d004a0b5455742cd812a280451c4033859a000c20d844706de2acc18385e70065111e04a8049011910e60f98aac88372aec203c1f515510d4e1908aae85a72abc1a982d282c7314c6624071855e01c40b140978a02025c0e243e9845631a402080d087a71e343f5894311de18744b943cb89c6311a1d9cb3f16a207645ac437996fa07121b1c71b0b060d7e2c3883e869b04243b8432d865a0d343cf80b90f310d3605a80b70ff10cb639f872f01761cea195c39d01f50c1e1a2837885ff1cd43ea80b90f69042669284b30f71041e4298809031e230a06bc44701ae0232057c0af026504162dd82a901a503f60828109020e292c07e8a5285af09ec30f41e98a7e07a2131c5910449088e2168be8827f002c00d8d37034d022604484f68007000c2c18587027e0fe438c41f789ca0b5a0a8c39b016e0eca09fc151065e04fc00185830d9105060e4806700c20194031806b15ea2b3c19481270dd104fe09f83eb044504fe10e81510006018400c800b00c603540ac8ba305fe000c0fd8151043a002c00c80d500c2018c0ac867f065604fc001801d05662f8c1c783df028233f43798263096a1bd40d781f6828301840318b3b1656050455a42ff800608740a8806100c6002c00c80d502b20bfc10e800b0032035409f8587060d0cae033806100c611645944307999a1a0426f84710bd20c7438886b3162e072429480dd0dc90bfe26f85870bd21a7216bc42b05f60d7a145c68101ba0314294832a82a30544111c00303f7161c350415182a2000c00c800b00ca018c0ba80cf03f628fc68782bf0516088c1f5867e85170a2c33b825d0cf10a2e130825f0d71088e5aa81ef169907ee0f2800b0036054434081a702b617a426b808916420e3c35841e589be17a20a8c0290e2e088c0c682a5171602cc04281fb02fa03340a884d709c2079414585850e021ca441886fa85171bf438888310de1079638785850e3d0546152802917161c5c34681e50b760224033815112d631fc0db8cb71969088e5c9802883f70a940148b8b0032002c0ba82d683cb021400c800b02ae05f421280d0827701840328644821b108420b40fb865235b420340a1862a218a001c0a1000634aa06bc5630112019c03189308007000c044801d1a660f9418940a187ee0acc37c86810d6a019405088b70e4e000c03380610016006c39685c50d4601ac07d870b06522bd44e681c90dd60a7c06b842513a2137c2cc81a712a1035e36386a300ce018400c800b0dfe035c05d8ab281f70acc37c85c50d4601ac17f806700c2019403186bf083a0d6c4f584170dfe1c142958433071e150c06e86eb03922bdc57a83450795037614e89548143000c044801d07be0c4a001c00301422c3c6958b93021a01440fd40a1800600a614f806100ca10140ad4007835e070a001c10d00a2000c3408007021a1a04001826b00a20224005801b038a069c23881e4800f002c00d8555035e2b6c5a74003800604ec13d800702f234aa003c2cb054e0a740ad4003821a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c146088c0f172200bc60340178a96096c00b4247848e291c1a2834b1489058663c81608cdf31e412a4591819a1332004c0090b21154600485508b1f00242c7441b8012106a17fc00905fd077600481dc8ccf002441546618012278a02ac00900a911be004846e81af002406b465780122cb2325c00913e919160048b9a8c7b00244b6462b80121c22313c0090e25083e004820e8c1f0024360460580121eb2300c00917d5165e004859683a300240e845f9801219822fbc00913750236004808c86ff00241bf4025801200922fac009183d17ce21482a3165e045c00a45f1841a09dc50b45ed8a6a0ab408b45eb9406105a2f3c4eb02bd178e2fc8d3a885f0aa4217450b831e02ec63086110c2a18d42e88225044e142c369428785620a1a2cac0830b2900ee04186cb00760f0a1d8c009076114e62108832820b15d4082402f879200ba064c00901921d221e6c1b10799091e1238a4280af138429c404f822e0312024c0b701fd005e06f82051075002658480170b0e002200bc72b0b0a002602b8049009e0e3c1928017001219346668be28bb3107c64745c387922d1a2dfc0cd055a27f4295822c8b7b0bd422e40858c5e18e42ed85c30ba202122d7c3a1137116a613d817782ee0b2a2cfc209040e214a009c0210026133433089f28b3b160c3d0459b8b061ea22cac06b000112a629e84a88b23307c1e1458f93021dca2a8c3af075a0092120c6ab04822b141a58b988783221c16888e8851f047c1e080d2805f27942ce802e815f0a3c057454d868a12fa29cc5330cad095e57582568a4b1d540a74511982a2e245ef44f5900609843a244e7901a200412d874289ab27940168a12899b099c67444cb84e2273a07fc2e70c0203fa1abc35d007e0d5a25cc0bb07320b9c357412b873a049c095434d82120d343ed80b510e112ce56e8c60896312c460980b7016a21ba258c76f0e6e02ec3a643b7876e34bc16844ab8a521484292852b031212aa257c133083112a629f85391175123e117854b11ad0eae32e897c859b0b341d540f1885a03c2241c4df171904b600f812c82d7109c0b54473992a25aa145c5c505150e262708388861f154c18744478ab2111a1c5c4e315310556213838a829f107c610407d82aa01f209ac14f0269117626c89ec84d302641348cb1000628642b580610ace2f340f58c7688b3138c44a4453842e202a096c00d0259114610684a8889f14d42f144478a72163a21cc4211931022e25d808a88370104632440787020fd627984fe87ab138c16e43ab818a13a43374391855205c4165438589be301217fca4d05fe02b21bcc2091a590d962998cd286a7109c1c2434785f6218a183c2e7073202dc36743058176051a181c4850d220b42180c38f07fd0bfe1b482a70596026404642f388da0b561798b1685a7059c06f81da85a3081c112412b865204ac25f42cd89b619ba109c2b9042630e2162c807161e20b2157c18f0c62172461184848523014c2938bb884a30dcc08b84f6849712d452c424795220d1c54742418d562e52118c2ff046202dc05d874a84631db405a886c8423024404041f9808200f40b041f585ce1c0a0eec0a91a9d06e62608d27050904e615384e3011d04d6052813480fb024401d807c81e303c409c83f107b625a209cc0f1037210ac20f84250ae604e44868927122e0e741fa84350eca059c58788ad188a186c3158cf108a504e6212841f078a111409c80f103720efc2bb81dd06520e741f8898f07e610d460d87970c42189c0b3861b0b72311446b8b8b0c5202d46378b750eaa23e20eec3f112f9076e05a825b022235bc334413981e20fc44d040f1884a15640e5841f0856109407885870ca903c62ac81b9077a0efc215841f084a15cc0ec85871ad60f6c1f9895b0f1204e4078888904c202d427d81db09d6277c46441db84d606a45af40f1884a1e2420f85771716232412f827101e104e62318467162e2612078c95b0f12232406f8359045a23ac108812701e204e45bf41d98b0e245a0dcc42507e22b1a0d9c65d131d061e26d84cc82d7144428d8b1e8287008c0e640e58b0e03942ae412989c2309208bc56113dd03fe173848281f30a9411840f588d6123a076c2a50e2e01045c540e9855e0572072c53901ca25ba073c039034d039629c853d0c1d038627185e881630c3456d40ad89c61402055c0210022033a019c03315fe2bb40ec8af8813b0a74162409b9866112204bc51f0a560942042c207031e0a240e481e102860892038c1c917a9016641888c480a70ccc4f8404d89ce0674258404b85520b1a019c03317da07745e8403383be076c5e3402b854a2e2a000c365009608cc16a8aa5009a2a740198a39010a2a8407f80011552026c0fa81ef00a62aec5538ab1157226c40158495094a2acc50a84cb05a5012e16a8aa5009a2a740198a39010a2a8407f800100962aa40f781f3154e2ab40c3805900e216543258a9e80e30a446818ce118f2108c0384085955207cc55681ef154e07d455d81f1154a013454e80331472014c55880850b2a03941e283c9013a2ada042c001006628e455481f1154a013454e8059059a040c183405383e62ab40f78aa703ea2aec0f88aa5009a2a740008087010a00cc51c804b138e27142538391048209141248aab0316040c1e2805301ca1652026caa9009a) (ReplayFast.packedGroup 6 0xa94138832f058606fc34d820d08a230ec35085af07d60ec60be809501320f440e143798ac634541d3866681d7082c2aa8267035e094c29a80eb0fc61812107c2b506f1079e2318529103a12120d1c277041e068a052c175085226ac052825481f313a407c41a38c8a007c1d840f984e20a9429a81990d2a285c25581e6818f067c06380f881eb068c07a43f5854e1ffa027c565009d0e1e6308cd712a50ab6186865683db04240f68393015907b608481ed070202b20f6c10909c612041564191801e06440f642ad89ee2932118c501064608b2084c10909be17a41fa41e984e207a2084c10904620ab4214838f05521b8c620825109fd0d861cd8d3084630fd41c78ccd07ea0fac1fa82ff080e04241fa86490b0609fc040838705fe12fc1b084c5096a08c2262c0d30d821ccc0004231932624844248947133a2244118818f05ce210225fc3f907e90e1e17f88cd096a23421b0c25d052509fe565827e82d313841c383db08560bc40b4836105b22492098c13110e512f602f827b04590fd608482ad177e31cc66642ad82121b82116c1c516fa070a057c0af01b208b2084c3f507d604220f4c0cd055a16fc11682f705d6083a084c2ff021207a40628271055a1a6a0f4c2ff07ea04241ed82a9018a1a6c12c897f0c9a160c25480c5085a15642c3835d0c5216740e5891711d620fc2cf818f08ce072457084c503d204946b5839719062d921fac3f5071e333408483f5099604241fa82ff07f20f7c2f385830576005444688cd12be250c5d7878c87eb0bfc08480c50c9a2ea4154869b04e20fd417f838509be120636484f309f50fd62ac85830b0e18a43d7859d122e20fc3c4818f05ce1ab21c2c1710576012a084c10905fe000c152832f04e219e40df8193033e0fd41c283eb0bea05f41c9805d09010e161c2867887eb000c2d4859307ea0232240c2bb038608341e844078cf20a943ff83858d420aea1aac509090d06fe4d982ba821304240018407070a0232084c1bf02121564481423d8ca6140411dc64b059506fe0df88a5021107862c387c0837f08ec102825d021219342ac83eb0b06161c2ce81cb122e20fc233806b031e34840f483550b9a173c1cb82e30b8217f431f85b703c206fc25f83270caa107c38485d8847704241f58706837f13ac25e823c821304246bd8109037e160c3ed41bf821230bc084864d0ab206fc240825d19ce173431f85830f5e20a44a588ff071e01ac23384ff0cb207a427587ff072e12fc3b883270652191c49a81250475120617f8583116906fe0c785ba8213120448c8481180606fc326848105ca15642c1862910ce0e3c41886590ffe04220dfc64d090206342ac85831006219c314806b071e13fc32c87ff01a6042400086cb19460c9425381be89031204326859b05fe1c4435e820504ba160c3e686930fe5166e24086bd031e166a388c5830f8912063888481017609745db85cf0c26161c3268cd704ba160c59e872105ce1c52390c90707be245a240c0bb04ba2edc2e7861319ae081412e85831b42120438ac59d07be257a389c59309fd1c46326871105fe02ec2c188cd11aa20c4456471185fe160c407818f119916ee2c188288163154c0584269865e19e427d82690b750d4668d83508e1f02ec6d04709883202cc092814a8e0f0bfc1ae426984d21402382c0d3000112b6103826286bb160c2c388c886230a743ff422b8a6a06642f88277079612ac1154177854a09cc0bb808c84af13cc18884ac81a3029c068407580ea0d72127c257049d1ab613086ac85ff0bfc00184f18b26333219cc4f106711c0e2c985008deb0dc419246f3862613e2224cabf0ea910e6526864b01590e3621c844886fb0e341be808c8be715942f946f18d9600d40408083064a09fc377c01106250bfe17f86e5853a242217fc2ff00061b9413589cf061e1ffc165816502f602341c18c410a0213fc2b9825106de280c20b83eb05fe1bbc25a85830fde251c3c888f30c3a25da377c58307a50c3e00185750cb213ec1b4830e8dd3003403f46e784d61b4e1c786d28dcb0bfc370c59d096a1b662c186d78b0e262236ac64b05910db65b2836d0d9d1b4e32c82c28d9f0e8420f84af895e029420c46cd831e0cb2364c00301191b063f5884500d62472359c4d709de13e22c9c381072602321e8c4ff19be31041e8430f872a023217fc555000606bc2c9830f04d61acc17f81bd000e00e40d384770d71194e2b984fa8b27000c13582ff1642001c01c826b035e1554185805f0d66164c0d345f98742194a2c9c01f042a224a266c1ab038506c62c98cc6813b0ae404e40c38362207a009c55501860ab41058003099a004c13389f3035e17e4129830f01dd194e29985630ffa194a25bc2b904d612da35ec5830fd51ace105802b0d66028c129445388a6224a35cc1af1aa1098e1cc80bb04c51ace302871687530ea433346ab82f60b2a350c20d053a30dc138819f18760d6434ec0a501a11a561068271142d1a1e2ed89d88cfb0aec33cc2a517e517860bc85e08bcf05d402541d3839210320c4c18903a5179610f85cd0c7e179c52644c58392119c6a183290c861b8468c434988ce17742ef85e50b8218fc24381e10692131233bc53315f9178613d82c8881b0ca41ce81270bc21032027c3d50a6610b4151804e8b27049c2c9402f9812)) (q (ReplayFast.packedGroup 6 0xba401982d700ba02a4046419f819a004c25e858303cd033619880e1019a0c4415d85e0819b160c00983eb0906034c0ee834d019a2d040c783df10a2067c438433183da0c4e26b85e884af107c12b41d1878a0742082c57702090c260c78348860f160c433417b82f611520d8c5830699027605a81b081232c4c61980910b2d0206136809c80e71b2c5ce821117ce02042ec8072819b203c41180cd1051077646689430f1a1fac360853f0aba197c30681dd0d06257a17dc2e709110b6e3dc806b10cd0a7e23684d909a60ce4267429387322b3213fc2a904da1a9a13bc3a10bb201b41e5422b8a4e08ac4fe427384d62eea0b0c42d001a032c0b040a58dd20292138c17508520aa436f4073884a11841ec807284df031c2ec40a582ea10a4052866e84d309b43474267855209ba114c559039507ee05d85051a9215720fcc39b0a1d07d60bd8660818f02ac06341e78ab22ce414940498092140c2f141dd816e16cc306814b02a204941ad8972837f107420a41a189ae13bc6c3419f8aba197c30685e30f9a241c3418764833325744b88995179e246a099c083001a04ca0cbc77d06521d8a0c9c2d9062613420c1c18313fd055e0fc8ce48287161c4884135826a22e42a388ce826b15242a5896080f7099c03d412b905a01ac482411388ba07b2084c4af157e036420a40bf817e2652076c82711fa01ac3ec40db890e33fc232899a81a30bdc2ec40cd8a7e178a064c211000102fe47681c9108502be16d8c2d031502a633a825f0d51024e0978423075a0cdc20c40679292065c46e405588f2050c09a40298d6a0724375401d8b0a1d7a00cc3bf022d004e00983f90026017c1388019003a17c401480550ed500a6009801d003209c44d9802906b1015617481c28053017c13880290459007600982a504e219f4634811d0595006615282710a6a006414f811705f6204a00cc2a504e214d433e8b0f022e135c11e81fb1a55004e152827100261aac4e7864d05960b0c1c785e901c233341fb816509fe204c2b984eb037e063405f8067015e015408980190bee0f7c63480b301521054049801d0f261d8c3b788310f150076064833508ce033441888d9003a1f2a066c7d91266237447e812b1259032642587f1132a25944a483071245024e17f858301260f4c593862f0c6e18243098d7d070e20a40e488de817f09c415282c300260e3c40980e1139e0aec1f586a080cf0fac076405587d6004a00ec61d1215004e138801300560d6433e4013854a09c40688b0f059609fc0be80cd07fe0a9413882cb01a209fc0be81570a6a045c066864d161e0ea405981a10332063400981090396068c3d788311aed004e1d480b304520344587864d054a09c4165827f02fa02fc06681570a6a045c1348567002606840c98055003a11ec227839703f61bfc393871d03ea1be202ac3a904520344587864d054a09c4165827f02fa02fc0ab8535022e09a42b385570342067c0c9818d0192164c0ee82730b1e015418484ff195a0c9427583d700a2036c03381cb034620e46bb832904ed019e06882a504e20b0c165827f02fa19341d4853502ae045c15c81650166160c03385ab021e03ae2c3878880cf06840cc86350c7e079c4b9884511de247426189968027067c0d085350026019c07583790dfe1c9c385871d0df20e6c0fa427f87260174409800704fd04d619889f081a30ea40cc82a504e20b2c16180d106da0aea068c2a504e20b2c1d48199026a08a40cf81930a6a19f41d885650a3e149c2fa80d083b335dc2c181d8876305f41d8805d04590f462c28986879b0c840e143cb990610521d5c5850f2109ce139863c875309c4152871713661a6a0d9c65d03660eac21a896886db0d6406281570bd90d062c2878c8677161c45143358fd225c4476861d12810cbe4ab83a9004906fe38b81be85fb235c2c288c685f708ec329424d9a1e0ae45e1824c85df0bbc5894273866a023209ac29f02b502f605e849b093a302a05ecbdd09322f82014c2a504e60cbc0c985a90452285c02080bd000e00a42038605011a04d461d42ef8d0210e2049c093129503b601580ed0d3a343a155c81110361e7440c861d0e7909de3688b2683ef25744b8843b1331065e0e4882681271e543f988f70c3a25ea03dc49103ee0bec21584e505de2f6c01e8009032e01ec0438093068230fa137c56315dd099e17d85d884af0e844268b6484a7087c283855c8457032c060846e841b05941a9420b973a1bc20f4c5630a71074629e848e820b15ac08241a38b3a35d20bbc477079904b612d867280430084096414184de0b0a089c20b07d103fe153845881f314fc1028c6d0ab90256271836480cf019c04a82ab0455025603386950129031e367833b01b20db204ac067012a154c186886b03aa0f2a04ac067012a156407083fe8087010c17e409580ce066429a868d04e230dc07c81e9038a12ac508840480cf11d40f680c70aaa082c0d7826704a600ac19780b3000e044c04a825713d21ae4326846300ce160c37d871f01fe1c02033c32f018e00ac13380070c9a06bc105855504a6044c12b809513d2019c25b85910d9e160c39486b70dda1bec35281410e19031e1e88277054a00a4063832f0346008c203820d06b205dc3a0813589e604d432984ff0aa20cd40e88412880f09dc152869a87a3) (q (ReplayFast.packedGroup 6 0x1e9c05a874280ef032c07082590196273c587805f002605bc03b87b710020fac069864d0bd22194155806b019101de12c80cb139e1b94587816f00ee20543e3818f062623d41f588dd0f360b9c32688d880ef096406589cf0dca2c3c02f801302de11f410380f90da60ac464283eb01a6050416885cd0b8e173c31a85db0c26276403380db01ce01dc046830f0d55036e4e780db05ce19341ef87cb0ec61a0c4824141939e2c3c119818d031e2c843d3884f108e209c32683df04f2119416284b9104103e618980cb80be05bc12c80cb01f22c3c1778013028218a43d780b91839050600986290f5e072c38d818f0c9a35dc17382170a1a0e7a091c58511f1032e58780ca81f70ae414e814081a30eac3c140cb8dca03e402f816f04b2028e06583db08fa0bbc38185930ae60aac27f80a3159605f2065c64d07b60e44154808d0596032c0d984450b260bbc27f8c8509d6048c0e58d770e3620e423380fb06520e745fe81c911c5032e216802104ee032c17580d11859039e00982ef1642001c279817701cd028e1858555029e06bc00981d50bea00940d380a303820ace19083c2855715d416540d183560f32065c0cb01a10a36293852b08a509c65e18214842f353410541d5835e1554006805b05ee224c0e0852b0fed028e10b80a303a9017e138800b08fa0964340805e810b063c042427184b211f410983f300260f9c16b864d05de164c02f8513051a1bbc27f424b961e1eba114c92705ce253202fc01300be0b5c26681a6842b107c0ee4213835e017c0e141e987a2267a0eec3a10795066e159809082df004c0cd83df03d207740b7819f042609842c180d309ea0d3432680911b160b6c000421383d207740b7819f1856160c27a87390ee21de40c782630dca081c3af41e98336078612c89ce83bb0fac0cdc013033507560d78b6c8337160c0b785590b0e18a4130878882df004c1fc816e832b01040d3416f8b060fcc0b7819f032a15642c38d6b0c521ebc63d850b107d06561f9816f033e0bfc2ac82590336084c0ca81cd0b0e18a43d78c7b107e23ac05d818f076e0c0c173846308ce245c02981ca83370fcc0b7819f0dca161c2ac86290f5e31ec41f895b11d6063c256416f82de0aa465d4195842a06ac328418783920c24144407796b607bc5a9404780ee066c02d82f70196011a0a7c01f042a06ac44941438cc213e2075c01301d607b400180f98b26204a075c0eb01f209644e7804881f303ac0a1858701f1050e5d4804881f32eb40ca40a584e2029463c40eb81d6012407c83d5015a0c8c4d340eb81d6012415480f909c6050c52684eb0b060d7429f8c8714d2198a0a1c0e101f103ae0248ba9019a309c189858303ba0d742ae80eb0ab2197c2e48d850f5d03e607c81430b0607741af822908820d720a1c0490bce005415d40f98626160c07c81dc80eb0a9c03a40a987d602a2024c64d009101d62748421066607a428a81870cc20df403a40f986be063c19640a98666136c1ed82f1071a053a024c0130152012407c84b503da03340a140f9815207540248091031a03e4102825d0496050c06685870d3e244a07cc0a900920cea054c33103aa0124048818d01f2078412c80a904ba0bbc18887bb1152201444c8085810a2c9a0f0c1d5009202440c682fb0b0622b207cc0cd03aa0124048818d03c202a412e8311114e2264232830307de03e20f0c1d5009202440c682fb114e14ec15541d5860e012602484b503aa07b406686d883ab0cc4024c5830092078412e81e703aa0d720f0c1e11b1906560ca885283c307540f340498b060784048804906560634196c5870ab20d74102824b0d3e262406681ca86570384048818d065a0cd40668d8b05f623544078b2700d618e458285d104f60caa19ac8d1040a1a7c189899c865b092c66d8207040a18e444f85d106220cae11380b50eb101262c181dd07d60fe402442ab8f4a336a0f0c58303c212d40f680cd0fdd078648c858305560cac12e82610e620fbc0f0432b9232160c048818d0f8a0bee102853f0746087a155c091031a0bec12e82610f7a078439882e707c612243df82ab0c6d0bee048818d06561f141028ce70d3e17343eb863505f50cae048818d0656078429f85870bc61f42195c7c5040a092c67385cd0c6a122417381a10fa90aae3098d6284a310ec195420b85ce0ed207cc7bb01762282054c25d04c21d42048c0a90906167404884b50b0607b405484d70d321b5a066c4d70d3102461058583019a02a42b4838b05ae1564563858701221e2412c826b016a03e41ae420b8b0602a406685590b0e2b1c41f820b05ae1e22105c18f04c202d415782270cbe17342ae86350cd507762c388888323004c6c640cd8ab2004c31480a983aa0fac054871701a60f7c3728b210322096406682ff071e0fec2f4820b1882071440986590ae6131c27b82cb04a200cc1b7816514060cb420b8b7706422dbc5bc8345055506460c881d58ffe15d42f4419187d602a413582ff0e2e120c06981910e662d8a0c8c0a90e2e064413582ff03aa034c5e986cd16c5075605482ff0e2e01220c8c26b019b138c3408569054e2eec35581910572165c0ea866107061f82024c58310e2219c3dc80490e9d02a60ee80a90ab603320eec0cd033f096417740a9833e0fec27984ef019a09640e281bd1946) (ReplayFast.packedGroup 6 0x1c415a85dd0bae34b2029c99f07a2042c029405584d62c4a029c6e511e21fb4029891f0026223c103806100ae171c2ed85cf0b6e015409389750ac60494391899f0b0a261c1ad83f9005d01863f68013111e02d4030878f133e16141f7898680af015c42386e511e2004c44782070066087c0c6818f0906264202bc2a700ae09a40f440578dca23c4009888f040e014c48f87ed00661e3c05a8cc70b8e173c2ed85b700aa0494093897502722514573896106b607a202ac2870275014e00980770ac21b944788033111e014c153805512ea015c4a280610965015602980770e4601d2029c6e511e2223c103807b132201dc3f6803300aa086c65e85c70bb6014c0e389c315c20a140928127056225d421083331772344c28f852b075e093a029c0770dca23c4019810d12ea0a4402981251412196c158826b137d043637288f1006632f42e38c5900ee136c3f681270cb604342698327081615fc4cf410d80661b9447887ed024e196c1588cbd0b9e16dc2e38c590ba2081c03b84db08c614a4086878f04da35844df8961032628241ce8bb308120f1c287410d8dca23c409380b5157a0c4c4c3407b818201de01986e511e2266c009810d111e048403b807b13221c8c278407b908e0724447821b1afa1ecc65e40778fda0434009888f00f613a415386e511e200cc5dd85691ab209b40f5818d02ca1e3c0348cbd016a01da090c99b024209cc423412189d6267c37288f1006607240908cbd0b8e15f43434121831e2efc4c8410d80f61b9439184e106fa048427e88f11336211c0e4899f0fda1c8c56584f70bee0dbc1ab810d0842109c4ba8137130e10dc5d841218e460df415887ed0dca23c40198cf30ad21f84046818d0bee0dbc086865b024104360928127021a25d203dc99b0dca23c40198723038e05044478145056232144ec837d0bba177c3f085cb0c7e13ac6638d7d0166018403d8990828b1b940a2899f0b0a261c0b58c84828b1b9466a826b058618b45dd856b0ae206220a0cc930e2d04ee0a3814b02ca01ac6ac88468243004c447410b84d6273a07cc73301d612c2073c5490a82235a01ec03d126d02be6318cc681470e7421d89f6810b0ad40dc4065989e0484116404b84fa0bba022c27d0a5e0a7426b823d13a1010640986b0807b039c0518039008a00440c0803d071e073c35984d707be019201ec18101ce028c020803d009602ba032c6f30649012e032808502b23384025408582e20212073c53109be039c4b38d0081cf02bc060c45d063a3332057c0c511f5028e0c08013034d01b60c7806c8143063c4f3407d831e081c2338125074a0a2420885dc80db004c42b4047808e06941674047868a0dda017c4f10011009647d81bc801b15cc2bb823c801309ac004800d005e0094006800904d62c3c01989cf008e0bfc0d88b62808f09ac01984b1168a07c45aa4025801a00241358025005f273c0694025835609ac2268b0f0066273c1bf86e7057205dc5aa8b6106f6181c2c5820103de075c0e68b4c801b0fac004cb0f07fe003402e826b0012039c046400984d60034587805d014200242998033004a093404681bd005e0aa432682cb07aa045c389803500da34041b98215008e0bfc60883ed0b061bda023c26b0146068a017c26b001a0174023808c804b09ac006805d01420024299805b035606dc07c82b9048a092467a808d02160aa40608321004a02bc19182df161e09ac019864d05961c4c03e827706e600bc17f81b3160635da085c05d011a09ac023cc33008d03e61358bc504d62f9416440a184d603e2004c53300b600240d580a1056503e63198d0c80130c84004400d84d6001c00640ef98321d0a006c26b001a070a050c51f0519003658783ff04d60034023c2ab0e0500360d5826b001a0bbc0ca81c4801b003415e8533049209140d582b904d6028433b842d01de011c26e85f5001214b4175847a81df06ac13581c50bf203e2050c2bd0a6630cc0be818b013202840e2832507720bac1de85ff030502860e28097973e0c92006c26b03862c3c1ff826b177609ac0dd800d012e06ac08581c4801b09ac077800d035607145dd81a6805f30045e98b0503be00ba019c013006500a60148726806702840198259042500ce09d81c102820fd409d85c5161e002c00d80330e3a069c0cd4141827607040a040a183aa05140d7855501422b6a0eac13b028a07062388234828b004c019813b0d0a1b1413081448277004c09d419d85ea08ac2454177836212c20a1c19d090504ee0cf814307f2050c0bb81e50ab200cc2c1813a82ef050c1ef814303ca1b9412c8143139e2c3c019888b12ba1fa44768207062617a432683fb132a02fc2b9857512361034355808d12e217dc1b785ea82df01ac00081619946362c0e240858b2602120a1c4f1028104ee09d888c82832c3c01981a282771e3413089988217069c5cf87f681f3069c5fb816081970d043c0408589ae050a03bcc4b0299018e3f880bb129101864a280bb0fd9017e02f8a6702062e0a02fc10102162952019c01302de01dc587806300be343c375868900661c9c34084670d8e000c23e85990d6a0c0c04280b301721a8c37f82a9044500ce01982a7027500ce009800300c2002c032801b08fa1ad40d3803280ef096402f80cb139e2c3c009816f00ee036e1f584b08193)))) (q (q (ReplayFast.packedGroup 6 0x35dc563818f00d602d400086cf064e204c1ba834f0bf6172c487812d01c60f0200cc06d1019005e326815907d60f6c1f883f301e2005c2c28103003208742008969036603d40e588d7073a1b942b084d711f219dc04e8ac6803314cc31481cb11ae0a9400c802a8207040c1f883eb0099040e2c2815907d60f6c1f8896903960b4c2b084d70cee2b1a00bc0f1080205641f583db07e225644c5839d0ac2135c08188c70026221c4ac81b3002e19dc05a87e482070fac1f8810300660fac1f884d70ac20f6c4ac839d080205640d986770dca1f9404e88e881e305641f583db07e203c448a895902ce05c44638013110e0ca44ac84bb0802263c0d984450a86028c12882070afa23a415c8755182d05c613a898e82cf0fac1f8846308ce2ba44c140f187b60fc42c2896907d60fc402684350b0a12ec0ac83eb07e20fcc10e80f10e5a35dc5638329179e05ac02786210c46266447c861b0c7e28b41038ad9038e1f2407a8569031a1792078c4350b0a05640b38159016a0fac1f880f11aee213c03585b1179d03c625d840107d60f6c1f8853309c60a9c0d48d77088a03c41948a350af105661f9815907e20fac60e416f844e089401982050ead05662c3815882d7137c0ce415987e60fac2c18788828f0bd408941458a4e163a09ac74f186a0fdc0a34131961e2df2087c1970f250426495848c820f007c09840bd817a1442036c06d119501662a183990d5d001607b8005009b004c314403580a2013401a805904b6097c081c013110d01660198787175a004c3a3403587e2014402c825b009a09642af854f0eea1e2429b868b0f061da41cc8103006a08e411b8109020e1e12084c20508d213b4440864f0ce218ec2c083c90941041e12c80330d160502081c2590066157c2a780f2806b0134028805904b60964019868b05de08b4326832106461d8401a8241102613fc1b784f680b3004c12c8051009a00cc3a3868b0abe153c43a80df05de08b432683210646218401a881309fe13dc079836f04810146026803300a2038c0818059118d040e01982610205016612c80330d1608b4291803301c60134009885304b21a2c11682ef0abe147428d851f00a20b2c5f28321085e2c5c45188c3020e01644fe807b064602e4418881311890166059832307e2204c02c807a8207004c42940e38b0a004c07180f4820300cc075821881eb00cc0f388d681c7004c07180510066233442c803304b21a2c177822d101e063c1f8864d064622d44568813017220c446a40e38026096466680e30abe147418e8b1681c700cc071858710ad038e028803304c2161446b40618cf62b42028c033009a1d4c2c28758809b00140f08051009a0fdc39b405187ee014402680050c921d8a028c19f009a001402883f70e8501461a1804d03c20964035801302c20fdc1f58048809b004c00280330ab22e12024c4b10e0900161ef801300920fdc12c800504b601341778800809b001402483f704b607840ac825903ae0fac25880d30c9a05bc4324005809200140f083f702b200cc45c8857016a014421280e3119601341a384e7115601ac039800101ea159403040f5868e033442b889d040e22ac46980c703a622fa071c4250066078412c819f09ce033432488d3115601cc233806b000202ac07183a102120a7429286ab08aa0b2a071c8ab11a6235c45c88bf067e10ec128832909d62c2c67684fe80a300cc02483f710ae07840ac88b904b222cc02888cb01c60bbc40640e38d06184431a806d01c6192445540e385ce333c131405183c2034c019804907ee215c0ac80b5000a013427380f51592165445540498026098401982e0800b004c0b58033000a09840f0804903ca2152002c01302d607841fb81590066014c09a8857117202d41f580d311660e64341860b0c2a19b430b85b9000a014407181030406081c080889c82070e641318589031a11a423288d31742232a080c29d006622e409a805311ae0a6414a89b1056203cc5a48171093e0f242c040e3816a00cc09280e3060a040458e405187ee014c0198135002605ac42b81e102b20fac06988b911660e64341860b0c2e18542dc80050b5a096424b8acd113a0a742c4820300a204945d3830480a30a74029849d02b2004c0198857016a22e412c82991362051402882cb02ca115c2e1810e800b004c0198857016a22e409a83cf020604040a6806903020b6418b831b062a091c00288aa8303293c191832116e62dac1a5858c82e32c7424e8b1082d70fdc019825f04b607840ac8259002621dc06f83eb10de12c406986831852185421985ad045a004c12f825b02b200cc12c8051021e059458984e719460004035835310c905660ac825b04be004c3db415980661f0c13080130f55051e2c28746828b0964019822c8023008c00881a680f732fc03d804b104901ee0eb824b00f60a740a280c50f5e09f46998c4f045a01945f2414580f61bf402287ae80f71ebc46d807b1276135c34c824b04fa050608d822c80f7092c458893f0f5e01ec09dc46909da02160e482090109039e29d80e6826f0dcc27b40318062284c4f2412189923212016c02d0b4a2792053c0a7083504364eb89d50af101ee699893880ef0bcc14f845c80eb047c069405383d2014c4678013111e0fac4a283f90f1e36641ef896080c30a7458c40578412) (q (ReplayFast.packedGroup 6 0x79400880e101dd00460f2878b002604d400887370c921d8c02e8793081e016a008c1e507d60044059878b02ea10a4324876300ba1e4c3b782e7004201a412a812500461df44c68c5b1a21008e0ba8429004201a412a878b0c921d8c3b782e7002600446aa80b300ba1e4c2338135025e1e5c00e820700b21ddc21e8a071aca1b8a010c0110c92004c6aa80430f161d8c3b782e7016605d409e844d00ba008c0108d0906d6035456f8a43004e05b2011c76300ba1df408783511319004602e87930f16119c0ba8429055219243b189ab02ba01a4092803500f20fac3b782e700221df4087805080230074324801100ba1e5c044843d140e1b8c6b2802301fd02263b78013026a081c3bb83990a861aea03cc2a9085205d40ae8125135601a4324876300ba1e4c2b28afb0efa043c02883d50edd01461738cb31a2100d6154842902ea0574092805d0f261e2c3248763002604d43a1818700a100460088089016600d404980791355024e009808902b212c201ac089031a004c09a80350c721744049801d197a09644e780da8127022400882a70026159404980950961024e2b280350c5e31643b180890166004402e8793085205d44d580e915f6078c092877d05ba34443b74089831a004c09a8649006a18e42e8816e806b07943c5805d0f2606340494011802200743a181e50f16113402e8793002600d409a4011802604d43a181e500ba1e4c3c580110112036a008c013026a07943728757040a004402e80cf0e861e2c0c6879302de0e7c2e682e30c6a0e24049c763172e016a044c44d002a007401ac035013501761898c1c80b70fac3b74051802a0072025ccbd0f66350a00dc4df03ca0a8c09780c5012611b4084803d003500e643287b700d62002017c31305c900960f2846d0b7a0b54218401f867a35941d681be8037180414c400d8b0e004c054809d031e03ac17f82af0cbe002e17f80330aba094c2818696800f03dc003829d0596002c0068ccd05de204c27f80c502fa2f9456581c3038a06b42538096801b0a74165809902fa0a2c2c9400b800e0a7416583f708be03dc00280070dca0a7418986ab139e079416182b105de192427f816107d6034c07c814f16c62d8404681ed09e60dbc1b88053045a2d7c5ae832101ce33f424e88ab01e22192003c00b000e135c00280f700a20034060881300360bbc3268161003e000c381401f8646070c0e2817f138606541f680c916c5006e17782ff180219340488d0102d5003600380cd0281002e003811b000e135c0608703027e0712003c2ef001a001c017801f0036002c14181a71641007e07b800d000e00bc1778025003e2c82017cccd063e218a00fc039035e15540d380f5003e0ab2012c04b000f00340e281c3000e0a0c22184fb0a02129425186d5000a26bc07b8cf50c96310c16580fd055202ac08283bb014d00360068041045a0bbc63a81c30356071426f81a7173e002c04687130b261bd2006c0f700b600340de831b0646140427f8c410ace2b5409b808919ea0aec0178557035609140a283d6801b001402882ef004a05c407b81b700b60bbc0c080bd0a02333427f86591882159c56a8011034e04dc00f81850112017402d864d05de003404682bb06e200bc31583df0c4e31e45f2836b02ad02f618c838109ee02f20c0c2cb0cb231cc312417180a607b4600816b83de2fd2028c68b161e08b4025c3230db5001607b82590066014412d800502d61134345822d064614044098ad500960aea012c2e90049012e025829d018a2f94627416b81ee00d2028c0f700a105a610f80a882cf32f401b40c385f20bb43078531061a11ac061832e829f034c001867f16c503260648800827708bc0e88968827301ec2c2877082570b4c6cc807a8083021c1c9804082471de42c2877480cb161403241078b8e31640cc4103802600ba07ac1a704d6053a078c2050c81038e2c28036803b038c1fb801d006d038e3ae85830ebd033e3268448818711dc06140a980ca02a2063c26b05dd01960258d8d110e019426b80c7161e09f411840659b1a221c03283fd006901960328883018f3634699888680cb12541728d8d110e1fec067886101c600dc06287b100d6031c44484ed053a09f4627816100ca30cc27b8b0681c70b946c688870ff62c3c429813b1111033e6c6888709c222240678b0f10a5033e17284ed08d2363444387fb0d86021401b852f13a20a7413e823c818f3634587888681533154443409d806603aa04dc18f08ce072465e85cd0b8e18fc2ed84c103fe276203ec207031e32f42e685c70c7e176c6a2857d125d01b626b853108da00f4133807680bf160c466403780fa226c02f801310b6168401b88e900da0ff43ad407d961e00dc474406d87e20f9403d87a311c1017e009885b006a09741fe88e8806f160c475402b82561f7200bc3eb07e2005c41c801307d60fc409c841f0d7e0fcc299802b006e068c26f897f05ea05ac4e8816904dd00de1f583f10056072c31481390e36107c1ed8037158e013c0ee807d024623a201bc02b07d60fc40ac83db07e6193431480b5027a04e438d818f04e2107c1d0803b1aee01ac00080ab018e095c292829d020e049404d80cf02961ff401b85b500be243a015c3f107d618a409c871b083e0e842b1815907e614cc26b85bd015219dc4e881a30076) (ReplayFast.packedGroup 6 0x16e2c1805b001a0d7a02dc0eb04d60bfc005865f0c622c9c0c68649139e024202ac413004500f65b280228077004c446401b803600f2004c0bf0346029407281a3043a0024008c3f900b100263f480e50012250405d801100b623b2004c03b0012008a01dc0e5043a025402c801111da1fa401080b5198e171c62c81a31332049c0b183d90afe05cc4ae400981ca087404a8059002223b43f48021016a331c2e385d30346081c4cc871d0ac60f644ae80770012232a008c1a307be0a742b2895d00761b9446581a3002207dc05e84d706ca10a44a087e918520c443c5403b81020084009888b007607dc14e85650346030c0cc86210b9601543f486e5025a232a02ac1a3010200844ae803b0aca0a744cc80c31236008c4ca805504ea232a040c08117521fa2040c081012b0fbc0d140818026222c01d81f7053a15944a080bb034605e404080cf0186232c08386688077068c008c09507de025420e809b074202fc326803b10861fa448d806b017e004c008888b0192000204ac0bf0fd2250404a88430c9a246c0358311004202fc3f480b7083a0f7c1c7895d0d0618542dc814d0296059409284611a1e10cc61488ca819f00143ff878a8193035c05fc0131aea2ea402a888b119600841f589411b3202961ef895c8023034c3f4899900220164059888b014a232c10286690b8e174c1ec895d01be01dc69681db11da0ac40b28af0814b034c2b1871d07b2002202ac0550852029404c80cf0ac202fc1358561006632144fc40a58ace0aa406180a50dca23b2052c17505020aa406482810e3a02941c786e3087e0232064cc97070902561508565012a25040d1809b08b6356415c88cb0aca068c06480db0136107401180dd01cb004c44540dd8fd21e2c05b825b18a1036e1fa81a2812b02540d140d78fd202d405d878b07de250206ac18f044d000e0018b42819f000c28b40c980062cba061c003025102f600181168157000c5c340a9800628a204fc00312cd026e00189d28133000c4e8407b800615e2032c12702c50166080805880c3000c1664059800a008201ac1e51b1a09741ae403181ba056a016ca2b0a3610ba011c02307ca008c1fb8013006a008c032802d006a00c42c288bc8063008c1f883fd006a026c10280310c0618640028af30baa0adc69640318a8a161403d877b01be0182016cb0f004700b401180e11071008e41c883500b223940018035004610a4009887d006225c404f807d0552026204fc1e10045027600185f280b3000c01180310be625c201ec46d0079008e011802d00b1016e69f8a0a80472c3c01140598046004c02c82a7107209a402d802080b320d4009887d004600cc372803511ca20e40f28971062601f44bc4023813a0164011809f005a25c441c8023117e08143ef89330176038441a818f044a17342e786350c260f74053c2e706aa082a04fc02d07d6008c41c409d805a008c01840598026008c016887c8087010c09a40518026010a011c3f107ee0ff41f2802300a200d404d858500b21dea011c0350026008a04dc585129d01662c280588133045c4bc403183ca20e2011c3f7004500b62c180348007000c2b681fc800731041c7839300060d9c2b780d68007026404e8c41005a000c51b402d8ada13ec18e8317072614bc299803106020f145bd809b013e28340168a0e813f027c0f9802d143d027e0f98a2280630c7418b80f70232047c01880038006164a018c56f0ae215b45198a2f13ba04341e480308137090c60689e08133310404d8c43022a0e3c62180990ae215bc299856d0a6a05f423f80aa813731040538c410ada027c27d809b146d027e04f8c410ada13ec04d89dc813f310404f83c90ada0c5c27d8a330137000c04d409f988202742b6809f01ee02a401985190157026c27d40a9862e0c7450e84d51435027e2978533060102764de809d134a3104297853301520c0407b8317063a26dc4da83c913ca17bc2d1809f1346047408f8c428153027462080a7862e2dea04ecc410ada0e4c27d89c10006278204dc571047501de2a182b518bd01560ba8054807b00f403b409789be1404191809709be21a427d8b0f19f609f40e1409789be0a6c13e81c302620712049c547052502260b380a880f30d7417e400b80160f7c2ac858705fe00cc2c18079107e00340d1871900161b94044855d0a7626244318d57120234040e581c9140a030a03cc00b0b0e0bfc019858307b601ec2ae809d0152024c0fd878904fe1f9a005c58705fe00cc2c1800b00f2256a005c09b00660bfc04b85830aba14f4223809d10f2002c0c68b20813b0994177409b80660bfc04b85830aba14f4417809b002621e204dc18f0015025e0f2858300f2257a049c0b90a0902262c180890026217a044c5830b0e00dc0f288ef05fe00cc2c1855d001614ec0c68b2111e501e629e855c80bb004c02dc26b000d00960128b18804f161c01340599b3222f2028c767115e1f3c0958928806b004c43f8051118200d44be83e507fa0fc46cd895280a3004c43f803512fa00cc07d83f107ca0ff4473893512a62b9c3bf4035806a004c43f4035806a016441b8051001a016c157865f01c9016e0f684b5034225da02cc58701c225ba028c03304ba2302021c27d000d00d64b9858703ca25ba013c0a90b4205a2011c5850151008660e80118026))) (q (ReplayFast.packedGroup 6 0xfdc189800d01c20084002806f06520794003800904d6119c0af8a2d0166022407d85c7014615ec62c8038805f0fdc3248017006a00840098077000e09ac067803f005e059415882b515e2035a013c06d00d6039a00bc0350119000e070801307ee0084002806f01b6009c00180dd062600340f28009031e210417383eb002d000e1fb8057001a158426d8427006a0fdc010800700060d4a02bc3f70026009c07080db0042001402b80630aca0a74061405780be01f40944035815a1924055826b07ee0084002806f03ca002401a8313001a019c0c7884100ae039c173806987d6031a02bc06f07ee079400480350042001403380d50b8e174c2e6863f015609ac3248313001a063c4208057078a03cc10280df1a5a0ac42f38069016a01f4624809080d3119c00983eb07f60e3c06984eb0a9a2c6a033c3f7015609ac0108005006a0c4c006805700de01b405b82050cd2171c2e9820f1a5a023c15885e702f62bc202bc03507ee07940048649015609ac0378057023203c4072803b040a0e7c1f582e701e9015e1fb81e50012119c01a8649015609ac21983df01e204140728205065227dc1f580f8809703c401d80a500e203ba01cc1e50012119c25d8013004200140258d4106c20f64033403587ee004c01a83df01d500d61fb8021002602ac13580cf0626003403b803503ca0024002803900ae027406b4039815609ac1e280f307ee008400980cf01be1924034843300de009c01c8c29019201cc000828f158502ce044822081570fdc0554087811e01ac048407f80ee02ec02f406f802601bc1f583f707f205da037c0b3135602342e2807f00de17dc1fd407f855202cc4d580e102ea10a40ae808d0596179c65580c300fe021c65481e5013a045c00483e1023902360ba842908c20e0c1ca85c5011902ae0038020814309f4116409981aa1a44050406983ca00241f580fc807f0fac05680391a7201dc0178035004e03242bf81e5001203f408f812702f22e74571402f871e02b4017812b084e11840bc8021007e01a4213846109c221ec190809908e602aa04cc42708c221ec19089a901860b04003403f815a00bc095842708c205e4010800502aa03dc0978ca3007e04c44d484e101860e2404c84fd058204840fa810117dd04c615e896b018504be0bc8021000a04bc15e82bf1392030a097c1790042001458089cb0582030a095c3eb007234e401a80270192049c07e812983ca0022093c11f02f211840898b570c2218542fe85b91b1e05242018ae30d962ef208fc04902ee034c3658211166d00be0568035004e05941068d3903ca00241c784610226109406480fd16ae18442fe8d8f065200ba08ec4010895008e20a80228237105c0114119887a008a08bc12f00450456211802282271074011410f874e008a086c5630045028e2a180a2800f004c003410b812a031c15a80808113081c102808882130794083c09d0011012e07580ef0076063c025400b8b0a002a056c68109c602b460283810119002e005893c8013002c0044039801600e2076c00b01d900860058020820b002c09d401980160062015c00b00550126005804880a7002c0294029801600a2080c00b0fa503fe005822881fb002c61e40678016019a07dc00b0f9103e6005815281ef002c36340f5801624b2078c00b117103be00588e281d7002c43b40e9801623f2073c00b11550396005890481bb002c3e540db80161e9a06bc00b10b9033e00588568193002c43740c7801622ca05fc00b104d02f6005883c816f002c42740b58016249a052c00b12d1026e005898e812b002c4a6409180162362047c00b10290226005889c8103002c46e40778016225a036c00b1019018e00587c680bf002c3fa403b801620b201ac00b1001009e00587b6802f002c3ec400d8016003400b80e1131500965928668802304b405a8b24801b072c1f5800b001a23d4425801305ca0094004818f004e072c0088cbd0b9e184c2e686351292018c05386491245004601280130022072a013c1cb001a273c65485e6801b004c00640258016005c0f2898a801b002c00b898b004a1fc40f2800c804b002c00b898b0dca234c172829d0aca212c0f283110186002402c80211246063c69080b50b9a173c31a8613014e0fac4a44017801616144d040158016005a006c0150011002e006800b053a159401d81e5199a2efc26f804f0702023c36e802509ed00360068559006a068a005c027006a0034005859c806b0fac01d402780760fac01383db0075009e01a84a90076017c0a3855d0cbe1724241818d0026009a01dc03b0286020201dc55901121ebc04080770906063401d82050a7e022401a8caf0ba2160c2c386650aba07b4089806d05c61c3c3f3407781020224048800b8016197c2e48013006a161c3728077090502461ae808983ca02060068c2f00be02041ef83f90b0600ec006878d119a2ebc4af40818102042c02f408180be00ec01a8081066207ea040c00d0d7900ee006803b032101de0c6808880bf156400681a28077079401d4035802600d412e805f03ca363202fc03504ba003401dc583007500d6019800d00be00cc01a405b863a218a006c0eb018e160c02d80eb0016197c17f8033002601dc00682af005d01de00980eb04d6001c372800b0cbe17240198803102e1d1465e818d0c3d) (q (ReplayFast.packedGroup 5 0x8400584bd019a0034233808909f600a4275809b017a021401b4029801600ec00980ad00920024023803f031a12ec23384fb09d600e411285850051013634d800b8076012400380210012011c01f818d0dca0c4403c82050c9a076400587ae809303040244039801a173431f84c100720d8a024cbbf199a0da402d84f6808f001c011403f80260044314403d85c6124a01dc00705ae008201cc0fb0392038a012ccbd004a089a00bc2a9002d006600c80ad018900d610e801f00170874005802f85ce08945b885cf0c26029a015c21d0017002c014400384f6000a014c07f0129007e314818f003d006e23480528033006426c801a804f0b9c004402580c602ec040401b815a0a2c00d801880472ea40104019820e0184083804f00262ea402c8021015a041c06280230012135c0668019009a014c01282e703b1009605c80988047042400fc0ad06c5006e00d80a88033027c3d74017822a01ea008c3f9000701bc00983f70042001401a80e1002e000c189800d0c9200bc01182b100ba00a4089802b15e20594008801f024a009400c4011804e00440458125023500ae1fb802101c20c4c017802300ba0034002806f0166171c2e785db0c260fac0858ad107be012a014c06f07ee038400b80030c9200840028313001a00bc01180290166173c30985c70bb61744044815102160f64082804b073a143c233812880530ac4578816500320ac4037866900221734092863f052e071c0f2800908ce35f46a0857d0169008e017864907ee005c00180e10042001403780230076017401485cd0b8e173c31f85d30b6e00e45788165029a009c1028d2d00560f6462880ec80770fdc010805d004600bc1fb83130c92003400b80030026038401a8021000a01bc0f28009003219a410285cd0b8e18fc2e98d2d07d6034c5b4803d031e0f7c01d403d83ca0024226884101fe15ec1c7815f008e2d9a00cc1e50012039c00c840f00d1008e01783f70626192400680170006038401080230dca00f41f5811307ee0c4c00680350042004c003808b057e0154230810f060100f6002806f0052171c2e885d3007a02d407382050a8a34b40f280e500120f6423381f901d100f62e6863f06520794004815f09d60fea014c12d044e079400c4023805e0fdc010800500de008c01c80070c8609ac2e580b2804700bc3248313002e000c00980e107ee00d403781130046021c00f813301b2000200fc113007a046c024801f04221182011c10d001a00840028cc7040e058c05785c7024a00a40e485db007a008c05f810f0f46040c0254039805e192400b800307ee0084002806f007201940484039805e) (ReplayFast.packedGroup 4 0x104fa00041fe80110012000c0208005064619640be8c4e8007000434582a907ee2c341fe8b0f0016157c17785210062000c0038123001e004c00680d08027005409c400f8002025c065400d800200346b184650c16024c00e80450189000e0068015001e241c3b288ad000623fa007c0070b0a1d82006c00100260ff4021400b805a0002004cd33000100160008b0f0009001e0288000800b000469980a08007152c06f8205000a02e457985a70baa0444518823e8003005400187af0016001c00080b90045001e00980030c52001c1358003006e000c00080190112001c12c80130f5e09ec01087a30166171c2ed80ad0b9e184c007800d0096005c0048483177e06d427580b1003600e200bc01f005d003e000856109ae318400b4001800e004c03a80008017004c0018628800319340128029002602b400187af0c520764005800f00020a746c582c7057201e41028483006a0022007c003015a0d8c3d781d90016000436580831b16003c0e683b3007a009a014c0ad00060844012800b0001009600180130c52000c015400b86c62b1c03581d88007000c003c00700420fe4005803b008e0124004803f031a00a40198025005617342e787af0c6a184c05380378c9a0762014c079005215d4026402980920024056803f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22606 : (runProg 6 (evenMask 217) (s22606,get4 s22606 0) p22606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h8 h23 h64 h79 h84 h96 h100 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),Z6476,(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56)⟩,⟨Z2295,(R (R Z7695 u88 88) u116 116),Z2295,Z2295⟩,Z3679⟩,⟨⟨Z297,Z5397,Z297,Z297⟩,⟨Z1447,Z6823,Z1447,Z1447⟩,Z2576,Z4020⟩,⟨⟨Z552,Z5718,Z552,Z552⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6992,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R Z4588 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5839,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z7185,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R Z3237 u61 61),Z4883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6572,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u126 Z2382 126),Z3737⟩,⟨⟨(R u1 Z398 1),Z5454,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),Z6886,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2639,Z4108⟩,⟨⟨(R u108 Z590 108),(R Z5746 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7055,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u121 Z2957 121),Z4696⟩,⟨⟨(R u84 Z905 84),(R Z5871 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2115 121),(R Z7296 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425,Z4928⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5299,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1372,(R Z6720 u88 88),Z1372,Z1372⟩,Z2438,Z3801⟩,⟨⟨Z473,(R Z5487 u127 127),Z473,Z473⟩,⟨(R u96 Z1644 96),Z6907,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2741 u54 54) u61 61),Z4284⟩,⟨⟨Z654,Z5777,Z654,Z654⟩,⟨Z1923,(R Z7093 u116 116),Z1923,Z1923⟩,(R u57 Z3029 57),Z4780⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6022 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z2177 108),Z7502,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3531,Z4959⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5366,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1410,Z6766,Z1410,Z1410⟩,(R Z2504 u128 128),Z3861⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5552,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u65 Z1704 65),Z6940,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u120 Z2812 120) 126),Z4388⟩,⟨⟨Z703,Z5809,Z703,Z703⟩,⟨Z1976,Z7132,Z1976,Z1976⟩,(R u126 (R u121 Z3155 121) 126),Z4852⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6248,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2274 108),Z7596,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3595,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1248 57),(R Z6496 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7752 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R u71 Z326 71),(R Z5402 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6850,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2586 u54 54) u58 58),Z4044⟩,⟨⟨Z560,Z5725,Z560,Z560⟩,⟨(R u100 Z1793 100),Z7001,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z2945 57),Z4624⟩,⟨⟨(R u65 Z854 65),(R Z5846 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u120 Z2070 120),Z7212,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3319,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5276 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1322,Z6592,Z1322,Z1322⟩,(R u126 Z2390 126),Z3756⟩,⟨⟨(R u65 Z422 65),Z5460,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6890 u88 88),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R Z2660 u116 116),Z4196⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5753,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1879,Z7062,Z1879,Z1879⟩,(R u121 Z2962 121),(R Z4720 u127 127)⟩,⟨⟨Z917,Z5976,Z917,Z917⟩,⟨(R u121 Z2123 121),Z7320,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3434,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5306 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1385,Z6731,Z1385,Z1385⟩,(R (R Z2452 u79 79) u127 127),Z3809⟩,⟨⟨Z483,(R Z5493 u127 127),Z483,Z483⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z6917,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,Z2761,(R Z4312 u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5784,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1931,(R Z7105 u116 116),Z1931,Z1931⟩,(R u57 Z3033 57),Z4793⟩,⟨⟨Z1032,Z6064,Z1032,Z1032⟩,⟨Z2207,Z7511,Z2207,Z2207⟩,Z3564,Z5005⟩⟩,⟨⟨⟨Z247,Z5375,Z247,Z247⟩,⟨Z1423,Z6783,Z1423,Z1423⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨Z529,Z5570,Z529,Z529⟩,⟨(R Z1735 u36 36),Z6953,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u126 Z2818 126),Z4408⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),(R Z5816 u127 127),(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨(R u71 Z2013 71),Z7142,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3198 126),Z4861⟩,⟨⟨(R Z1125 u88 88),Z6368,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2278 108),(R Z7634 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3642,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1271 121),(R Z6508 u88 88),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,(R Z7766 u116 116),Z2339,Z2339⟩,Z3712⟩,⟨⟨(R u71 Z362 71),(R Z5411 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z6858,Z1487,Z1487⟩,Z2611,Z4064⟩,⟨⟨(R Z569 u44 44),Z5733,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1808,Z7040,Z1808,Z1808⟩,(R u121 Z2949 121),Z4660⟩,⟨⟨(R u84 Z891 84),Z5855,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z2074 100),(R Z7255 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3337,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5285,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1340,Z6636,Z1340,Z1340⟩,Z2396,Z3776⟩,⟨⟨(R u65 Z431 65),Z5466,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,(R Z2664 u116 116),Z4224⟩,⟨⟨Z644,Z5761,Z644,Z644⟩,⟨Z1903,(R Z7071 u88 88),Z1903,Z1903⟩,(R u126 (R u121 Z2996 121) 126),Z4736⟩,⟨⟨Z958,Z5992,Z958,Z958⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7340,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3451,Z4945⟩⟩,⟨⟨⟨Z141,Z5318,Z141,Z141⟩,⟨Z1390,Z6748,Z1390,Z1390⟩,(R u64 Z2474 64),Z3835⟩,⟨⟨Z488,(R Z5502 u127 127),Z488,Z488⟩,⟨(R u1 Z1672 1),(R Z6921 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2769,Z4344⟩,⟨⟨Z680,Z5794,Z680,Z680⟩,⟨(R (R Z1949 u46 46) u54 54),Z7110,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3048 121),Z4802⟩,⟨⟨(R Z1073 u87 87),Z6122,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u108 Z2220 108),(R (R Z7520 u88 88) u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3570,Z5014⟩⟩,⟨⟨⟨Z287,(R Z5381 u127 127),Z287,Z287⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6806,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u121 Z2542 121),Z3883⟩,⟨⟨Z543,Z5579,Z543,Z543⟩,⟨(R u100 Z1749 100),Z6972,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u120 Z2854 120),Z4528⟩,⟨⟨(R u96 Z798 96),Z5826,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u71 Z2022 71),Z7151,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3206 126),(R Z4867 u127 127)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z6416,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7645,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3649,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),(R (R Z6528 u88 88) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2346,Z7822,Z2346,Z2346⟩,Z3718⟩,⟨⟨(R u71 Z369 71),Z5420,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1498,Z6869,Z1498,Z1498⟩,Z2619,Z4088⟩,⟨⟨(R u108 Z582 108),Z5738,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1851 100),Z7047,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2953 121),(R Z4672 u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z5862 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2086 57),Z7278,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353,Z4921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1349,Z6713,Z1349,Z1349⟩,Z2407,Z3783⟩,⟨⟨Z456,Z5479,Z456,Z456⟩,⟨(R u96 Z1580 96),(R Z6899 u116 116),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z4256⟩,⟨⟨Z650,Z5769,Z650,Z650⟩,⟨Z1919,Z7076,Z1919,Z1919⟩,(R u57 Z3019 57),(R Z4750 u127 127)⟩,⟨⟨(R u84 Z1004 84),Z6004,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z2164 108),Z7359,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3458,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R Z5326 u127 127),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1394,Z6754,Z1394,Z1394⟩,Z2489,Z3841⟩,⟨⟨Z492,Z5540,Z492,Z492⟩,⟨(R u65 Z1698 65),Z6932,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2803 126),Z4364⟩,⟨⟨Z699,Z5800,Z699,Z699⟩,⟨Z1972,(R Z7120 u88 88),Z1972,Z1972⟩,Z3071,(R Z4812 u127 127)⟩,⟨⟨Z1077,Z6188,Z1077,Z1077⟩,⟨(R u108 Z2269 108),Z7572,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3585,Z5019⟩⟩,⟨⟨⟨Z293,(R Z5389 u127 127),Z293,Z293⟩,⟨Z1436,Z6815,Z1436,Z1436⟩,(R u121 Z2550 121),Z3992⟩,⟨⟨Z547,(R Z5586 u127 127),Z547,Z547⟩,⟨(R u100 Z1754 100),(R Z6980 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),Z4548⟩,⟨⟨(R u96 Z803 96),Z5833,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56),(R Z7165 u116 116),(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56)⟩,(R (R u126 Z3210 126) u128 128),(R Z4875 u127 127)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),Z6456,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7660,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3671,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5207 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,Z6484,Z1235,Z1235⟩,⟨Z2310,Z7738,Z2310,Z2310⟩,Z3690⟩,⟨⟨Z298,Z5398,Z298,Z298⟩,⟨Z1461,Z6826,Z1461,Z1461⟩,(R (R Z2581 u54 54) u58 58),Z4024⟩,⟨⟨Z554,Z5719,Z554,Z554⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6998,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u57 Z2939 57),Z4596⟩,⟨⟨(R u65 Z845 65),Z5841,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z2064 120),Z7188,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u64 (R u62 Z3265 62) 64),Z4884⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5267 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1312 u58 58),Z6574,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u126 Z2384 126),Z3738⟩,⟨⟨(R u65 Z415 65),Z5457,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),Z6887,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2652,Z4116⟩,⟨⟨(R u108 Z591 108),Z5748,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7056,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u121 Z2958 121),Z4704⟩,⟨⟨(R u84 Z906 84),Z5958,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2117 121),Z7298,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427,Z4930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5301,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1373,Z6723,Z1373,Z1373⟩,(R Z2449 u79 79),Z3805⟩,⟨⟨Z478,Z5488,Z478,Z478⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6909,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R (R Z2743 u54 54) u61 61),Z4288⟩,⟨⟨Z657,(R Z5778 u127 127),Z657,Z657⟩,⟨Z1924,Z7095,Z1924,Z1924⟩,(R u57 Z3030 57),Z4782⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z6024 u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2187,Z7503,Z2187,Z2187⟩,Z3534,Z4964⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5368,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6767,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,Z2507,Z3862⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5557,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1712,Z6943,Z1712,Z1712⟩,(R u126 (R u120 Z2813 120) 126),Z4392⟩,⟨⟨Z704,(R Z5810 u127 127),Z704,Z704⟩,⟨(R u71 Z2007 71),(R Z7135 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z3156 121) 126),Z4857⟩,⟨⟨Z1121,(R Z6252 u88 88),Z1121,Z1121⟩,⟨(R u108 Z2275 108),Z7602,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3613,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1265 121),(R Z6500 u88 88),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7753,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u71 Z329 71),Z5406,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1474,Z6855,Z1474,Z1474⟩,(R Z2607 u116 116),(R Z4048 u127 127)⟩,⟨⟨Z563,Z5730,Z563,Z563⟩,⟨(R u100 Z1794 100),Z7024,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2946 57),Z4644⟩,⟨⟨(R u65 Z856 65),Z5848,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2071,Z7232,Z2071,Z2071⟩,Z3326,Z4892⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5278,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1336,(R Z6596 u116 116),Z1336,Z1336⟩,(R u126 Z2391 126),Z3760⟩,⟨⟨(R u65 Z424 65),Z5462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1544 126),Z6891,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2661 u116 116),Z4200⟩,⟨⟨Z631,Z5754,Z631,Z631⟩,⟨(R (R Z1893 u5 5) u39 39),Z7063,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z2963 121),(R Z4730 u127 127)⟩,⟨⟨(R u84 Z945 84),Z5980,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2125 121),Z7329,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3436,Z4937⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5308,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1387,Z6733,Z1387,Z1387⟩,(R (R Z2453 u79 79) u127 127),Z3823⟩,⟨⟨Z484,Z5497,Z484,Z484⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6918,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,Z2764,Z4316⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5785 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1937,(R Z7107 u88 88),Z1937,Z1937⟩,(R u57 Z3034 57),Z4794⟩,⟨⟨Z1054,Z6068,Z1054,Z1054⟩,⟨(R Z2210 u44 44),(R Z7512 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3566,Z5010⟩⟩,⟨⟨⟨Z267,Z5376,Z267,Z267⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6794,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u121 Z2535 121),Z3875⟩,⟨⟨Z535,(R Z5571 u127 127),Z535,Z535⟩,⟨(R u100 Z1740 100),Z6956,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2825,Z4416⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),Z5817,(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨(R u71 Z2016 71),Z7145,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3199 126),Z4862⟩,⟨⟨(R Z1126 u88 88),Z6390,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7637 u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3644,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5227,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1274 121),(R Z6512 u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2342,Z7767,Z2342,Z2342⟩,Z3713⟩,⟨⟨(R u71 Z364 71),Z5413,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1495,Z6863,Z1495,Z1495⟩,(R Z2612 u116 116),Z4068⟩,⟨⟨Z573,Z5734,Z573,Z573⟩,⟨Z1817,Z7041,Z1817,Z1817⟩,(R u121 Z2950 121),Z4666⟩,⟨⟨(R u84 Z892 84),(R Z5856 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7262,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3341,Z4899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R Z6646 u116 116),Z1341,Z1341⟩,Z2401,Z3778⟩,⟨⟨Z440,Z5471,Z440,Z440⟩,⟨(R u23 Z1564 23),Z6895,(R u23 Z1564 23),(R u23 Z1564 23)⟩,Z2665,Z4228⟩,⟨⟨(R Z646 u79 79),Z5766,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1905,Z7072,Z1905,Z1905⟩,(R u126 (R u121 Z2997 121) 126),Z4745⟩,⟨⟨(R Z969 u87 87),Z5996,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7355,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3452,Z4946⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z5320,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1391,Z6749,Z1391,Z1391⟩,(R (R Z2476 u44 44) u46 46),Z3837⟩,⟨⟨Z489,Z5504,Z489,Z489⟩,⟨(R u65 Z1692 65),Z6922,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2770,Z4348⟩,⟨⟨Z682,(R Z5795 u127 127),Z682,Z682⟩,⟨Z1951,(R Z7116 u116 116),Z1951,Z1951⟩,(R u121 Z3058 121),Z4806⟩,⟨⟨Z1074,Z6138,Z1074,Z1074⟩,⟨(R u108 Z2222 108),(R Z7529 u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3572,Z5015⟩⟩,⟨⟨⟨Z288,Z5382,Z288,Z288⟩,⟨(R u96 Z1432 96),Z6809,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u121 Z2544 121),Z3976⟩,⟨⟨(R Z544 u79 79),(R Z5580 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u100 Z1750 100),Z6973,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u120 Z2857 120),Z4532⟩,⟨⟨Z799,(R Z5827 u127 127),Z799,Z799⟩,⟨(R u71 Z2023 71),Z7153,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126),Z4868⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),Z6432,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z7646,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3651,(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5260,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1280 121),Z6538,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2347,Z3719⟩,⟨⟨(R Z386 u88 88),Z5424,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1499,Z6871,Z1499,Z1499⟩,Z2620,Z4092⟩,⟨⟨Z583,Z5741,Z583,Z583⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7048,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u121 Z2954 121),Z4686⟩,⟨⟨(R u84 Z902 84),Z5864,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2089 57),Z7280,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359,Z4922⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5294,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,Z6714,Z1358,Z1358⟩,Z2413,Z3789⟩,⟨⟨Z459,(R Z5480 u127 127),Z459,Z459⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6900,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,Z2719,Z4260⟩,⟨⟨(R Z651 u79 79),Z5770,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1920,Z7077,Z1920,Z1920⟩,(R u57 Z3020 57),Z4768⟩,⟨⟨(R u84 Z1010 84),Z6008,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z2166 108),Z7403,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3471,Z4955⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5333,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1397,Z6756,Z1397,Z1397⟩,(R u108 Z2493 108),Z3854⟩,⟨⟨Z493,Z5544,Z493,Z493⟩,⟨(R u65 Z1700 65),Z6934,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2806 126),(R Z4368 u127 127)⟩,⟨⟨Z700,(R Z5801 u127 127),Z700,Z700⟩,⟨Z1973,(R (R Z7126 u88 88) u116 116),Z1973,Z1973⟩,(R u64 Z3089 64),Z4819⟩,⟨⟨Z1079,(R Z6192 u88 88),Z1079,Z1079⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7582 u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3589,(R Z5020 u127 127)⟩⟩,⟨⟨⟨Z294,Z5390,Z294,Z294⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6817,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,Z2556,Z3996⟩,⟨⟨Z548,Z5710,Z548,Z548⟩,⟨Z1755,(R Z6983 u88 88),Z1755,Z1755⟩,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R Z4552 u127 127)⟩,⟨⟨(R u96 Z804 96),(R Z5834 u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u39 39) u56 56),Z7174,(R (R (R (R Z2055 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2055 u8 8) u36 36) u39 39) u56 56)⟩,(R u64 Z3219 64),Z4876⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),Z6460,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 Z2287 108),Z7667,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3674,Z5201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1239 57),(R Z6488 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z7745,Z2313,Z2313⟩,Z3692⟩,⟨⟨(R u71 Z318 71),Z5399,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6841,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2582 u54 54) u58 58),Z4028⟩,⟨⟨Z557,Z5723,Z557,Z557⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z6999 u116 116),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,(R u57 Z2940 57),Z4616⟩,⟨⟨(R u65 Z847 65),(R Z5842 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z2067 100),Z7190,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u64 (R u62 Z3267 62) 64),Z4885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5270,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6580,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2386 126),Z3739⟩,⟨⟨(R u65 Z418 65),Z5458,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6888,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,Z2657,(R Z4120 u127 127)⟩,⟨⟨Z599,(R Z5749 u127 127),Z599,Z599⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7057 u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u121 Z2960 121),(R Z4708 u127 127)⟩,⟨⟨Z909,Z5962,Z909,Z909⟩,⟨(R u121 Z2119 121),Z7308,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430,Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5302 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1378,Z6725,Z1378,Z1378⟩,(R (R Z2450 u79 79) u127 127),Z3806⟩,⟨⟨Z479,Z5490,Z479,Z479⟩,⟨(R (R u96 Z1655 96) u128 128),Z6911,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R (R Z2744 u54 54) u61 61),Z4292⟩,⟨⟨Z663,Z5781,Z663,Z663⟩,⟨Z1925,Z7097,Z1925,Z1925⟩,(R u57 Z3031 57),(R Z4783 u127 127)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z6030,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z2189,Z7506,Z2189,Z2189⟩,Z3550,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5371,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1421 96),Z6772,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5564,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1717,Z6949,Z1717,Z1717⟩,(R u126 Z2815 126),Z4396⟩,⟨⟨Z758,Z5812,Z758,Z758⟩,⟨(R u71 Z2010 71),Z7137,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4858 u127 127)⟩,⟨⟨(R Z1123 u88 88),Z6260,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7612,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3620,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1268 121),(R Z6502 u88 88),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7756,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5407 u127 127),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1484,Z6856,Z1484,Z1484⟩,(R Z2608 u116 116),Z4056⟩,⟨⟨Z567,(R Z5731 u127 127),Z567,Z567⟩,⟨(R u100 Z1799 100),Z7037,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2947 57),(R Z4648 u127 127)⟩,⟨⟨Z864,(R Z5849 u127 127),Z864,Z864⟩,⟨(R u120 Z2072 120),Z7235,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3331,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5283,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1337,Z6600,Z1337,Z1337⟩,(R u126 Z2393 126),Z3763⟩,⟨⟨(R u65 Z428 65),(R Z5463 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1545 126),Z6892,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2662 u116 116),Z4216⟩,⟨⟨Z632,Z5759,Z632,Z632⟩,⟨(R (R Z1897 u5 5) u39 39),Z7069,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u121 Z2964 121),(R Z4732 u127 127)⟩,⟨⟨(R u84 Z947 84),Z5984,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2126 121),(R Z7332 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3439,Z4941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5309 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1388,Z6738,Z1388,Z1388⟩,Z2454,Z3830⟩,⟨⟨Z485,(R Z5498 u127 127),Z485,Z485⟩,⟨(R u1 Z1663 1),Z6919,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2766,Z4328⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5788 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7108,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3046 121),Z4797⟩,⟨⟨(R Z1070 u87 87),Z6078,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2212 u44 44),(R Z7513 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3568,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5377,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u96 Z1426 96),(R Z6795 u88 88),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u121 Z2538 121),Z3880⟩,⟨⟨(R Z540 u79 79),Z5575,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u100 Z1741 100),(R Z6957 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2836,(R Z4420 u127 127)⟩,⟨⟨(R (R Z784 u8 8) u32 32),Z5821,(R (R Z784 u8 8) u32 32),(R (R Z784 u8 8) u32 32)⟩,⟨(R u71 Z2018 71),Z7149,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126),Z4863⟩,⟨⟨(R Z1128 u88 88),Z6404,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u108 Z2280 108),(R (R Z7641 u88 88) u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3645,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5233,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1276 121),(R Z6516 u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2344,(R Z7768 u116 116),Z2344,Z2344⟩,Z3715⟩,⟨⟨(R u71 Z365 71),(R Z5414 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1496,Z6866,Z1496,Z1496⟩,Z2613,Z4080⟩,⟨⟨(R u108 Z579 108),Z5736,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7043,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u121 Z2951 121),Z4668⟩,⟨⟨(R u84 Z894 84),Z5858,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u120 Z2076 120),Z7266,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3351,(R Z4900 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1346,Z6664,Z1346,Z1346⟩,Z2402,Z3780⟩,⟨⟨Z452,(R Z5472 u127 127),Z452,Z452⟩,⟨Z1566,Z6896,Z1566,Z1566⟩,Z2668,Z4248⟩,⟨⟨(R Z647 u79 79),(R Z5767 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1908,Z7073,Z1908,Z1908⟩,(R u126 (R u121 Z2998 121) 126),Z4746⟩,⟨⟨(R u84 Z998 84),Z5998,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7356,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3454,Z4947⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),Z5321,(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨Z1392,Z6750,Z1392,Z1392⟩,(R u108 Z2485 108),Z3839⟩,⟨⟨Z490,(R Z5505 u127 127),Z490,Z490⟩,⟨(R u65 Z1694 65),Z6923,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2771,Z4352⟩,⟨⟨Z689,Z5796,Z689,Z689⟩,⟨Z1957,(R Z7118 u88 88),Z1957,Z1957⟩,(R u121 Z3059 121),Z4807⟩,⟨⟨(R Z1075 u87 87),(R Z6162 u116 116),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2224 108),Z7541,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3574,Z5016⟩⟩,⟨⟨⟨Z289,Z5383,Z289,Z289⟩,⟨(R u96 Z1433 96),Z6811,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u121 Z2547 121),Z3984⟩,⟨⟨(R Z545 u79 79),Z5582,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u100 Z1752 100),Z6976,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2863,Z4536⟩,⟨⟨(R u96 Z800 96),Z5830,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z2030,Z7160,Z2030,Z2030⟩,(R u126 Z3208 126),Z4869⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),Z6448,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 Z2284 108),(R Z7650 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3663,(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5261,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,Z6542,Z1288,Z1288⟩,(R u126 Z2377 126),Z3733⟩,⟨⟨Z387,Z5429,Z387,Z387⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6884,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z2623,Z4096⟩,⟨⟨(R u108 Z585 108),(R Z5742 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7051 u116 116),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u121 Z2955 121),Z4688⟩,⟨⟨(R u84 Z903 84),(R Z5865 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2095 57),Z7293,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373,Z4926⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5296,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1363,Z6717,Z1363,Z1363⟩,Z2428,Z3797⟩,⟨⟨Z469,Z5481,Z469,Z469⟩,⟨(R u96 Z1635 96),Z6901,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2735,Z4272⟩,⟨⟨Z652,Z5772,Z652,Z652⟩,⟨Z1921,Z7083,Z1921,Z1921⟩,(R u57 Z3021 57),Z4773⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z6018,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u108 Z2173 108),Z7465,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3472,Z4956⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5338,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1398,Z6758,Z1398,Z1398⟩,Z2495,Z3858⟩,⟨⟨Z496,Z5549,Z496,Z496⟩,⟨(R u65 Z1701 65),Z6937,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2807 126),Z4380⟩,⟨⟨Z701,Z5805,Z701,Z701⟩,⟨Z1974,Z7130,Z1974,Z1974⟩,(R (R Z3095 u44 44) u58 58),Z4824⟩,⟨⟨Z1082,(R Z6226 u116 116),Z1082,Z1082⟩,⟨(R u108 Z2271 108),Z7590,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3593,Z5027⟩⟩,⟨⟨⟨Z295,Z5395,Z295,Z295⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z6818 u88 88),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,Z2560,Z4008⟩,⟨⟨Z549,Z5715,Z549,Z549⟩,⟨Z1763,(R Z6989 u88 88),Z1763,Z1763⟩,(R (R u120 (R Z2928 u88 88) 120) u128 128),Z4564⟩,⟨⟨(R Z806 u79 79),(R Z5837 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u120 Z2059 120),Z7176,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 Z3220 64),Z4881⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),Z6468,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7675,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3675,Z5202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5213,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u57 Z1242 57),Z6492,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7746 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3694⟩,⟨⟨(R u71 Z322 71),Z5401,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6849,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2585 u54 54) u58 58),Z4036⟩,⟨⟨Z558,(R Z5724 u127 127),Z558,Z558⟩,⟨(R (R Z1791 u3 3) u39 39),Z7000,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u57 Z2941 57),(R Z4620 u127 127)⟩,⟨⟨(R u65 Z849 65),Z5845,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z7192,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u64 (R u62 Z3276 62) 64),Z4887⟩⟩,⟨⟨⟨Z35,Z5275,Z35,Z35⟩,⟨(R (R Z1314 u30 30) u58 58),Z6584,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 Z2388 126),Z3741⟩,⟨⟨(R u65 Z421 65),Z5459,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6889,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,Z2658,Z4192⟩,⟨⟨Z609,(R Z5752 u127 127),Z609,Z609⟩,⟨Z1871,Z7059,Z1871,Z1871⟩,(R u121 Z2961 121),Z4716⟩,⟨⟨Z915,Z5968,Z915,Z915⟩,⟨(R u121 Z2121 121),(R Z7309 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3433,Z4935⟩⟩,⟨⟨⟨Z87,Z5305,Z87,Z87⟩,⟨Z1384,Z6726,Z1384,Z1384⟩,(R (R Z2451 u79 79) u127 127),Z3808⟩,⟨⟨Z480,Z5492,Z480,Z480⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z6912,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,Z2749,Z4308⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5782 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1928,Z7104,Z1928,Z1928⟩,(R u57 Z3032 57),Z4792⟩,⟨⟨Z1023,Z6032,Z1023,Z1023⟩,⟨Z2206,(R Z7510 u116 116),Z2206,Z2206⟩,Z3563,Z4977⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5372 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1422 84),Z6779,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5565 u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1729,Z6950,Z1729,Z1729⟩,(R u126 Z2816 126),Z4404⟩,⟨⟨Z771,(R Z5813 u127 127),Z771,Z771⟩,⟨(R u71 Z2012 71),Z7140,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3197 126),Z4860⟩,⟨⟨(R Z1124 u88 88),Z6304,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7622,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3633,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5221 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1270 121),(R Z6506 u88 88),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2330,(R Z7761 u116 116),Z2330,Z2330⟩,Z3710⟩,⟨⟨(R u71 Z361 71),Z5410,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z6857,Z1485,Z1485⟩,(R Z2610 u116 116),Z4060⟩,⟨⟨(R Z568 u44 44),Z5732,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1805,Z7038,Z1805,Z1805⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4652⟩,⟨⟨Z882,(R Z5852 u127 127),Z882,Z882⟩,⟨(R u120 (R u100 Z2073 100) 120),Z7251,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3333,Z4896⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5284 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1339,(R Z6622 u116 116),Z1339,Z1339⟩,(R u126 Z2394 126),Z3775⟩,⟨⟨(R u65 Z430 65),Z5465,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),Z6893,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2663 u116 116),Z4220⟩,⟨⟨Z635,(R Z5760 u127 127),Z635,Z635⟩,⟨Z1899,Z7070,Z1899,Z1899⟩,(R u126 (R u121 Z2992 121) 126),Z4734⟩,⟨⟨(R u84 Z952 84),(R Z5988 u88 88),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2128 121),Z7334,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443,Z4943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5312 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1389,Z6741,Z1389,Z1389⟩,Z2463,Z3833⟩,⟨⟨Z487,Z5501,Z487,Z487⟩,⟨(R u1 Z1666 1),Z6920,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2767,Z4340⟩,⟨⟨Z679,Z5789,Z679,Z679⟩,⟨(R (R Z1948 u46 46) u54 54),Z7109,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3047 121),(R Z4798 u127 127)⟩,⟨⟨(R Z1072 u87 87),Z6090,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2213 u44 44),(R Z7516 u88 88),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3569,Z5013⟩⟩,⟨⟨⟨Z284,Z5380,Z284,Z284⟩,⟨(R u96 Z1427 96),Z6803,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u121 Z2541 121),Z3881⟩,⟨⟨(R Z541 u79 79),(R Z5576 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1746,(R Z6971 u88 88),Z1746,Z1746⟩,(R u120 Z2852 120),Z4520⟩,⟨⟨(R u96 Z796 96),(R Z5822 u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u71 Z2019 71),(R Z7150 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3205 126),Z4866⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R Z6408 u88 88),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 Z2281 108),Z7643,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3647,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5234 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),(R Z6524 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2345,Z7784,Z2345,Z2345⟩,Z3716⟩,⟨⟨(R u71 Z367 71),(R Z5417 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1497,Z6868,Z1497,Z1497⟩,Z2616,Z4084⟩,⟨⟨(R u108 Z581 108),(R Z5737 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7044,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u121 Z2952 121),(R Z4670 u127 127)⟩,⟨⟨Z897,(R Z5859 u127 127),Z897,Z897⟩,⟨Z2083,Z7267,Z2083,Z2083⟩,Z3352,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5291 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1347,(R Z6702 u116 116),Z1347,Z1347⟩,Z2404,Z3782⟩,⟨⟨Z453,Z5474,Z453,Z453⟩,⟨(R u23 Z1571 23),Z6898,(R u23 Z1571 23),(R u23 Z1571 23)⟩,(R (R Z2687 u36 36) u56 56),(R Z4252 u127 127)⟩,⟨⟨(R Z649 u79 79),Z5768,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1914,Z7074,Z1914,Z1914⟩,Z3018,Z4749⟩,⟨⟨(R u84 Z999 84),Z6002,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7357,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3456,Z4950⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),Z5325,(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1393,Z6752,Z1393,Z1393⟩,(R u108 Z2487 108),Z3840⟩,⟨⟨Z491,(R Z5508 u127 127),Z491,Z491⟩,⟨(R u65 Z1695 65),(R Z6930 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u120 Z2800 120) 126),Z4356⟩,⟨⟨Z691,Z5798,Z691,Z691⟩,⟨Z1971,(R Z7119 u88 88),Z1971,Z1971⟩,(R u121 Z3060 121),Z4811⟩,⟨⟨Z1076,(R Z6164 u116 116),Z1076,Z1076⟩,⟨Z2241,Z7570,Z2241,Z2241⟩,Z3575,Z5017⟩⟩,⟨⟨⟨Z290,Z5388,Z290,Z290⟩,⟨(R u84 Z1434 84),Z6812,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2548 121),Z3988⟩,⟨⟨Z546,(R Z5583 u127 127),Z546,Z546⟩,⟨(R u100 Z1753 100),Z6977,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2877 u87 87) u127 127),Z4540⟩,⟨⟨(R u96 Z801 96),(R Z5831 u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z7161 u116 116),(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,(R u126 Z3209 126),Z4874⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R Z6452 u88 88),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7654,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3665,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5264,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6570,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 Z2380 126),Z3735⟩,⟨⟨(R u1 Z389 1),(R Z5430 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1533 126),Z6885,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2632,Z4100⟩,⟨⟨(R u108 Z588 108),Z5745,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u100 Z1857 100),Z7054,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2956 121),(R Z4692 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5868 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2112 121),Z7295,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3422,Z4927⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5297 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1364,Z6719,Z1364,Z1364⟩,Z2429,Z3799⟩,⟨⟨Z472,Z5486,Z472,Z472⟩,⟨(R u96 Z1638 96),Z6905,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R Z2740 u54 54) u61 61),Z4276⟩,⟨⟨Z653,(R Z5773 u127 127),Z653,Z653⟩,⟨Z1922,Z7087,Z1922,Z1922⟩,(R u57 Z3022 57),Z4774⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z6020,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u108 Z2175 108),Z7498,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3475,Z4957⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5339 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1404,Z6761,Z1404,Z1404⟩,(R u108 Z2498 108),Z3859⟩,⟨⟨Z503,(R Z5550 u127 127),Z503,Z503⟩,⟨(R u65 Z1703 65),Z6938,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u120 Z2809 120) 126),Z4384⟩,⟨⟨Z702,(R Z5806 u127 127),Z702,Z702⟩,⟨Z1975,Z7131,Z1975,Z1975⟩,(R (R Z3119 u116 116) u128 128),(R Z4825 u127 127)⟩,⟨⟨Z1088,Z6244,Z1088,Z1088⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7595 u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3594,Z5034⟩⟩,⟨⟨⟨Z296,(R Z5396 u127 127),Z296,Z296⟩,⟨(R u96 Z1439 96),Z6820,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2563,Z4012⟩,⟨⟨Z551,(R Z5716 u127 127),Z551,Z551⟩,⟨Z1765,(R (R Z6990 u88 88) u116 116),Z1765,Z1765⟩,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z4584⟩,⟨⟨(R u65 Z840 65),Z5838,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z2061 100),Z7178,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u64 Z3221 64),(R Z4882 u127 127)⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),Z6472,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 Z2291 108),(R Z7690 u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3677,Z5203⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22606 ok22606)
