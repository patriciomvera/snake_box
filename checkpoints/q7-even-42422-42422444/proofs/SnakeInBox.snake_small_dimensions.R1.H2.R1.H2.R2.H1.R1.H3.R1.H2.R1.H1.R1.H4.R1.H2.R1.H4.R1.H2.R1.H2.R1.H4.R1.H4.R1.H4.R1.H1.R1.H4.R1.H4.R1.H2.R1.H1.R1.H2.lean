import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s41829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7305793455477668479024) (lf 90117)) (node (lf 18143888236565) (lf 8053882891) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957927) (lf 123151745499200) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 7453151215494289850380) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 9740205143287027277830) (lf 3506533) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6644097059) (lf 810733699129049116) (lf 6644097059) (lf 6644097059)) (node (lf 34638576148527) (lf 1103478674856214536) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848296484) (lf 6272586620770541846548) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5436088337) (lf 810733703893778460) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 819754092523339828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 1103489673596534846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 7453232285785140805654) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 4832362507) (lf 47830433718291) (lf 47830433718291)) (node (lf 1369121227842879504) (lf 1053942375477182518) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731143) (lf 7010483398720960593928) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 7453367399271520305184) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3162439) (lf 8781541992974418231352) (lf 1204359)) (node (lf 88521223348365) (lf 6715425574329711493144) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651925142) (lf 116556286296136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 6789095450437302304780) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528357404677) (lf 85768618377244) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362543137) (lf 1103489670777962516) (lf 4362543137) (lf 4362543137)) (node (lf 131407411962059) (lf 6789149498030877360148) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570224147) (lf 963864887317676076) (lf 5570224147) (lf 5570224147)) (node (lf 24741897609229) (lf 98962086821940) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 5903588682303826657288) (lf 50033081294923) (lf 50033081294923)) (node (lf 206716307161144) (lf 7305793441184017317910) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 963870386017198214) (lf 9060515904) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3691405347) (lf 102260621770810) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632502259728) (lf 7010510420318724866056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195163) (lf 7231952429390097743908) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 6375612447) (lf 837753101628162072) (lf 6375612447) (lf 6375612447)) (node (lf 12416639157) (lf 112158239932492) (lf 12416639157) (lf 12416639157)) (node (lf 52232909938767) (lf 738667310071709708) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10847144912193109417990) (lf 85769960865820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161600707) (lf 1103486373048336416) (lf 14161600707) (lf 14161600707)) (node (lf 61030076833839) (lf 855765298430066708) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004497941) (lf 954862086377865268) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915460010125) (lf 954862085102796852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 6789068426640514777096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 135255903944894) (lf 7305658335394219212826) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10330428900450345582600) (lf 9060679752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1387139475112869908) (lf 102262635282490) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 46734814781461) (lf 7231952413996934955016) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195173) (lf 7231952430489609371686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 87046201075363972919787536) (lf 918817893578801176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 105015911276699) (lf 8053882970) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 7453376395475658784780) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695889) (lf 819738704125280280) (lf 1695889) (lf 1695889)) (node (lf 11879620745) (lf 1008900880973955116) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 134701315129382) (lf 117111747289221) (lf 117111747289221)) (node (lf 15973843120) (lf 7010483406417541988374) (lf 15973843120) (lf 15973843120))) (node (node (lf 117108525703317) (lf 1008906381418037302) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 954863182198341686) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 7231799291609604079624) (lf 130305886822541) (lf 130305886822541)) (node (lf 3383707) (lf 7305658338692754096160) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 117656804606038) (lf 12416458905) (lf 12416458905)) (node (lf 1499191) (lf 112157031759936) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 8191246156226359771144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 7305703380186586021930) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8191246178216592326704) (lf 155659)) (node (lf 10477894764999764770828) (lf 9329115238) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135802505339063) (lf 8053801024) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 5682272791614206427148) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 106507) (lf 3424615) (lf 106507) (lf 106507)) (node (lf 12013838499) (lf 819740898383806492) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 1103490769484300296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 65427854647335) (lf 6051252713483388846100) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11879456909) (lf 918820094950866972) (lf 11879456909) (lf 11879456909)) (node (lf 129204227498147) (lf 819754094268170292) (lf 129204227498147) (lf 129204227498147)) (node (lf 113263053914246) (lf 1103492972534120516) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007221) (lf 7453250300183650320406) (lf 2007221) (lf 2007221))) (node (node (lf 84022336846697872777953286) (lf 116557292929088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 102259413745722) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 720650712538939400) (lf 16040714443) (lf 16040714443)) (node (lf 3195157) (lf 1071944679627030560) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1071957873766563896) (lf 1335435)) (node (lf 121506840682637) (lf 7527082313574408159256) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515577) (lf 8053882952) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 6051252709085342334988) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 86321394720901) (lf 3424627) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148056227) (lf 85769960620060) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 1103472078725873686) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690250) (lf 6494019607249497178132) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013707411) (lf 1053936880133685292) (lf 12013707411) (lf 12013707411)) (node (lf 1351104630041640972) (lf 1053941275965259828) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979607107) (lf 6493884492663606050824) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941725) (lf 891795194960723990) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 6845628427) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 1053944574500208698) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 8191102041038283653128) (lf 6107619411) (lf 6107619411)) (node (lf 3326235) (lf 8191183121224739258404) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 4228112407) (lf 963853888912883736) (lf 4228112407) (lf 4228112407)) (node (lf 101717040857240) (lf 1008922871475208276) (lf 101717040857240) (lf 101717040857240)) (node (lf 12913148743045081579550) (lf 6789167508031340363788) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 385041) (lf 94567060045835) (lf 385041) (lf 385041)) (node (lf 819750800901554310) (lf 7896017206044386557996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8338874188302428700867) (lf 134700912476192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 7453376399873705295892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 98965375451188) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707655931444491223180) (lf 98964100300852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 7453151213295266594824) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371))) (node (node (lf 88520954929289) (lf 963882479503720524) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447603) (lf 117653516124224) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531270608053633044) (lf 8191183105831576469512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227943) (lf 8191183122324250886182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 123705863938193) (lf 954846691940007960) (lf 123705863938193) (lf 123705863938193)) (node (lf 855787295844155546) (lf 123153356210272) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6913040483) (lf 1071933684510752780) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695879) (lf 918817895927611416) (lf 1695879) (lf 1695879)) (node (lf 12416589961) (lf 94566053576748) (lf 12416589961) (lf 12416589961)) (node (lf 116561454579844) (lf 134701583564842) (lf 116561454579844) (lf 116561454579844)) (node (lf 811091) (lf 720658409120333846) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 102258876825611) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702695) (lf 100062269538358) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464460) (lf 5903651732698609958920) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 117655797940235) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638441930775) (lf 116554273030208) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856248672278) (lf 1071931485487497224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309873) (lf 828755795293700138) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 8781505964177399201848) (lf 548883)) (node (lf 1279039888305586188) (lf 6641530511643681980440) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015642841239) (lf 123153356161088) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255833) (lf 6789077436038792790028) (lf 15101255833) (lf 15101255833))) (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 15235080355) (lf 7822257242551085383708) (lf 15235080355) (lf 15235080355)) (node (lf 105015844192430) (lf 1103512759717183496) (lf 105015844192430) (lf 105015844192430)) (node (lf 1925227) (lf 6789122476433113088020) (lf 1925227) (lf 1925227))) (node (node (lf 792721505079361672) (lf 1008892087498440732) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 6862972516324592599178) (lf 819754096281436212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453701) (lf 134703462613062) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147447) (lf 7231952421693516349462) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 9060433984) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 102260621705274) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770998051014) (lf 6789140484234552836104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3490121) (lf 8191246189211708604484) (lf 1597603)) (node (lf 8117288054694580748428) (lf 8264952076524132401176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35737953558553) (lf 954875277900152908) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 6789122472035066576908) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (node (lf 810742502000967812) (lf 954848889621086236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033746499) (lf 1103486372377247766) (lf 5033746499) (lf 5033746499)) (node (lf 1941739) (lf 792714903646765076) (lf 1941739) (lf 1941739))) (node (node (lf 14161207443) (lf 819754097288069172) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 98962757976116) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 7453115184498247565320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577847519) (lf 6051252716781923729434) (lf 16577847519) (lf 16577847519))) (node (node (lf 31337759301641) (lf 128652189450304) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388643) (lf 918836586618650682) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 7305676339897124077576) (lf 6107586579) (lf 6107586579)) (node (lf 3490077) (lf 8191237164420267802660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 35736342732825) (lf 83569729339416) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371814629418) (lf 1053958869091172436) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340878) (lf 7010591487311040937996) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 385031) (lf 112159246352395) (lf 385031) (lf 385031)) (node (lf 1368229) (lf 819749698234925100) (lf 1368229) (lf 1368229)) (node (lf 55530505150531) (lf 1103486373316771876) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958095) (lf 8781559987581718446100) (lf 1958095) (lf 1958095))) (node (node (lf 83418980840614172431630340) (lf 100059853537287) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1433647) (lf 98964100399156) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 5682272789415183171592) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3252619) (lf 828746999200677914) (lf 3252619) (lf 3252619))) (node (node (lf 10268893321) (lf 112159246712908) (lf 10268893321) (lf 10268893321)) (node (lf 103916265447573) (lf 6845694016) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 855758701360300040) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162411) (lf 7453340380972290916390) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 123156108116120) (lf 8634085116382599184408) (lf 123156108116120) (lf 123156108116120)) (node (lf 12685107373) (lf 128650914381926) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 6493929535256949604372) (lf 7181492323) (lf 7181492323))) (node (node (lf 1140957193) (lf 83571944144920) (lf 1140957193) (lf 1140957193)) (node (lf 828759099600830600) (lf 963864884968865836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47833655337027) (lf 1103490772168654896) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023669) (lf 6789140491931134230550) (lf 2023669) (lf 2023669))) (node (node (lf 6641530511650192507012) (lf 102263641817146) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 100063611781174) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 7305604282303086018568) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 7231952427191074488352) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 8053800971) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 1053958868151468096) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134471) (lf 6051198665889813790732) (lf 14430134471) (lf 14430134471)) (node (lf 3473717) (lf 7453367404769078444074) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 8781532985775163473976) (lf 1138821)) (node (lf 121506840682651) (lf 8633778871607937433624) (lf 121506840682651) (lf 121506840682651)) (node (lf 135802505322647) (lf 128649974825024) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159665344664) (lf 675616915288408076) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 954848888547180572) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 1103490769752735756) (lf 4362592305) (lf 4362592305)) (node (lf 1630363545428901930) (lf 720657309608706068) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3422724115) (lf 94567060209708) (lf 3422724115) (lf 3422724115)) (node (lf 8633913991695749628042) (lf 98960878862388) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1477224663142154308) (lf 134706147213392) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023639) (lf 8781478923887937257494) (lf 2023639) (lf 2023639))) (node (node (lf 118209782145171) (lf 123154362794048) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 1053944574500143162) (lf 3959857203) (lf 3959857203)) (node (lf 44535388905489) (lf 8191093033839028895752) (lf 44535388905489) (lf 44535388905489)) (node (lf 3408153) (lf 765702101975515172) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 8191264204709729747014) (lf 1409359877)) (node (lf 8117414157133615890572) (lf 819738699360550936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 66524816023605) (lf 112158239834188) (lf 66524816023605) (lf 66524816023605)) (node (lf 1008927826794610844) (lf 720652911562194956) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 1008892085149630492) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1103490770692259866) (lf 13624713411) (lf 13624713411)) (node (lf 1941677) (lf 7305739396888977145876) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 98965106786356) (lf 1220629) (lf 1220629)) (node (lf 130303739125901) (lf 7896161325630509187124) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206509461699) (lf 5903624711100845686792) (lf 129206509461699) (lf 129206509461699)) (node (lf 16510730462) (lf 6789122479731647971354) (lf 16510730462) (lf 16510730462))) (node (node (lf 31338296188937) (lf 9329115200) (lf 31338296188937) (lf 31338296188937)) (node (lf 6863008549520194945170) (lf 102262635184186) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 7305703361494888349704) (lf 14430134467) (lf 14430134467)) (node (lf 3244321) (lf 7453250308979743342630) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 87045020344130017658339344) (lf 1008889885857742872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 117655798054998) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338081) (lf 828739302619283468) (lf 6510338081) (lf 6510338081))) (node (node (lf 81605370723245044590002182) (lf 702645114081869848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508041) (lf 918828887084367916) (lf 12416508041) (lf 12416508041)) (node (lf 55531042054213) (lf 1103483074916057126) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 7305604289999667413014) (lf 1958125) (lf 1958125))) (node (node (lf 99516339626131) (lf 918834388602028086) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 8264979114614571089974) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 6272568599774962565128) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326211) (lf 891797393983979546) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 116557293060180) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 963882476215304256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8191237149027105013768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375405) (lf 891803991053746214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 83570937610264) (lf 2617548835) (lf 2617548835)) (node (lf 12684992669) (lf 1103469878763061256) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542276) (lf 7305586274501646270484) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 2214731785) (lf 83570936971271) (lf 2214731785) (lf 2214731785)) (node (lf 58827831877675) (lf 94564845912108) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687899719) (lf 1103489673193881656) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 738672807629848598) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 102262634921995) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 963870382661222454) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 6051252706886319079432) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 8781478929385495396384) (lf 3326221) (lf 3326221))) (node (node (lf 102265051635850) (lf 123154362990688) (lf 102265051635850) (lf 102265051635850)) (node (lf 93696104730989123407855638) (lf 117654455763008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 6789068428839538032652) (lf 16577650887) (lf 16577650887)) (node (lf 3408183) (lf 7453313364872084783152) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 882802289357127728) (lf 155653)) (node (lf 18143888236557) (lf 9329115236) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957911) (lf 6711623744) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 666609716033650700) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 10268778629) (lf 3539301) (lf 10268778629) (lf 10268778629)) (node (lf 3422904355) (lf 810733700873879580) (lf 3422904355) (lf 3422904355)) (node (lf 96111964126363120197550110) (lf 1103483072902791176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808365607) (lf 6789095454835348815892) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5436219409) (lf 810733704162213916) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267569981440010) (lf 7527091336166825705524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821735768226848774) (lf 1103490773108179006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1728691) (lf 747680006884605974) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 9328721984) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215908654132681342992) (lf 100063612010550) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 7231844327605877866504) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 882793493264105504) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3211591) (lf 909828285167910968) (lf 1335431)) (node (lf 103914654638229) (lf 6862999526919656341528) (lf 103914654638229) (lf 103914654638229)) (node (lf 9076626847213796245654) (lf 117655797940296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 7010456379322219577356) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275589) (lf 85768752594972) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362477601) (lf 1103490770289606676) (lf 4362477601) (lf 4362477601)) (node (lf 131407411962027) (lf 7305658332095684329492) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 82814444134824463330082835) (lf 963864887586111532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941055082509) (lf 1008905279020466228) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 6051162634893771505672) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007277) (lf 7453367393773962166294) (lf 2007277) (lf 2007277))) (node (node (lf 963870385950048390) (lf 6711410699) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691405331) (lf 1008908577555415098) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 7305739405685070168100) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 2080595991) (lf 83567716073496) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 1053954471044661324) (lf 101717107974297) (lf 101717107974297)) (node (lf 105784551419033653416149022) (lf 6789149493632830849036) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 88859811120685952352403462) (lf 1053928082765594652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 1103489671583268896) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 7305793440084505690132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190542357) (lf 963869285364187188) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739076749) (lf 963869283015376948) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053955576127045770) (lf 7010429355525432049672) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 991329) (lf 6789167515727921758234) (lf 991329) (lf 991329))) (node (node (lf 88520954929301) (lf 8053653515) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363446580124630417428) (lf 1053944575440011322) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 186922681647172) (lf 7305739390291907379208) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227941) (lf 7305739406784581795878) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 87046201075363972785569808) (lf 918817894920978456) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015911211163) (lf 8053899354) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304993) (lf 891789697402585100) (lf 15101304993) (lf 15101304993))) (node (node (lf 1433739) (lf 83571943931928) (lf 1433739) (lf 1433739)) (node (lf 1450149) (lf 94564711399468) (lf 1450149) (lf 1450149)) (node (lf 116561924366530) (lf 1103483075184492586) (lf 116561924366530) (lf 116561924366530)) (node (lf 974947) (lf 7231844335302459260950) (lf 974947) (lf 974947))) (node (node (lf 99516071190661) (lf 100064618807350) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468967) (lf 963870381587300406) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464516) (lf 7305586267904576503816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3178761) (lf 747685504442744864) (lf 3178761) (lf 3178761))) (node (node (lf 12416393353) (lf 1008923973335646294) (lf 12416393353) (lf 12416393353)) (node (lf 31339772796967) (lf 1053954470104891456) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907479) (lf 8781541966586139164680) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211569) (lf 7231952432688632627242) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 909823887121399856) (lf 286731)) (node (lf 1279039888305635348) (lf 128651921129578) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 101717107859607) (lf 123152013983808) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 6051207673089068548108) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 15235063971) (lf 819740902141902876) (lf 15235063971) (lf 15235063971)) (node (lf 12819325111) (lf 1103492968507588616) (lf 12819325111) (lf 12819325111)) (node (lf 13208400242012121219142) (lf 6125039689778361270292) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10805715081) (lf 954848891969896476) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 8264961099116549947444) (lf 129205167038635) (lf 129205167038635)) (node (lf 117661100425350) (lf 134703328395332) (lf 117661100425350) (lf 117661100425350)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 116553870213131) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450159) (lf 918836583665762362) (lf 1450159) (lf 1450159)) (node (lf 14966972615) (lf 6125057697579801018376) (lf 14966972615) (lf 14966972615)) (node (lf 3227925) (lf 6789149506826970382372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3342663) (lf 891817185193279550) (lf 1597579)) (node (lf 103914386137229) (lf 7822230218754297856024) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558581) (lf 8053899336) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558295504352788506) (lf 6125039685380314759180) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 95117487743109) (lf 3473779) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148121765) (lf 918820092602056732) (lf 12148121765) (lf 12148121765)) (node (lf 5033730115) (lf 1103473178237517846) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458690218) (lf 6789194534027151147028) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161191059) (lf 94567060668460) (lf 14161191059) (lf 14161191059)) (node (lf 1351106279510409228) (lf 98964100087860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 6789032397843495747592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941693) (lf 8191246163922941165590) (lf 1941693) (lf 1941693))) (node (node (lf 31337759301653) (lf 9328967744) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148170915) (lf 102262635036730) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 6494019600652427411464) (lf 5839151171) (lf 5839151171)) (node (lf 3375389) (lf 8781478931584518651940) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 6375596055) (lf 83568924033048) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 1008922872817385556) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 7453250294686092181516) (lf 15101321431) (lf 15101321431))) (node (node (lf 253963) (lf 100064618266635) (lf 253963) (lf 253963)) (node (lf 11879637157) (lf 810742498980167724) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 1103473179177041956) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 891794095449096212) (lf 1958123) (lf 1958123))) (node (node (lf 46732801122309) (lf 98965107179572) (lf 46732801122309) (lf 46732801122309)) (node (lf 8707709976289488486540) (lf 1008905280631341108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 666607517010395144) (lf 42336231399437) (lf 42336231399437)) (node (lf 3187075) (lf 7231952423892539605018) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349911) (lf 1008918475777507404) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973740181) (lf 6040387648) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681532436) (lf 8781478916191355863048) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260711) (lf 8781478932684030279718) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3539291) (lf 1122439) (lf 1122439)) (node (lf 123705863905425) (lf 963853891194765336) (lf 123705863905425) (lf 123705863905425)) (node (lf 846779546229620890) (lf 1053965466160939104) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181475939) (lf 5682272796012252938260) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695919) (lf 954846692946640920) (lf 1695919) (lf 1695919)) (node (lf 1515697) (lf 94566053642284) (lf 1515697) (lf 1515697)) (node (lf 954875284410613892) (lf 1103483075587145776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 102263910039610) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 100062403756086) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 6125012661583527231496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293449) (lf 7453277327278972731424) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 117657073287254) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772698647) (lf 1008922871206674496) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 5534689831825006821388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3375413) (lf 8781478934883053535274) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 7305793459875714990136) (lf 548899)) (node (lf 88521223397525) (lf 6715317487938654404632) (lf 88521223397525) (lf 88521223397525)) (node (lf 100617327796375) (lf 6845923392) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239449) (lf 7231799293808627335180) (lf 15101239449) (lf 15101239449))) (node (node (lf 1269899) (lf 3441003) (lf 1269899) (lf 1269899)) (node (lf 12013887651) (lf 837755300651417628) (lf 12013887651) (lf 12013887651)) (node (lf 35738356228145) (lf 1103463281961631756) (lf 35738356228145) (lf 35738356228145)) (node (lf 61030076604459) (lf 7010483405318030360596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 85770967646236) (lf 1204243) (lf 1204243)) (node (lf 8633859947400709554314) (lf 837768491032854580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1103503967784779846) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 7305739397988488773654) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 6040322059) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450129) (lf 1008908577555349562) (lf 1450129) (lf 1450129)) (node (lf 44535523156041) (lf 7231862342004387381256) (lf 44535523156041) (lf 44535523156041)) (node (lf 3277079) (lf 6789167521225479897124) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 8781541999571487998020) (lf 7158066364012550996100)) (node (lf 8117414157133615939732) (lf 810731502521712664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023607) (lf 954875279242330188) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 7010483400919983849484) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368103) (lf 954848890963263516) (lf 1368103) (lf 1368103)) (node (lf 5570617411) (lf 1103489670912180246) (lf 5570617411) (lf 5570617411)) (node (lf 15906726093) (lf 8781442893991406600212) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 98965106720820) (lf 12013756563) (lf 12013756563)) (node (lf 130304007577771) (lf 98964100153396) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813212455107) (lf 630578719991365640) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577847487) (lf 6125039693076896153626) (lf 16577847487) (lf 16577847487))) (node (node (lf 18143619751945) (lf 8053587975) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 954865383637680186) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 765686708812726280) (lf 14430150867) (lf 14430150867)) (node (lf 3522845) (lf 8781532974780047196196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 53328528777241) (lf 1053925882802470936) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371814629402) (lf 1008923970718351446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 7231952416195958210572) (lf 1843297) (lf 1843297))) (node (node (lf 385055) (lf 117656804573195) (lf 385055) (lf 385055)) (node (lf 12416589991) (lf 837764092986343468) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 1103489671851704356) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958063) (lf 999880487445594132) (lf 1958063) (lf 1958063))) (node (node (lf 86321931657363) (lf 100064618348598) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 1053941276905127988) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 5903633718300100444168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3260675) (lf 7305793443383040573466) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 112158239719435) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 128649974579264) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804037) (lf 7305793433487435923464) (lf 14832804037) (lf 14832804037)) (node (lf 3195179) (lf 7305793449980110340134) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 123156108116112) (lf 1008889887468552216) (lf 123156108116112) (lf 123156108116112)) (node (lf 12685107357) (lf 1103458883646619656) (lf 12685107357) (lf 12685107357)) (node (lf 15772442819) (lf 6789077440436839301140) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731789) (lf 1008889888475185176) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 963864886311043116) (lf 1400875) (lf 1400875)) (node (lf 56629748359235) (lf 134701986218032) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 7010501420816051503126) (lf 2007267) (lf 2007267))) (node (node (lf 7822122132367603810436) (lf 1008908580441292858) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 918834387595395126) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 7453178234893030866952) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 7305739403486046912544) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 9329115226) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65425170161703) (lf 116556286296128) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134423) (lf 6124985642184786214924) (lf 14430134423) (lf 14430134423)) (node (lf 3506485) (lf 882798990822244394) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7453376419664914595896) (lf 1204357)) (node (lf 86322065875085) (lf 702645112806801432) (lf 86322065875085) (lf 86322065875085)) (node (lf 135801968320663) (lf 8053899328) (lf 135801968320663) (lf 135801968320663)) (node (lf 14363033752) (lf 6051225687487578062860) (lf 14363033752) (lf 14363033752))) (node (node (lf 42333143965709) (lf 3244399) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140078338083) (lf 963856087936139292) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592289) (lf 134699570298892) (lf 4362592289) (lf 4362592289)) (node (lf 1630361895557480490) (lf 6789140490831622602772) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5570207763) (lf 94562295316491) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 918833285130879028) (lf 1417261) (lf 1417261)) (node (lf 1477220814650114056) (lf 5460866824533992112136) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023607) (lf 7231979443291280621590) (lf 2023607) (lf 2023607))) (node (node (lf 819738705199775878) (lf 123151745286155) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187619) (lf 102262634971194) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 6272640657369000624136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3490073) (lf 6789194542823244169252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 999907975236288582) (lf 2483101701)) (node (lf 2214846491) (lf 819738699897421848) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 1008918473428697164) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 6789140486433576091660) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 8634085118581622439964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 1103472079396962336) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 828743700665794580) (lf 15906480301) (lf 15906480301))) (node (node (lf 15944596496403) (lf 918833289090400308) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318390243469) (lf 954862083089530932) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 6124985639985762959368) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16510730430) (lf 7010483408616565243930) (lf 16510730430) (lf 16510730430))) (node (node (lf 10330428900450345598996) (lf 112159246352456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 1008908579166224442) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 792708306576998408) (lf 14430134419) (lf 14430134419)) (node (lf 3277089) (lf 6789194543922755797030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 87046200935750735069642768) (lf 83570937364504) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 117655798071382) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510223393) (lf 8781478918390379118604) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187979) (lf 774702707851493400) (lf 1187979) (lf 1187979)) (node (lf 1515687) (lf 954857684640202796) (lf 1515687) (lf 1515687)) (node (lf 55531042086981) (lf 1103486373450989606) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040960177) (lf 693636811356061718) (lf 16040960177) (lf 16040960177))) (node (node (lf 117110136283283) (lf 963870384875814966) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 837769594302578742) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 6493929528659879837704) (lf 121509793849485) (lf 121509793849485)) (node (lf 3416479) (lf 909811792493494298) (lf 3416479) (lf 3416479))) (node (node (lf 10268876937) (lf 116557293224020) (lf 10268876937) (lf 10268876937)) (node (lf 9002839869819446395028) (lf 112156226453568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 8781532959386884407304) (lf 1761367) (lf 1761367)) (node (lf 3440941) (lf 8191246172719034187814) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2885984291) (lf 1053925883742339096) (lf 2885984291) (lf 2885984291)) (node (lf 851282596235411612) (lf 1103472077786349576) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 195719848542244) (lf 675621313334919188) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 3288473609) (lf 83571944390680) (lf 3288473609) (lf 3288473609)) (node (lf 58827831894059) (lf 94566053871660) (lf 58827831894059) (lf 58827831894059)) (node (lf 56630687883331) (lf 1103490772705525816) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 6272640665065582018582) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 102263910498362) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 963870383869182006) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 6125039683181291503624) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 7305766425083811184672) (lf 3162383) (lf 3162383))) (node (node (lf 837755303000948874) (lf 123153356161035) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 93696104703966975552176150) (lf 117654589980736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430036119) (lf 7010429357724455305228) (lf 14430036119) (lf 14430036119)) (node (lf 3424567) (lf 828759093828583472) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7453376415266868084784) (lf 286725)) (node (lf 15944730714125) (lf 9060679782) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091751) (lf 6845841472) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 8191020978444014092300) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 10268844169) (lf 3359079) (lf 10268844169) (lf 10268844169)) (node (lf 11208532131) (lf 810733701544968220) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935505438) (lf 1103486371437723656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 56631493189671) (lf 7010456383720266088468) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9731940489) (lf 85766202163211) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 7822239241346715402292) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217821735768159698950) (lf 134702925742142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108019663920054450) (lf 6494019608349008805910) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830836387863) (lf 112155286831115) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369129474381430800) (lf 100063612026934) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (node (lf 3326223) (lf 891800692518862880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3227975) (lf 8781560007372927746104) (lf 1597575)) (node (lf 121506840682645) (lf 810731500105793560) (lf 121506840682645) (lf 121506840682645)) (node (lf 9076653869361651826838) (lf 8053801032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 7305604284502109274124) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773132750418740527108) (lf 1053928081825726492) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238511067168) (lf 134700107169812) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131407411765419) (lf 7453232284685629177876) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 1351106279510458404) (lf 98962757910580) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 6124949611188743929864) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007261) (lf 882787995705966614) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 9328951360) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 102261292859450) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 7305658325498614562824) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 7453313358275015016484) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 4228112411) (lf 918817891968090136) (lf 4228112411) (lf 4228112411)) (node (lf 12416639129) (lf 963886876543598676) (lf 12416639129) (lf 12416639129)) (node (lf 12913153249393756454942) (lf 7305658327697637818380) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282290339) (lf 6715425585324827770924) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 1103490771094913056) (lf 14161633475) (lf 14161633475)) (node (lf 1648378493627121710) (lf 7453367392674450538516) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 46732801155093) (lf 963869285632622644) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936768500368374268044) (lf 963869283149594676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 7231790284410349322248) (lf 1679437) (lf 1679437)) (node (lf 991297) (lf 765696604417376282) (lf 991297) (lf 991297))) (node (node (lf 101715094462613) (lf 9329115208) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387137825643986964) (lf 112155286896704) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647124) (lf 7453313342881852227592) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162407) (lf 7453313359374526644262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 88521223381137) (lf 954846689926742040) (lf 88521223381137) (lf 88521223381137)) (node (lf 855787295844221098) (lf 128650914381914) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709958095008) (lf 8781559983183671934988) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1695883) (lf 83572212367384) (lf 1695883) (lf 1695883)) (node (lf 1515685) (lf 94564845617196) (lf 1515685) (lf 1515685)) (node (lf 954875284410613892) (lf 1103489672254357546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 100064887242806) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449600047) (lf 100061598449718) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 7453160220494521352200) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3211529) (lf 7305676353091263610912) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 117656804704342) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772796951) (lf 112158239719488) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 909801896888844296) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244337) (lf 7305739408983605051434) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3162431) (lf 7305766438277950718008) (lf 548875)) (node (lf 1279039888305635340) (lf 128650914381835) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135802102669479) (lf 123152148201536) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 6272568601973985820684) (lf 15101255893) (lf 15101255893))) (node (node (lf 352267) (lf 3506535) (lf 352267) (lf 352267)) (node (lf 11476983971) (lf 837755296893321244) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 134699301863432) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 6272613642368306118676) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879456905) (lf 954848892238331932) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 819754094939258932) (lf 102816082649251) (lf 102816082649251)) (node (lf 117661570228358) (lf 1103503967650562116) (lf 117661570228358) (lf 117661570228358)) (node (lf 8121147495) (lf 792716003158392854) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 116557561364544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879686289) (lf 954865381221597242) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 6272631650169745866760) (lf 16040714439) (lf 16040714439)) (node (lf 3162391) (lf 7010510435711887654948) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3408201) (lf 7453376426261984362564) (lf 1335443)) (node (lf 121506572181645) (lf 7896017195049270280216) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339772813337) (lf 128650914381896) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 6272613637970259607564) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787525) (lf 3506547) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185285) (lf 918820093944234012) (lf 11611185285) (lf 11611185285)) (node (lf 5570601027) (lf 1103478675795738646) (lf 5570601027) (lf 5570601027)) (node (lf 1071986469458493610) (lf 7305703368091958116372) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403111059) (lf 94566053412875) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292645) (lf 963869282075738164) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 7231754255613330292744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1810621) (lf 909809593470238742) (lf 1810621) (lf 1810621))) (node (node (lf 18143619768329) (lf 128651921014848) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 7822338323837052616762) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 6789167505832317108232) (lf 5839151123) (lf 5839151123)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 6375858207) (lf 1008889885857677336) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 116556286427220) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 7010555458514021908492) (lf 15101321423) (lf 15101321423))) (node (node (lf 385035) (lf 9060220939) (lf 385035) (lf 385035)) (node (lf 12416508069) (lf 819749694476828716) (lf 12416508069) (lf 12416508069)) (node (lf 46734143692867) (lf 1103478676735262756) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040943823) (lf 8191246162823429537812) (lf 16040943823) (lf 16040943823))) (node (node (lf 83417800140907063963435012) (lf 98964099989515) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709974640019669132) (lf 98962892423220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 8191020976244990836744) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195139) (lf 7305739400187512029210) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 112159246549068) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995733) (lf 123151745351744) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916741) (lf 7231979435594699227144) (lf 14295916741) (lf 14295916741)) (node (lf 3309863) (lf 7231979452087373643814) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 88521156264080) (lf 83570937511960) (lf 88521156264080) (lf 88521156264080)) (node (lf 855786745484361882) (lf 8053899364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806339) (lf 5903633724897170210836) (lf 6778806339) (lf 6778806339))) (node (node (lf 927837190414745734) (lf 954846693215076376) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1450121) (lf 918828890037256236) (lf 1450121) (lf 1450121)) (node (lf 116561924366468) (lf 1103486374122078256) (lf 116561924366468) (lf 116561924366468)) (node (lf 679987) (lf 6272631657866327261206) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 918836587625283642) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 1053942375476887606) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097415308) (lf 6789095448238279049224) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3326217) (lf 792721500716531744) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 9060515930) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680295) (lf 116554944118848) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104422856248573974) (lf 5682263784414951669772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3391797) (lf 7453340383171314171946) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 7453367412465659838520) (lf 77978150488493595035746308)) (node (lf 88521223397517) (lf 702645109048705048) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642742935) (lf 128649974808640) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034138836) (lf 7305586270103599759372) (lf 15034138836) (lf 15034138836))) (node (node (lf 1400971) (lf 3457387) (lf 1400971) (lf 1400971)) (node (lf 15235113123) (lf 85766739329052) (lf 15235113123) (lf 15235113123)) (node (lf 35738356228129) (lf 1103475376589717516) (lf 35738356228129) (lf 35738356228129)) (node (lf 1630363545429098570) (lf 7231844334202947633172) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1543675923) (lf 85769960259595) (lf 1543675923) (lf 1543675923)) (node (lf 8633913991695816810634) (lf 7896044232040197341236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453641) (lf 134703731048522) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 7453313350578433622038) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 9328869440) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 102261292793914) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 7305649318299359805448) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293463) (lf 7231889378995314442276) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3195211) (lf 999906875724660804) (lf 1089541)) (node (lf 8117414157133615939724) (lf 810731502655930392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 66524279136281) (lf 963882478497087564) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832803997) (lf 7231844329804901122060) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239724199971) (lf 963856090218020892) (lf 30239724199971) (lf 30239724199971)) (node (lf 6644359235) (lf 1103490770423824406) (lf 6644359235) (lf 6644359235)) (node (lf 15906726061) (lf 7010591491709087449108) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 98960341893131) (lf 14161240211) (lf 14161240211)) (node (lf 95119232770189) (lf 918833286741590068) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509478091) (lf 5534689829625983565832) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577716415) (lf 6272613645666841002010) (lf 16577716415) (lf 16577716415))) (node (node (lf 31338296188949) (lf 9060679744) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824099) (lf 8634040099078023069754) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 6789194527430081380360) (lf 14295916739) (lf 14295916739)) (node (lf 3178785) (lf 891802891542118436) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 53330676293661) (lf 83570937298968) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371814563866) (lf 117655797973078) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338129) (lf 7305739392490930634764) (lf 6510338129) (lf 6510338129))) (node (node (lf 647199) (lf 123154362793995) (lf 647199) (lf 647199)) (node (lf 11879637129) (lf 837764096744439852) (lf 11879637129) (lf 11879637129)) (node (lf 55530505183301) (lf 1103490771363348516) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943823) (lf 1071938082557263892) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190675) (lf 100059853537291) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 837769590544482358) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920055308) (lf 6051207670890045292552) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3293443) (lf 882790194729222170) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 112159515148364) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 8053653568) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 7453367386077380771848) (lf 14832803989) (lf 14832803989)) (node (lf 3244331) (lf 882796791798988838) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (node (lf 123156108083344) (lf 83570937593880) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685058221) (lf 1103463281693196296) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 7010438369321756573716) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473613) (lf 83571944226840) (lf 3288473613) (lf 3288473613)) (node (lf 58827026571307) (lf 94566053789740) (lf 58827026571307) (lf 58827026571307)) (node (lf 47834058006599) (lf 1103503966308384816) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007251) (lf 7231862349700968775702) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309074) (lf 1053944576715079738) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226791) (lf 954863184614424630) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 693629114774667272) (lf 6376005711) (lf 6376005711)) (node (lf 3260685) (lf 7453313356075991760928) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 123154362826848) (lf 102814874558611) (lf 102814874558611)) (node (lf 65424633159703) (lf 117653784674368) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038151) (lf 6272559594774731063308) (lf 14967038151) (lf 14967038151)) (node (lf 3522869) (lf 891806190077001770) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 891813886658396216) (lf 1335429)) (node (lf 103914386186389) (lf 774702703086764056) (lf 103914386186389) (lf 103914386186389)) (node (lf 7010591510958326464662) (lf 128650914381888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034138776) (lf 6125012663782550487052) (lf 15034138776) (lf 15034138776))) (node (node (lf 42333143932933) (lf 3285391) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528357404707) (lf 85767947288604) (lf 55528357404707) (lf 55528357404707)) (node (lf 35737953509409) (lf 1103483073708097556) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407546245291) (lf 7231862348601457147924) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812127763) (lf 94567328645164) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131685) (lf 954862082686713908) (lf 26941055131685) (lf 26941055131685)) (node (lf 1477224663142137864) (lf 5534653800828964536328) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 123154631229504) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187603) (lf 954865381221662778) (lf 3557187603) (lf 3557187603)) (node (lf 12396576851988690042896) (lf 6494001586253917896712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3522841) (lf 792723699739787300) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 1071965570347958342) (lf 4630585349)) (node (lf 2214846487) (lf 819738703118647320) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 1008918474770874444) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332690034775) (lf 7231862344203410636812) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144907794593103878) (lf 1008892086491807772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235326147) (lf 1103478676466827296) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 8191183112428646236180) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 918833289358835764) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915728511117) (lf 954862083760619572) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 6272559592575707807752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16510599358) (lf 7305631313796454940698) (lf 16510599358) (lf 16510599358))) (node (node (lf 10330428896601853558792) (lf 9060515912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638464533) (lf 102262635266106) (lf 31339638464533) (lf 31339638464533)) (node (lf 963886882651390098) (lf 8191147077034557440008) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3293473) (lf 7305703377987562766374) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 87046201075363972919820312) (lf 7822338305145354944536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399583387) (lf 1053959968602800214) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457250336) (lf 855760900383555596) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187975) (lf 810731504870522904) (lf 1187975) (lf 1187975)) (node (lf 1368201) (lf 963864884029161516) (lf 1368201) (lf 1368201)) (node (lf 97926090784102505085681668) (lf 1103489671985922086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958065) (lf 6493974572352735019030) (lf 1958065) (lf 1958065))) (node (node (lf 86321931657349) (lf 100064618561590) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243499) (lf 100060390490166) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 6789077433839769534472) (lf 130305886871693) (lf 130305886871693)) (node (lf 3514795) (lf 738678305187987488) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 116556286296075) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 1008918473160097856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470487) (lf 7453376393276635529224) (lf 52232641470487) (lf 52232641470487)) (node (lf 3457325) (lf 999890383050244134) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3424613) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2886000675) (lf 774704902110019612) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 1103473177297993736) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 6051225691885624573972) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5435957257) (lf 83570936971275) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 94566053888044) (lf 58827831861283) (lf 58827831861283)) (node (lf 56630687948871) (lf 134702523088952) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 6789149499130388987926) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 4832362503) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 100063611928630) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 6493974564656153624584) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 855771895499833376) (lf 3211535) (lf 3211535))) (node (node (lf 102264984453258) (lf 123154631426144) (lf 102264984453258) (lf 102264984453258)) (node (lf 93696104730989123407757334) (lf 1053959967663112256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 7231790286609372577804) (lf 16577650839) (lf 16577650839)) (node (lf 3522871) (lf 8781478938181588418608) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 891809488611885104) (lf 548869)) (node (lf 18143888187405) (lf 8053899275) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091735) (lf 128649974726720) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 8781316788803793485836) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 684626317392527492) (lf 3408231) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11476967587) (lf 810733702887145500) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893667069982) (lf 1103489669972656136) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 85771235622940) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 7896026217641687826484) (lf 129204361732267) (lf 129204361732267)) (node (lf 963883583311200390) (lf 1103490773510832196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007253) (lf 7305676347593705472022) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 112159514787904) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369129474381414416) (lf 1053942376416755766) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966972619) (lf 7453205256490795139080) (lf 14966972619) (lf 14966972619)) (node (lf 3391763) (lf 909815091028377632) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1204363) (lf 3260743) (lf 999900278654894136) (lf 1204363)) (node (lf 103914654638221) (lf 810731500642664472) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653868811560468630) (lf 123153356161096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 7453178237092054122508) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 81000834017453136196747268) (lf 3391859) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185315) (lf 85769960554524) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 1103469879702585366) (lf 1597507) (lf 1597507)) (node (lf 129207851638955) (lf 747678907372978196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 94567328940076) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458380) (lf 98962892128308) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979639883) (lf 6272523563778688778248) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007229) (lf 7453376400973216923670) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 9060532288) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 102261427077178) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 747672310303211528) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 828752496758816804) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 6375596059) (lf 954846689523925016) (lf 6375596059) (lf 6375596059)) (node (lf 12416622745) (lf 116556286345300) (lf 12416622745) (lf 12416622745)) (node (lf 12913153249393488019486) (lf 747674509326467084) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 253969) (lf 83571943604235) (lf 253969) (lf 253969)) (node (lf 12282355879) (lf 810742495222071340) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 1103492970118201376) (lf 15235375299) (lf 15235375299)) (node (lf 1648378493358686254) (lf 882786896194338836) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 29139004465157) (lf 98965106933812) (lf 29139004465157) (lf 29139004465157)) (node (lf 8707709976289488486564) (lf 963869284357554228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 7305577260705321746440) (lf 44535388921925) (lf 44535388921925)) (node (lf 794689) (lf 7305703371390492999706) (lf 794689) (lf 794689))) (node (node (lf 10268893333) (lf 954875280248963148) (lf 10268893333) (lf 10268893333)) (node (lf 1387139475112755220) (lf 116553870278720) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 828737103596027912) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211559) (lf 828753596270444582) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 123705863938201) (lf 954846690597830680) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844221082) (lf 123153356193888) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 999876089399083020) (lf 1859683) (lf 1859683))) (node (node (lf 1433735) (lf 83571943997464) (lf 1433735) (lf 1433735)) (node (lf 1351817) (lf 1053936877918748716) (lf 1351817) (lf 1351817)) (node (lf 112163408068740) (lf 1103490771766001706) (lf 112163408068740) (lf 112163408068740)) (node (lf 974899) (lf 7453205264187376533526) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 102263641604154) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 1008906378532094006) (lf 11879702699) (lf 11879702699)) (node (lf 1062962225558880396) (lf 675614716265152520) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227913) (lf 7453250305681208459296) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 117656804851798) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 963886874261880896) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248672326) (lf 999873890375827464) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260721) (lf 7453313361573549899818) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3211583) (lf 7453340390867895566392) (lf 286739)) (node (lf 1279038238836817932) (lf 128652189565034) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015642841255) (lf 1053965465221333056) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150809) (lf 6493929530858903093260) (lf 14430150809) (lf 14430150809))) (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 12013854883) (lf 7527109337371195686940) (lf 12013854883) (lf 12013854883)) (node (lf 12819292335) (lf 1103503963624030216) (lf 12819292335) (lf 12819292335)) (node (lf 13208400238163494748198) (lf 6493974571253223391252) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11879587985) (lf 963856091224653852) (lf 11879587985) (lf 11879587985)) (node (lf 129205167022243) (lf 819754095073476660) (lf 129205167022243) (lf 129205167022243)) (node (lf 963883583311200390) (lf 1103492972668338246) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 117656804573248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1450157) (lf 963872580610555962) (lf 1450157) (lf 1450157)) (node (lf 16040845519) (lf 6493992579054663139336) (lf 16040845519) (lf 16040845519)) (node (lf 3211543) (lf 7231871364596804927524) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3457353) (lf 891820483728162884) (lf 1597587)) (node (lf 6936696433977169445004) (lf 810731501850624024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524279136309) (lf 8265096220299510841420) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 6493974566855176880140) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056197) (lf 954848888949997596) (lf 12148056197) (lf 12148056197)) (node (lf 6644342851) (lf 1103483073842315286) (lf 6644342851) (lf 6644342851)) (node (lf 1062978719843958954) (lf 7453277320681902964756) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013723795) (lf 94567329103916) (lf 12013723795) (lf 12013723795)) (node (lf 103915728511147) (lf 1008905279020531764) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291233317385855918090) (lf 7305541231908302716936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 134156258083004) (lf 8781559988681230073878) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 31338296188951) (lf 128649974513675) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550856883) (lf 918836585276473402) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 7231889363602151653384) (lf 6107586627) (lf 6107586627)) (node (lf 3440925) (lf 882795692287361060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 1318945) (lf 83569595121688) (lf 1318945) (lf 1318945)) (node (lf 32439015923739) (lf 116556286443604) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038159) (lf 792710505600253964) (lf 14967038159) (lf 14967038159))) (node (node (lf 647179) (lf 9060286475) (lf 647179) (lf 647179)) (node (lf 11208532105) (lf 819749696892747820) (lf 11208532105) (lf 11208532105)) (node (lf 55530236715075) (lf 1103483074781839396) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040943791) (lf 909808493958610964) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980732527781374738436) (lf 98965375615028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488437388) (lf 98964100382772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920104516) (lf 8781316786604770230280) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3227907) (lf 7453313352777456877594) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 112158239719431) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 6711476288) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916693) (lf 7305766411889671651336) (lf 14295916693) (lf 14295916693)) (node (lf 3326247) (lf 7305766428382346068006) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 1008894837687255184) (lf 1008889886126374936) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12685107381) (lf 128650914381924) (lf 12685107381) (lf 12685107381)) (node (lf 6778806307) (lf 6272568606372032331796) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187857) (lf 963853892201398296) (lf 1187857) (lf 1187857)) (node (lf 1515657) (lf 954857687056285740) (lf 1515657) (lf 1515657)) (node (lf 1630279) (lf 1103489672657010736) (lf 1630279) (lf 1630279)) (node (lf 1666396739890462770) (lf 6493992586751244533782) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 963872583899070522) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 100063611715638) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 7231817306008113594376) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 7010591498306157215776) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 9060679770) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 30239992635415) (lf 116555078336576) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038163) (lf 5903624713299868942348) (lf 14967038163) (lf 14967038163)) (node (lf 3424565) (lf 7305793452179133595690) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 882806687403638840) (lf 1106053)) (node (lf 103914654638235) (lf 702645111464624152) (lf 103914654638235) (lf 103914654638235)) (node (lf 135802505322663) (lf 8053882944) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159665344664) (lf 7453160222693544607756) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 1663115) (lf 3506539) (lf 1663115) (lf 1663115)) (node (lf 8338730055520019054755) (lf 918820090991345692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 1103489670241091596) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098538) (lf 7305631310497920057364) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812111379) (lf 85771236081692) (lf 1812111379) (lf 1812111379)) (node (lf 8633913990596238000266) (lf 837768494790950964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 134705073340496) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 828744800177422358) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 123151745286151) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 102261427011642) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 738665111048454152) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326231) (lf 7305676355290286866468) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3244363) (lf 909835981749305414) (lf 872488965)) (node (lf 8117414155484147122316) (lf 810731503863889944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953542169) (lf 112156897656908) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738461) (lf 7305631306099873546252) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540137507) (lf 85769960767516) (lf 56628540137507) (lf 56628540137507)) (node (lf 13356277955) (lf 134700241387542) (lf 13356277955) (lf 13356277955)) (node (lf 1941709) (lf 7231952420594004721684) (lf 1941709) (lf 1941709))) (node (node (lf 7748434236364146507923) (lf 98965375156276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915460059277) (lf 918833288083767348) (lf 103915460059277) (lf 103915460059277)) (node (lf 129206375243971) (lf 5682263782215928414216) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040845503) (lf 6493974574551758274586) (lf 16040845503) (lf 16040845503))) (node (node (lf 31337759285257) (lf 8053587979) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824083) (lf 963872582892437562) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 7231916385199915925512) (lf 14295916691) (lf 14295916691)) (node (lf 3211553) (lf 6789167522324991524902) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 53330676293657) (lf 83568924098584) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414162721943142426) (lf 1008923972329013334) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 7453313345080875483148) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647215) (lf 702645113813434392) (lf 647215) (lf 647215)) (node (lf 1450151) (lf 94562832351276) (lf 1450151) (lf 1450151)) (node (lf 42336097181701) (lf 134701180911652) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040943791) (lf 5903651740395191353366) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235091) (lf 100064886784054) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 7527109351664846848054) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 6124994647185017716744) (lf 130305886871749) (lf 130305886871749)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 1008922873824018516) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759972) (lf 954875276826345536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 882780299124572168) (lf 14295802005) (lf 14295802005)) (node (lf 3309867) (lf 7453376409769309945894) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 1335331) (lf 1053925882802782232) (lf 1335331) (lf 1335331)) (node (lf 12685058205) (lf 1103464381204840456) (lf 12685058205) (lf 12685058205)) (node (lf 128658095751330) (lf 7231799298206673846292) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 5435957261) (lf 83571944243224) (lf 5435957261) (lf 5435957261)) (node (lf 58826892337187) (lf 1008900882584829996) (lf 58826892337187) (lf 58826892337187)) (node (lf 56630151028807) (lf 1103486374658949176) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007219) (lf 7305649325995941199894) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 102263642062906) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 8265105215404137693238) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 8191047997842755108872) (lf 7449747535) (lf 7449747535)) (node (lf 3293453) (lf 828750297735561248) (lf 3293453) (lf 3293453))) (node (node (lf 85772310036618) (lf 123154362843232) (lf 85772310036618) (lf 85772310036618)) (node (lf 93694038668630720082395158) (lf 1008923970718318656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038103) (lf 6493920523659648335884) (lf 14967038103) (lf 14967038103)) (node (lf 3359031) (lf 7305739412282139934768) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8191246182614638837816) (lf 1597573)) (node (lf 103914386186381) (lf 774702706844860440) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361651925158) (lf 112158239719496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034122392) (lf 6272586616372495335436) (lf 15034122392) (lf 15034122392))) (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 1008892084880932892) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 1103486372243030036) (lf 4362543153) (lf 4362543153)) (node (lf 130307900137643) (lf 738671708118220820) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3422740499) (lf 954857688331354156) (lf 3422740499) (lf 3422740499)) (node (lf 26941055131661) (lf 963869282075672628) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 5682227753418909384712) (lf 1663051) (lf 1663051)) (node (lf 8121147449) (lf 7453340372176197894166) (lf 8121147449) (lf 8121147449))) (node (node (lf 7896026202252887867526) (lf 6711410695) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959873587) (lf 963872580610621498) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502292496) (lf 6789149491433807593480) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162395) (lf 7010591500505180471332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 999910174259544138) (lf 1409392645)) (node (lf 4228128799) (lf 837753097870065688) (lf 4228128799) (lf 4228128799)) (node (lf 11511056563710617616408) (lf 112158239916108) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332690034719) (lf 7305649320498383061004) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144912192639614982) (lf 85769960849436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624729795) (lf 1103483074513403936) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833871) (lf 8781478922788425629716) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801122323) (lf 954862086109429812) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577741) (lf 954862083894837300) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053955576194228362) (lf 6493920521460625080328) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15973728446) (lf 6789149501329412243482) (lf 15973728446) (lf 15973728446))) (node (node (lf 10330428900450345598984) (lf 8053653511) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1387139475112869924) (lf 1053944574500454458) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 7010591485112017682440) (lf 1744981) (lf 1744981)) (node (lf 3326241) (lf 7010591501604692099110) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87046201075363972919820304) (lf 7896125281440327368728) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911276715) (lf 123153356161114) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321437) (lf 7305793435686459179020) (lf 15101321437) (lf 15101321437))) (node (node (lf 1433745) (lf 810731505138958360) (lf 1433745) (lf 1433745)) (node (lf 12416589989) (lf 94564040310828) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289283) (lf 1103490771497566246) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941681) (lf 6789122477532624715798) (lf 1941681) (lf 1941681))) (node (node (lf 99516339658901) (lf 1008906381149601846) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 918834384642506806) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 7010438362724686807048) (lf 121509793800333) (lf 121509793800333)) (node (lf 3547567) (lf 6789149504627947126816) (lf 3547567) (lf 3547567))) (node (node (lf 10805780617) (lf 116557561659476) (lf 10805780617) (lf 10805780617)) (node (lf 9002857885867424645268) (lf 112156897542208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 891787498379329544) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522861) (lf 6789194546121779052586) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205143286557491204) (lf 3457381) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3422871587) (lf 774704905868115996) (lf 3422871587) (lf 3422871587)) (node (lf 35738356244535) (lf 1103475376321282056) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 6125012668180596998164) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288604689) (lf 83572212826136) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 1053936878858616876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98530627489893313900199942) (lf 1103503966845255736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 9060286528) (lf 30238247673875) (lf 30238247673875)) (node (lf 1369129474381430828) (lf 1008906380142968886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989319) (lf 6789122469836043321352) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 7305793446681575456800) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 9060679780) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 117655797940288) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227961) (lf 7305766433879904206896) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p41829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ba8cec66104e1143e038850ea337442440851998d961cfa40ac8711029465e07d81b121cd452e1f590e69e03452c78083e91f89452e1f883e71e2920e640b88388f3f22fc3cf50d586aa03d486a831f2295452604480f50646010405047cd802a45243e65195822a069c0c4519380de102c0cd513b832604da82cd13b06051e0604a9058810f01ac04342bd80ce0af206cc78101b1464689180a4a2ef20843b1477b81b245dc3bd518f871603b23e2c0630f8946362498384a3171a2c4538886a2a7454c13042c1858203628c4c35b21a920d646088348a7f025c29f5183872203b232ac6550c89441e0708274904b0364883818a8eff03643bd877f117e22c43b18825230613fa2a1c0970a85461e037836901d9461628b859aa2ff0914045917ea307001c03e518187e2439a8bfc11d07e244ca3c1c03701491b1e06c878310e2227c363517d85ae1b823eac7670fa945e62b88063096245e28bdc06322f314542805177917e210c2ce513986b644e23c2c78501b145d606c877b117e1d8c03e517380c606b40c551718ece211a8aac1ad22a945be3bd80d8a2db0c6c1c050d9a1b20af2453c8c3114e1bba8a5c0a122961f328b5c355070945960319164a2d31d9c3f2408180c602028b3c1dd0465459601d8078a2c7125c1c251118cae1682873c063220a21c43e682bb001e0014873510580c61dac3ca9110858344141604813913a204a8b0d1090f4543b600a80d921da1d328afc8710fad43ce04a90f2a2bb01b42fb819c903b22c440e482b902e20aa863d0c72281448e89180d88efb1df406c50ef889a036487781eea2b744dc12c51598ece1dca8abc5a90c7a189a17fc08d05fd200e4618802a2ab018c07c823d04b206248a9d1090f7145461cc90c8a29f212c40b8778a29b1f5c8a5c8710eed44a60488109067644a28a4c8710ea9218e4618862a28f1e0c06c484f9186213a8a2c3990781450e1cc8452a2830e641df47c5a1aa1d2e3a587c4a27f012c0358105034a021a3fec1070ff9447e082911ea27b01b4203819aa277036487687d28fa322fc3e8513981b2441486a47c991621f2289bc7b90ecf22c43b3512f80ce44ba89ac1ad04b144ce03280d9220e0642898c0d90ef61d2e3a5889b8fc20e12400c8c510011d463e4875111361b0a3b8c77122160e020eac04d03a944be01c8078a25b23043b8512b8cf6438637790e110f144a602a80bca24f23043e95105a20a1f2288bc067222d449606c80a322471dec45f876ea24303d41918380a23f024402580bca1ff012c02682368eaf1f143e6874b0eae1d8c41490fea23b1dfc06c50ffa1fe01f288dc8b1104944663e688711051445e13e82bca22b198413a511381b21dec3a587e107011e4603280fb036203643bd877f0e961d443b18791222301e40018188a21f02841be910d8ee2442e46087e2a207440c06c510991621e42883c791220b22c43bf51038f02420c0c4510187061fa63ab87e8a1ff001c28047fd812208843fe478d917e1e3287ec065007603e40d690fb80f2434606c90d10ec51e9644e87a4a1c7438c3e250f983fe09b287bc243031143d645f87c48f4323043d050f3850e0c62410c8bf104143c606c90ef8f4243b6460877ca1d71ed412d50dd81b243743c141f9812607e2874c12503351e4e3c9889d0f95439e0c4807921cb1e34871c8bf0ec51e264608788a1c3231445250d7812a435a83ec09720f9437e1de80450549437615d90db8eae1f32448c8c3112143663e680d90eae1e0a86bc3710629435613e82baa1a70df406c87e121a322fc3bd47fd80a602f20fec09303f91d7e3af87fca183430440050cf832e108a866c0b10ad9432e0f5820aa1930f04863c8b50fdb230c3f650c38e12430a862c71309f2179a861c3a707b11fde46287f6a18323143f550bf8e0e0ea40b383d8a17b169c2e243f9830e0fe2454c8a90ddd42ee3d78851916e2142430c861118a1eaa3cdc1870eb7189c431875b10b617a23aec75d0f351d863b088610c4942e64348877101142de42690b5918a2182859c1eb08ad42c631390af8dde219445b88a8a15b179c4268859918a2162855c46708d20ed418950a987821fcc3ae88550b89429e84f8704a14b1ebc3f7c8b70fdd428e2d48626a1431b64397509f805a00bc33b509d8c6e02c41348234a1370a541b98312a1330dc4188509786de0c4a84ac5a50b85424e233846b012a0a1c1b88312a12318142ff8136a11f18bc1385061897e4182846c0970b0a12fc2a1508b838604940b8508987021f1445f87e0a10f11c4235480d917e2032284c0710a110756035810b03aa021a842c827210722743c9508188de0ea41eb507f8c0e1c6c0d1428b81ca03a4019428985120a2c382450780e21614283507d8b0e150a83dc1e10c3d41e60e4826ca0ef163c0765075825616f2839c62f0ad141c638c8c56a0df15c42cf506d82160724137506b821601ac0ef808690db22fc4365069838604940b950678c5e15b2832c0dd04e5418e57484711735418604b85850a75417e03884b70a11417631b84790e5d416e31b872ea0b30dcc18a5057851a0c4234cc5250d31415645a887b918621ea829c62f0e5d4146292862aa09f04d40fb504d8b6a16dc019504b873e11fc2285049851a0dbc16450478c7a41162d48624a087165c820c4f90a31) (ReplayFast.packedGroup 6 0x24408380eca4df1cac3968562a4db015c05f526b889a1222934c53f0a8612e48334823a25a208a727c0fd01e203ec72752678a0249968bb807c9c9b0d641b28e4c8bff162c2ff904f04d21942931c78d0edd49861ab84970905497e1ab8497228e2054241525d8c6208e2732d17700f5398673286871cc1496e02580be9e3f3c0478f5259825a08c292bc3f107d6403a92ac0930c9a03b401081f6a4a71aec2b552518e321cea927c3e90311456e24b823f22b5493612483f10311492e2fb81a2a34b03dc021854d0149464602b9190a1bb022c0338361048a437281fc675234940e681c85750afe40da81cd03f0ae640e2924c1a522b9491e2d491c10bd5491633b8704a48718d439752418e361ce291fc10f04d948f626184c10e0948ee41584fea1df02341ae90eea47311dc1eb5059811a0d742269058a46f18bc2b1520d87e2483291ac1e104e948ce113872ea46305dc31a8234a45f1934916c6d10e711b0e34386c2a457169c312522984f24594913d0e3057548961d383d6a44715d441952218e32192c39e521f806e145c2a6807b243b4564051521b8eda212c2d05219839609b290bc6b30d5d485636a8738a4271ac439752118d62483e36586aca2bf0d6c13e808d00ce457a906c1150312482e3ca90db2311482603680eca40f03c401b8078a40b0d7c88e5203889a09140f7520188f21ae41a651ff895213fa8fec6cd01d947ee35b872ea3f317ec0d147518ea2445a8fbc5fb033a00bc28751f584b6028c89687b6a3e74654274441988321044382507786f241da8f8c78b0ee547be35886aea26f44dc12d51ed8b16143a8f5c39908a147a62a680a2a3cf16948e647538316420c3a951e5896e13928f1c03109cd47862f08190a1d720cc87551bf90161bba8afd14721b6457c8df51df87c212428e5d1cb092147762fb81a0a3b71abc33a82b0a3b312dc28751d787c244ca8dfc2bb237e0c0a3ebc0fb06a6023418f80370fad47568de8302a3a718cc39751d185120ac28e7c76700f947363ac87eaa3970de439c51a1906646828e4c7190e710d262c680ec868b0d243958344a38f01540838341238b089c05e51c387d61e4e8c4879321ed470642f88a4a37f0f848dec44b092146ee3b38080a3731d9c03c475f8ebe1bba8dbc4b709d146d635a834aa367439403c51b1844e08a439751aba3261cba8cac4bd09761c128c9c055068646462b080c0a30b0d0c8d5517f848e20ca8bdc6b7018145ce03c90e521ed45be2b0872ea2c712441bc91118e32192c39c510f86aa41fe07a8041064641fa87ec5a709a6170a86cc1ad21ed435611090f8884b1f2415d441d883a1bf4212508fa232140283fc089221d231604490d4918702248c848c180ce4362160c06705811f161aa87c48eaf01a43ab48bf847a43f245bc0fd230922c62ba9110915f0d5c8b148ad86c245fa455c637211d22a611e9194914708f48b948a18ae645ea3c1c0890f05227e036907e80fb018c03e407980c601e203fc06300fd01ee031807a83df022c0f742bb80ce0aea052c0890149029e04480a68603023418041f1811607c20f9c08b03e51406034850081430224050452d811e14b227fc06909fd141603485048a0701a428142bf80ce0afa161c067058506460328190831701940c5418d80ca06320c7c065031d062603281888a57023c295452f811e14ba051c08901450c0e04683028a63023c298489d8396464a444c8b7115121f645b888890bb22dc42e47fb916e1fea43bc8b710f9048e4618122907b230c41e47ad91861eb23a7c8b10e9d1ffe45887fe8f8722c43e1478b91621e2a419c8bf22dd1d2645f8748903722fc419481990362062405c81b10151fd640d87f48fbf206c3ef47b390361eca3cec81b0f3921d643b887490d321dc434485f90ee217a42ac87710a9210643b8840906321dc41847b190ee1ec244ac8a31129222e451888a907f228c41f482f914620ba43fc8a310fd1d664628758911f23144474885918a221240bc817114121ce40b88729097205c425481f902e207a438c871113d21be44e886e8f7722743dd474d91821d323e0c8c10f811bbe45786ee914b22b4377478791561bba3acc8a50ddd048e3c38122802b1d6400a47558eaa00523a9c75300291d3e3a780148e9b1d3400a47498e9200528adc0f900c6456a8d7c44d048a0d74241518980ce462287bc11d00ca43da8d3c23b234d42fe23790bea137025484d5097812a425a84cc095213114ee04b853a818b024406240c1812203021edc70907b50f7638483dc8a7b025c29e4541812e1502164c06f05910c6604a8318862302541884313812a0c4a18ac0950629415e04a9056862f025418b419b80da066a0d0c06d0341068e03681a2817f024405f40bd812202f2061c0910185067e036819e833b01b40ce45d98e0e17621ecc70907b10f7e38483de87af1c241eb504f8126413a0fbc09303ed07ee04981fa8a1701c4285450d80e21432840c7092101141e25f8506a35b0144835504980de41228d5c3410e5d46a603681cb0335456e8ad8078a1d301b40e190e8a34f022c08b820103dd46963398032a25f1fc43eec8a30fb9442e07d912ea1f3041c136423180da07240cd422f84621cb411747d786021f5c438877721f202823e9d10b0fa5468e35d8562a343210c2cf519f8cc2)) (q (ReplayFast.packedGroup 6 0x9341b28488a29b0d4c8a653a3848604740c853a180ca092c8a3539f820e085405e539d8b724e6e26387048387070c0ce53998e6e374424b8484a72f09240c847518d0e1a4c3a8539588f208d492e9393824e07f29c8d28b26f94e3e44a8866956349a48394a67911e1faa49fc19d084d22f63fa88bd0e41242e485893f142e0514558493f82820524533490b94662a140a18b3c91bb235c475814911b9240649f8901028a242a49fc143028224fa9c6c06d033a009c07650b1873e07ac858538b8c4e2186430820ca6d7027c9b553898b664e1e38e8704878713642e5885310ae21fc3fa867f0dd60f0a9c2c4d9270719ac33c53819f0e069c796537f8dca1b9c854537d8c6219929bdc44325994de626a8678a6ef136495753758cd219e42a793739082220241dc66b10761a529b8c3ad02b60f729b7c66b10f2223c34a536d88f21aec05d834aa6d7084485d85c8a6d3015c0625021a032372c2899020a6cf367c7e085131f854d967db8fc50d263f2a9b1c66b26c319ec959d2b311053e361f48f8ca6bf213442c85e8a6bb11f439d535b929e052448b535990ee20127c7cfa11dea0fac7c75357827217129aac80508a54d4e9a98e190a8e384a9a9c5490a963c929a8c35b10653a1604b8091005600643598e84a69f1af439f4f3b8d623cea9a6c4db269722949a4c8550b854d1e31b8568a68b1c643284e839d223a0c1018df89fdb18bc7f653438fda45127f6c6b71fd93a16274856a9c1325cc742844d1c114d0633d933f90fe1fc299ec39702820f02939c39707811b1e2be86c6913749cc44d45239d12080c6f845218a42148c8764e098122024c7048e84a6771fb48a04fed812e02442b44e2d8cd619ea4b9c09512e638b410182051d1938b64b98091012a37d41008e2c921b19ac17c86969207149431248ed9206243446f814911d924360a181411281240e46c8903028a24321fcc71707f13ee63f9885525813c2617c85251fda3c241f88fb8a67319ac17c93378a4a1a6a999c5a7028a42a2992c3c124631fd442b520f8122009c00c8093246208ba76bc091012a483a735c5a920a1382699283f11cd63b5c1038e08a65718ec39e53278c76189a4b0c961004e068c071849113721d1c91089fca64b02440498f331cfe081c70e520f8d720d2a79ac2f908ae1a5c740c895100d388e43f867892e7024404a80931c3e3cd41038e8092c325cc01381a31c4611f4910874312c13cee04b8095241d388e995933301c6124499589731c464cda742c091012638ce71993269c47009c0cd81a303d6184404880931c46036c1398f3b040e071c7424e33a64a3a4c1028e32a66f1d144ca533590061fe2993d3271e7546e68dc87b8a6671d1448353318e862672995c0272656066a997c091012618c4133823492c3267423f8960a65b26e43a389fca657024404981c7039a08ba4b9c0270336068c4bd861112e54ca636586e092e71d0c4b953279d0a081c71153258402080c6fd53238e321cf2990d0e503114c7e02b80c0a63b1b8c37485e685270a4c14a8704a6371c1414a846aa63302341a99146a62f019c13c87488a071a1c2815315823a2092989c08f0af620ca988c361049a4472987c27905494c36084833101814c2e23181faa61318bc2ab872ea60f043c07653059d76145c75b53038b1a1432980c28706213fde7fb92ed201913ee08e824300ca1df488e91330e9a1f2427d82c2a5ff013c04349cd8cd619fa4ded2e701da024c23549bb937a26ec26c89cc937b136c26989bca5fb15242a38dfc9d67112413684770e1209d431887190c96428439c4eaf90a2224a5c0c6690ce22e02754ceaf1d661a4c7544e659cca13fa97dc58d0e714be60838e0287fb15cc28a92650a050fde1fb86e707f94bde2618508a5eb00dc2a480a2a5e71884295514d863e02848a682fea5e3149471352ef848604740f752ed86d61242975d1710b394ba68dc8772a5cf02541b880eca5cb1acc35552e38d720302970c13303f94b7e3a68764904b01944125161848607bc8b0818a8fab1f5417f52dd863e4b6e13e82fea5b3017401952d781660d2a3e9c35306fa1f4c17f430186a609ec18e8300a5ab15243b8c3230ee20292969c12d03454b462fa92cf8b16143295cc58525714b361d3847707b14b2e231837109214b262319098a58f1834272433f867e042406052c58c6e02ec11c52c38cd219ea960c5a50b894afe4428878a25719a489552bd82be0f620bdc62d0e5d05d60bd801b02e94aee85d820ea57312fc284483b8cf221dc44944ed9076154a271c4e3003e13b295bc057256b156425c84e4a5671fd41df52b1875211aa957c84f10f619e4956c6e90b854aae1d483dca553065c38e860aa54f0e9c1ed52a5911e1f62951d0c122894a8638e819708414a7e1859086a53b2144402483b911e20ea94dc08b011e49e42d3929990ca4a5e42885c4a52b05ac2ec51838712460a949c4710e5d4a4639f928f8da61b449458664a51b1b4c076528b84d203b2944c16d07b94a1e0a4820ea50b1f7c194528390021eaa940c30b0d5549fe4008456a4fb0c2c232527b8732115a92bc28706253f46047808d140d3c7e12a820c9e033c7c78092571fa1281e335869a935326a43a28a06a4f3169c315527780ce20a488d90db24eb447400582bca4e7023c2be8832a4e3) (q (ReplayFast.packedGroup 6 0x1c8445d875d1396235408f8ecd2822077447981bd0382482c28884f300d651040248de700d64e62905c23d13f227dc3868721117220bc27b88d500d60184a1e8dd90a3a1a1c0808ddb05d636dc1aa80d910260d5411e87371b9a0fc424b84869d9b50144fc89f70e1a1c8445a884f1396047c0358dc70a2237042eb89d78b96275a6a6c3d10e5d272e08f8d4d139601c4035861f03ba370c9f9942493973b3408f8d4d280a01c44e581dd27e650a24e5c9f511e6272c9ee93d4939727e417589f70e1a19a439088b5117221ec44593790d16272c35e8ed58d6e1b82492c47912493b4e3a289f89d9b047c2ea87071a9a5014038806b1b86374c0ee861d0bb627d426a89cb0d6e482c3974d4d823e34ee2eb93ea85031fb4939411f9a9a047c038806b1a8e01b473c940501ba0a0447981ad04ea3a5a140d405023e01c40358d471d9635344fc88d50a2e03f40378ea300c2069469d860f13c60a044fa4d4d823e01c40358d471d96145c07e93f1004a005c760806b00e2351c0368e791d9a198474b81ad00de3a8c47d8d4d0c96186a6a6c8c700c2183447788f505031c3c39088b5116621ec42c931d0bce19f42d585ad007609e496f9164823f047c28a82811a9a3b4a74cc68713ed353628a8ebb1d3e0baca168eb08503047c289851500da009400b82811da63b1c3308e9901f2416c6a68ec18c2613a26a6c06f1d4e01b473d88ef118e23ec27c85df0bca13d439088b3024209fc1b183611daa1cdc76042818c1a4fac763411fa80a01ac6a6811f0502009400b8d4b27e2353e30784e88503176c03582810c1a352c69dd3eb27e10a06035806f1a7601b469a8d4100c2235447989f91a9615cca2382812896353c4fb86890e4222ec3ae81c105d634fc4cc849728890a0606e806b02020a02a23c06d00d634d406e823d050309d469c411f80d63534a23861d00d601bc69d806d1a6a350407486611a7208f46a593f10ae61444080811f09f2177c2f28281096a09fc044808f1a364ecc6a444b580d601bc69d835505d634fa140c06b00de34ec13c8281024221e4459867d0e4227fa13fc23d11810486140827f0eb1047e035806f1a7601b469a806111a6279ca2584b506c20fc488e91332236004408f81210a0a1a243429448896b01aca228d4e8967447488d8505002212d4259913307ea5122a25c68706c6447488d8505002212d4259913307ea0fbca24c7210eb222caa23c06b004a005ca2186131a9613a49f854458e6e350aa21d40513c613e44fb520b80de01c40358da500da358c0738021002e008c1e88171089211cc23c821d07c20c446b88db124164e8aa20c06b287f0b946cb543d80de01ac6cf94111b4550ee010801702ee05cca1cc709120150de41888baa7334e641758dbaa73301b40358d67047a01bc6d3827901fe4e64a1ac35500c21df48a393cd0e9a436c3448685023e048415d875902fe22cc39088faa73301bc0358da706aa01b46b3823d00c20084067858109ee37a415e87c70f961d34409811d1aea07f42259398a867504c7c1543186c24602a17c7ed078d3a7e1728e9ea85b01bc753835501f609e40368e7b28263a6482d823d22ca46043b18ec121ea1cdc15e86871da950ae1758eb09e23175c78881ad1ee150a680e94278a26405aa12c071203947c610391f0a84747ec79ec025002e139a712ce251e7a081471b4e25840e080471254218dda1b9c2f3541f835a3dfaa0ec07100da3b940d48e96a83701bc038806b1b4a0d8c1b08de30e6e373aa0cc6bb017615b2a0bc2792799505601280170d6e139aa09c1e127b950460ee85d70c3d4ff6074802527f9503e258852aa62b090c98a540d804207dca05d3a903f9502617586e0a80f0f440b08448a80b1d0c3a389b49a6f35a469c8d1b040634da6b4d4051a4208146b45405840e080468f540390f6500614f8680a7ff03740d282751dbd47c605191f1029d4ff635b86b10a7923460358089011e234469585591b894fee41288d30c1e231a9fcd3f31b854d7e33490c50cf221ec42d45c78e2e16949af85c6a4cf004c0029266a7ef19a433c53f58a2e3c829f9c5150a2e404a9f8c07127e2145428b8ec2a7e301c403593ef9a8e14446a24edf80da01ac76f417f830605fc87653ed9046028a9f5c025002e13a29f4d1650ec60ae441953e7a39a0efa9f1d2b325853b7e7368edf27c635049f2c1af1a694f8e036806b036a4f860d38d5c9dbf01b4736806b1aa634e40d58d7e9ce7008400b817308ee05da736ce6d037206b40d98e729cdb3b7c74881b11cd93b7e0d481b71dbd4f7e0db81a91e2d4f7606e8274a7b7005c01186bb05614b1623c92c4a0b706b40d98e7a920311dc82d48dd920223729ecd23122894f5e037806d09160ebc21353d580e201b40358f131b8606b47b948e791ee239c27c88eea7a701bc03683a70845470638991c121894f460a292c0a79f1da4413851509fe001c03d5261847e49829e6c3551181452e0d8914aa7971d5c15e53c98dfe1c0c14b53c786320c4c9e2c3af278711c423353c18bf64efe0e8819ca77b09e49ddc36305794ee62cd91cfa39e211a9dbc04b020a021a9dac58d0a11284650d8a15087228429d9c559276312e429d53af8cc209ca9d6c71b0e754eae05e80c1275311cc82d53a78c4207ca9d2c08d011636cc2318d748913) (ReplayFast.packedGroup 6 0x7fc1e98faf04f2271c7c181ad1e21271e08f85150a2612d40368f250496405c0378fd50afe084c11082eb1eaa393c801808b12db34ec27993cc896b009400b84e7004a005c4eb84b513da047c036896d0bc239ea4b6c4b5023e27b42bf89c700de01b44b68e7b1d4e092c69a8e030ab23b3c25882eb1d62023c69dc35501f601844ae911d034a01d488d94350a0a003c15b91329a6b1514a1580f1006e01bc753806106863a7a4b6c06b1a9512d64f68515138e01ac08f806d1a6a17842a2857f004a005c2748d3b00d612d40368d35049603a4030896d1a7204042cf8843262620cc6a480892766346a4b6c1e127ba18344b64d3b938e27b40358515023e03743298657246a34e24f6c9c7023e01c469d8ecb13da194c32b94131d2d27b6038806b1a8e35340368e79049615d407e8061004a005c4f687851096139c2a2859e9ce70eec1f084489c8b09e415d4d4d80de01c4751835505d63ab24f6c0e900e202240478dff27663b224f1c2f92095276623981f69397215c3fa83c6938f01c403593eb0bae25c66a08eb90a2a3aea4b7c7030dfa182a4b6c98f0e8a279a4aec0fb06aa20cc4128763000601e24adcd110a2e341a4acc27d1181251e14f83c712774cfc340490986b6445a462c0fb00e201bc7c88e4500760c8c974878283af075c010801707a2088c0b848c38c5e13923f1cd710eab11c40fd45e78f821f8a290c2e51b2913de35c872e86870d5413c83231186029427b87730f920af210ec06f00d60d541a98d9a837b039c035802306360c440de8d23063a349a0dec31f064636320bfc025002e1c1c274411f9396047c0358025002e05fc0de8de70a22275c6ec41bd823e06f44e5817f0cc2197c1a18511043a0774309851100d64fac6e0421d80d6009400b8521043a275c6e0452180de01ac012801713ae368a10ec573004a005c10e8001000a1d5429085d728761392290c5e700da01ac0308021002e35846c1872f047a04041e88e730a4205c41ad9407223a0f84212421d843a1d5669d87518ae601ac3aa8daf06b61b649fe8ddb0ea237523aac0e700461ae43588312843b179c397821d0a41179e01080170e12179a290c0e700d6008400b802307a239cc0b885d708f211cc1888dae843b08741758520843b15cc081821d0e12353210ec27d06b60234036806b0042005c0bb81710e0e175c3978d61043a501c6b783e109f5179e38381768a4301ac6db8c810bae39cc3974343837a197c08f89cb01ce01bc03580610042005c0118c8d1b4e371c0ee85e70bae375c1a1872f07a205c40ff847908e6501c115831107c234cc6d9804305d623146dd434382fe272c035811f037a371c2f385d71bae12a4306806d1ace19846c4823d03ba01bc6d380e700460d0c35d86b306260bac1728db31b76365c046827d063a03fc024943509ea248226bcde50a9634ca1a1c9cb00d6047c0de8dc70bce175c6eb860d03ba19846c4806d1ace03a4012853b1bca1d540b6834311d2272448481870e3625621a1c06b01d2009429d8de5011e01b46b3823d00de369c06e8061002e135426b854b1a66086c19f80c11aea36ec1a1811d06aa03fc6cb89ed04f21482484c8e913a2272449d81870e1e256439093d7116a4d0c4b6475581ce0374035801724aa02fc6ba8d330406152c48445e780d60774646865f1ce61cbc9f58dd70d6e0b0e4dd89c709aa27620bfc9cb00e201ac6ef817f139601ac0388dc3037a37843308d85023e07740368d630bb6186c2eb8dd30586179c47d89ef1296061c2d489630e364f5c4bb91450fd621648628a048bcf1c3c39088b511661fb442c85e70b5223c44a38187228a25744b883f58e364f5a161c06b00e23784a0d810100da358c11e806f1b4a370c07380dd00c205b41e992551b2a35c40248279011604741fa870f0e4222e4459888b10b2179c2d585a90e9e1d54478911d21b6061c2bb82c3095b4c7434543f591f6244c12889b482ff272c0358071037a05fc4f3860d13b64fac6e984d913fd05fe4e5806b00e2370c0de8de10cc23614080811f03ba01bc6d2806d1ac601844ad83e107ea0fbc1f887211b9e22d445c882f0a36192c46988ef28361cdc6f1857712de229c256844907a63654024827902fd25be34189e492b701ac03886611b0a04040368d63047a25bc6e7806b00e201b46b180210c96506c39b873511a6256c6f193d70aee07f4899811d1ae125be03580710cc23614080806f1b4a01b46b180e70042008c23e864b12b64eb438d93d712de07f46b888ad089a15c46d88ddd0d4a0c624e5c1bd023e5014038806d1396145c28989e30c1a184c81d8f290cc23e140d688fb11de1c3c39088b310b2179c2d488f093c7144c28b84cb00e201b40108017285240ec79481dd0cc205dc0b98f8507a607fc07c81ad047a278c7da49cb837a047c0388025002e272c0ee861309d24fcc80b49cb823e06f44e5920b91f61d144714f1181f201b47928faf047a278a766cf770a2a3dca4fbcf7f0a2a3e0a4f1d13722c9272e01280171396275e2eb84e8939701c403689cb0a2a40c47908661283d272e81a8f250cc206b47c141bd823e501403689f9139627dc27c870d13c61c8445a884f037a14542898ecd13ae187c47993dd1e21275e30789d69d9b01b4a0881dd11e63c940d69432837b50144fc89f70e1a)))) (q (q (ReplayFast.packedGroup 6 0x3b4c4cc445b81ce116c2484755a80a23ca34ec23d01f23a8a2cac0dd0042005c10f8755017913368ac910a819f01ac038806d1ac6047c6e180cf099a361411e8115034e062c88487b91bbe0404a02825b03fe081c697806b00e201b46b1823d022a069c0c587950fd2037400b80bd0636165434e8db08b2b0404035807100da358c11e8115034e062c88487b90f1e449c0378da5004202341ad827d104a0bfc2ca844b04b607ec1008d708d3b037400b80bd063601bc038806b1b4a0cc46dc835501fe0e02290c2070a41178e06e8017066a02f22eec08d04fa1d32290c0f301451336a09806b00e2194c3308ddf1bc2133446985dd00d601c40368d63049615d40378da500c20d54081878510e6191a266c07100d607840368d630cc237841258ddf0aea045426680dd0c1a14846b8808b0bc60bac6dc810322660f8475945e380d601c40378da506aa17761758db88a4301ac0388ddf03fe01bc6d28061042a34bc044803f01ee4fac6e991e905d61dbc6dc8355106513360f084b581ba09b2257c021042e116c0fd4489804a005c31688c2819f01ac0388ddf096a047c0368d63022a322406781a5030e069c0c28d850cc619846f08575095e1cbc35c857500de01c40358da5099a12241aa83631b721b6c6f144898a4201bc038806b1b4a039c030802301b244743d288130f9246246d883110626112c34f869d1bba378c9d384891ae2118c6e7452181ce01c40358023011a023c6d88ddd0d3e0c4a266c0dd00e201ac00b80f722f634ba257c06f00e201ac6d280e701ba0184011826d044e11cc23c8d2f0622022407b91391b610b0e9a8876e819f01ac0388ddf096a01b46b180cf0586198c3308de10496178c2ee857500de01c40358da500da358c6e18c8901ce037401188fb095e1cbc136847708e611e410b8449062235c41f087931b6112be463807100d612bca0a8dd2895f01ac0388ddf023e01b46b1811500de36946e18061008e1c8417588b31b7204841aa8103223a440c3a783ef095e1d62161c0cf096a176c30d862d023e01ac03884b50ca636146ef81010586322439786b711d250549fe8dd30a8e3772067c06b00e212d46e1861303c2047c03580711b86033c25a42c380d601c40368d63047a04540378da501ce0184161825b0f721edc88487a1115249341f08dcf0922112c22d91a71ae10b0e038806b0585033e0358071019e3612161c207099a34ba067c06b00e2322416186b70c5e1cbc2a2806d1ac608f46ef8653022a01bc6d2806127d6374c2b684cd019e09e429044cd81ba01c40358021002e07fc10087e30179033e023810104b61ee43df878b1096053c2cf84cd019e1d3a4e3c20723e90b0e0358071004a005c27282c31ba5235601f80f323e112d603580711bbe047c6e184b500da358c0f08d851d4e195c2ba85dd0bc6040408a806f1b4a27e44e380470e4222cc09088d500c227d426a84cf0b3e212c00a4ea780e201ac2ed80e90ca237824e3c721286e146a25ac5db0c390f4e31981d78b66176208fc3d3096a01c40358f7f096a0f4c75381d7023e18ec038806d03ba271a6d1c07100d6351e6c18d890a22361269dcd330a2234b23a8cdb70a2236ea0ebc3d3096a047c038806d00d601843298d3b1d96404c0eb8dd31b0a358c6a381e10496377c86a85751a5e022407b854d05d636e41aa91a083af3b0c6d1806b207a35146c181d70ea2375a81ec4a90a2215fc7618da300d601847538eb11b12077412585e103ae435469982eb1b7640f441585050d0e1b646f4503d81120d5407a8784a0270f4c25a8f9180e201ac7bf4ecb87a612d4038806b1d963dfe6e18dc10a22371a7aad30b1ad93c46127863b0cc93b2e08f863b049e12d41e98ec30cc93b1e2ed861a9d87008400b862d0c623a9c0ee81729d6301b40358d611d5b14446b34ea780d64fc46a54da380d6008400b87090e0e31d40ee81769a770f4c25a807100de01ac4f6cda50faf368c2888da687a701c403783d31a76145c7ec87d71a76145c1e984b5023e18ec038806d203a3b2c4ad81dd13da271c33281d783ae1cba751c1ad1d3f44dc03c49ed8042005c2ea81730c62187a3ebcd3b0a2e0f4c03889ed1d3e1f5c13c82e51f693a7e0388eca93db34ec28b89ec9a9b1d8c03c47d783ba047c17587d70e5218ec038806d0cca271e30f89c70c391f5e69d851707a601c48038d3b0a2e0f4c3eb40a5864602923ebc0e701ba01c400b80230d621adc35c86d927fa0c4c0609037207a3fd43eb8e629a770f4c25a811f00e2404c7618d0703ba34ec6a68f7f03ae198c397807100de3f4c07380dd002e008c36f86b10d6e1ae436c93fd20020c4c0609033205a3fbc72f827d0faf1a4c3eb4d4d80e2404c76181dd00da3c8431d824f035a35342ed861b0baa19926a6c63b0042005c477860d26fa05ca69dc071205e07740368f2127ba27dc32b81ad11e525b6175900287a70f4c69d88e7096a144c28a806d12da3c9269ac3e1058125b603b83d31a6a1454289811f0afe12d4037824b0bc2234c17282eb1faa3ebc801827912d934ee25a85130a2a3b1c0ee8d358a2a27b625a807128510f4e28a8513096a01c476383d303ba50a21e9c11f0c7601c403683d30c3e271e2e787190c150f4e28a8513096a01b4792806f1faa405c2ed8021002e194c306817302ee) (q (ReplayFast.packedGroup 6 0x9e427c82bc856b04e40358d69045e235a067c11f019e01ac03b806d056a357428a93de856b047c06781a91f220ad403580cf023e06a464181391dbe069403b80dd1b8e15cc9ff826d091219846e4824b1e7a1514468942303fe01bc0358d9f01ce0184011822708f211cc695831101ee028c1618dac856b01ac067811f0352320c09c8edf01ba00fc02380451a5637046c88151238e46aa067c077023e01b403580cf1aba04546e385110ae6370419e824b0bc21b7c6da84b500d6033c08f806d1aba371c03b85111b820cf42f085930f1e1e2415a93eb00d601b46ae811501ba16fc0a781ff04e62316306861311dd1f0e309826c8dbf01ac0368d5d00de367c012801706aa040c41293fb11a21514272433d856a033c035807700de367c0368dc90cc2501436f895f067a107236fc06b1b9201b46ae806f1b3e0fc419e8dbe8b270ad4067806b00ee047c0368d5d022a01bc6cf924d1b7e1f546e48661280a0cf639b8e991b950ad6067806b1b8e01dc2b9811f00da357408a813901ce037403081e51afe231c11e8101280a23cc19e91091152062c27885e11b920ad406c87bb04b607fc10092551ad90ad6463806b00da357408a806f1b3e01841aa82b51b6a1d3c25ac04505c6364219ec06b00da357411e806f1b3e018401087b9223a096c1b0835b03fe08046df8f551b59033e06780fb00ee14547fd80cf01f203c403b851501ba01c400b942919fa396476681510dbe1cbc19e91c482a3009400b855f13e9033e08f803900f21d8c3c6876500ee145408f806d019e12d478b811502a2164c33087d5204d164e08f80770a2a01b478b81150f1244b401c8025002e1f0c2c984e48f8715142ac87c31cb1054608f80770a2a01b478b811500de3f1c3b287890ec600e40308025002e408c04784b1262e17747d38fe927d616fc2e984e7029e05440ff83bb0bc64f6c2b445938b7e164c0a744b580d6047c09c806d03ca231c3b1878d0eca01dc28a803900de01847bb8f171f8e22a411e8115031613c427a84b50e991f5612585e1031512d615a8832819f01dc2898515202d01de03880cf00ee12d49f9901c8f87028c2c9c1ff20c912d608f806d00e201dc78980cf035200e480e80fd1a9a01dc067811f00da01c478981a9022a1f5480e80fd0f6e198480f824b0aea12d423e866319f6037400b878d0f3e06241f085931fee112ca0a872f095e11cc2388f4d017a4bbc1028e548b2701c40378fc300d60184011837b06aa20cc046808901163f9472a8f4d05e20cd496444b580da01c4789806f1f86018420e900d06c20fc4465910283df03740128017017e13940ff89f880ef35c408f80cf0faa0bac01c8071027201b40f082e50b2606a403b8f291e163bdc4628f1d0f86385425a81ef042a045c76c47c380da01c403781a91dfe078401c80dd00c2022419187a703fe05048cf930f1e561f0c2ba93108f4f0c8c13c835501421dcc3e187c9261e39cc15d41ef80da01c40378eff06aa05fc79481e101ba018400b84b5042a07bc76c87a70f4a022c12287e901b215c41c08f270636156406041ef80da01c4073802303fe085476c8245240607bc783844b06220ce446148c580da01c40378eff05ca3bdc13c835503c205fc06e8025002e369413683e103fe0aec3e3912d01423854461856109cd028619180a08b27033c08f87d505d601c46b882e503c200e409c806d1b0a03f403c87630f1a164c6e78f0b022a49347ff94131b4a19841f09009049606222c9c07105ca0bac01c813900de01b477f8fbd022a01b4038806f1dfe03f40f088c700c201e43b1878d1ba63f3c1ab82491066164c2b888e9118a15647eb4dd380da01c40378eff03c23694a0983e10cc206241258fda9b9f03f447d835522161dac3f487450709369607380dd092209b422484732555361606787d500e235c40f088fb09960bac0378fd9200e14641aa80fb105e22e417287211f6a1c4491441d78c3a18d40eb4d718faa033c08f81e11ae206a49054d7180e201b49fa8f28918703740f0941304da198c91947d580e21f547b988c305d63da2697c2492861230e08f807100da1f54772811500de3d8409c80cf283a008488583550ec61f443c6924d1ef6230c0ff8d2f1c6e389498581fb1eca112c96e4d2f823e033c3ea8071118607fc09c941d00de3d84885876b0fd20d5407d80dd002e45b405e48c380e201b47728115027250740378f6122161d943c48039029e16fc7c28071004a005c28b84e913ed1f5608f80cf00e201bc03680f903661f544618d2f047a3bfc785940522161da43dd84a304c534be067811f036603e401c94051d3d27e62df814e91871f5406780f9023e00e4038806d280a0bac4618f1293331e343c488a3029e176c469c5bf0c291f56067811f036603e406e807100de01b4010801703fe081c10088d31fb23ca47318f59047a02f40fd831b0896266489483311f6a3fd48b2827906b61f524ccc02103f6112c03680711e5201bc7ec90071332442c8c0876320561f4498592db1fe9234e01081ff023e033c28b81f711a527d62e984e4933301c4010835506c20d6c7ff930b1fc1234e10081ff036603e403880dd00de01b403080171c4a3d047a68ed91ea602fc11e85591eae0bac04785711e8e442c1aa90d0918708f475147e3a80a24423dbd4050f27) (ReplayFast.packedGroup 6 0x187a0c8c6330bb1048608f812103520642090c11f00ee033c0f781210322069c10e834300e201b46d1866104b20cf637a86f10c15096603580770242047c0f78191034e08746d1866104b23764161c5111bcd096608f8077019e07bc090819104b2069c10e8da30cc604541a185db067a15fc12582c301ba01ac39782eb0ea209b4461835508ee34ec224808901ea475a19ec07702420b0c067806b05d61d441aa845b1a76022407a86d900ee0484161824b023e04542bf80cf03de06440d3821d0686176c89983ef00d6018419e86870966281222dc0dd002e4b8a12cc1a7043a09646d1434380d6186c3838da30cc20d0c2888dd90bc209644f0851101d203740358025002e272429d8dd50a92188469d8d6f084b085405f43438cc203a403580250042379c6eb85e113c209644e4853b1bca18842a58d751a7608540fb42598d6e230c833421d8c3a04e406e861f0b66176431a826f1b4504860f7811f0996048410e81a711f6096428e882f11721c8438688f684b307bc08f821d034e1d5410e811f03de069c03b865304b218344734259843a03e408f81ef034e23ec11e81150c36176c0c591090f72096210ec1ef043a06449ee81210996047c0d4851d105e22e4037806b1b4e01dc3308de70bc24fac30689e513ce1a24390421d8242132c0f78077023e087447d88e711ee176c3868721116a213c3aa88c511d623c413fc5a70b85087603581a91b1106460f7920a8243009400b84e7023e06440d39405020208f42a28121042f00fc4e34121823e06440d381ef019e23eca0288f3118e040411e80770ae614542658115004a005c27488f5118a13e427885e50bbe1c8445a88b310f606f40908045042e087498b87b504b31d14130421d80de01ac2c94217891208f40d3817f01ce01bc0358023282e34942b0845b0e5e087412c833706210486037806b1b160bac0908d8f06aa09fa0dec2990d01064603b851503de033c0358191037a4f7469082eb1afa3cf42a285591b0e023c25884b500ee1454035806f1af6040c2b9811f022a011498b8843280a167a0dec19100ee14540f780cf023e12241a1817f05ca50542b980dd00de01ac39782eb04da230c23c847708e6085c6928d231a5211240de8d1f008a09e4081835507c2232427d4343804a005c273851500d60d0c02284b4868701ac28a8d210ab2361c25885610a8a05fc2448573022a0d0a1c1c7c705750d0e047806b05d635f408186530b3e1cbc42282e5070506469f581910ba6009400b84e7013250542b44191823e01dc06781ef01ee00fc28a806f00d6064479e854527ba35ec17582e51afa35e41aa8770856b009400b855709cd064608f8077019e07bc07b803f0a2a05fc08a80dd00de01ac03082b505ca198479e85450aae4c240c882eb0bc209b46de8da91b3211e4191834311b50ad608f8077019e07bc01280e90a761454035806f1af603dc01f809902fe01842a2855705d635f41728d790686503415a434384f20d5405283430ee6060c21241918a8a03740358661261209b40ff82171202028c224877307c244249d18191049635da2c9c2eb1b39116e11e817f022a0374037806b00c2005c2c9910304c2096c1f0849703fe08046d080bf1ad6116c8b741ef83de178c3dfc61327d5178e0f785e30c1e4faa2f1d44300ed177612d87bf1096167a27ac1ff261512d61728d78870701bc0358061106a1d342968691070612d413e827b1b1512d6037806b1b3609e46c6438381ce008c19b831284b31c9c39580dd002e11c49d541ef80ee07bc161806b096a1d441aa80cf03c2368c07f823d034a047c08a80610706375c25480470fae23342c984f504b217743a681ff040e36cc13c8d3b0bc6365a3ebc2c306aa03fc0358021092e37443eb808b274a07f46ba47d780d6375c02384a9047a0b0c08a806109ea1d3413c943e89eb1e3c27a877c870701dc0f782c300d612d43a88355019e07846d180ff047a069408f811501ba018401080170a2215cca028383092e37343eb825b03fe08046b7930b1b5e023410391a11a76151405f438386aa03fc11e806b00c2008c13087b90f7a164c88487e9011a022c92683831b5e35bc6e6831b25911f5e11e811500d601843dc85932212023404588a91b5e35bc36fc3e12595164e3dc87b5221220cc27ac4f5031512d617580ce867b37a42888dda858701bc03587d683df01dc08f8039019e07840d282c3067a03e425a81ef00f21454037811501d21d8c3c687d511463f742ed865083df03e42898515007201842c982e500f225b403085930a2a00e408a87630eca1e343c488a303de13c42ac82eb20163e7404793168b2708f407c811522160d543b187670f1a43d445184f909ea49d225ac2e5022a12d407c851500de391c72091650ec61e3487a87d51146493473384f91cba4ef439b8e68896b03e401c8115040e01e43b189990ec90cf6289851500720454038806f00c227dc7b184b51c72022407882e51eba09e419e916509e24b7a25ac4b505ca3d7225ac06f1ec600e403082791e7a15641758f871eda023c25892df22150cf613c808901e245943b1878d21ea4c5c0c584f301a60af2161c6130a26145416182eb004a005c27490028587069430981e105ca03ec01c80790ec643d43c6811500de4fac28a85131faa3e0c7d783551146))) (q (ReplayFast.packedGroup 6 0x1c6438d90531b9e1d0c3a28b6717ee303c60683970b4a19c46c84dcf9d82373c3a38c5f18d22dfc2d38671072e36426e7cc09183630445ff8b6f0b4e373a761c471060a391c916873d0a86117c26284c709721c144de8725016615b2760cc1d0e8e31aa758ce471d4618bc3328da724e249a2751cea31d4f1d0c3a28b229d472d2c3a38b2a9d3f2d4c3a28b289d3310e45f74e85805e007c0bb4e73a462170a734c439085e2da2733c1390781391e0128e469cbb16e40194e4781d2150a70cc4c70a8537a62458de89c2b460c3704de98e361d026f2d0c123d5378e42a88809bbf376c39f83710439376e2c483731bb537769c7862a9bb70c6401885429ba710846e8c12d03ed373e82383970ce242ba6e6c8b50fda213c1e086ed0b8937269ce85429b7b4a5c4494db5a60a35026d9d0750e0936be2dd87049b53169c93c90b70b85369e6d1922c9b4b05240a28a149b471bc43974d9d8b121b826cdc371272135de6bb8c0e9b3349ec86091409b232224449869a9b1705249604d8989b242526c3c7470e8a31aa6c2c42b24e535ee02e856c9af310bc9394d77887231aa6bac7190c2935c6625874517d535be6138745179935ae3a28c0e9ad3202c22b4d65885e2db26aec253149d272e4e585ca9ab309541054d578e8e1d0c5f94d55851a0dbc18c4d519d1e124c7494d4d81be0c6401681fa9a770e341a74d25885e0182690ccc30cae343268fc0fd277134763189394944f09148774a23848a41624fcc58907dd085e079821693eb03f49e749e586ae46324f0c0f52299272626a9374938f040c1c2499980ce4c421fec0fd07f925b61ae926a92bf0924906492586aa465a3e2c0fb0f891dc638087708aaf1c3c2ab44cd8122133212cc03904b1046635a81189243043c13a40a580820292488c247274d243e38393888a071604281490181ee47a247bc36b260d23d608e916091e7092492748f181ee487a458c101116122be07f88ae88b715c422d48ef88ee4af208bc109022d148601f852091d718dca0c48e98c5e3a12473c12d278123761bb82c88f0703c43c148db82be4dea46bc6a3213523461b79056919b3fd47f985131b65232e02a82b0919312e42ec48c78d0e178a462c08b011a49ea29ec0df01c20c4c018853c9187163c1b980ec91531a1c4d448998b1617d48ec47e3853e0ca23ebcfd1053e4a1444c47bf875e107a3d3c47d27591dc6233846d08e2426a3aac10723891d4693382be8d131c0c21145e5875211bc23345e3a4ce4f2a2efc05902f1165621e84391445164e26d89cc8aaf16942f544fb89f62c6421d8a4289f710e421e8a2689e7313c26d8c4089e304d40fe44cd80d6041483b44b583a24eda259c27906c20aea244c10524b5116e25585470a550fbe352854286870a3484b42b586c20f9c1604259836e01e210ed24109210866096913c82ff1acc33985370d51054610c81f6824318c423c84f6823f0a14164411986160d1a08bc331019f015c05e40a180a2021a03bc68727750186036806b0242033c03b80610142045ca098d52822f145403694131dd10286050806d0242033c03b811f00de045c01c8515036605fc2a281191e0638641758521099a3c3208cc17f0232054410e41198a2604648b7821c82ff009400b84e70439045e12780a100c2048403b811f027201b40358025002e045c68e820702fe087427287e30ba608e20bfc11f024201b403581171a3a081c12780a100c204e43f1811b8c6e08e208bc06b024201b463b80a100ee08740a8916f1e79028609080770142132c2898eb08143033c030941300da01ac0908077023e02846a98d611ace01ac090806d00de355c0678077023e15cca02810105ca3554022827905d6356c1aa81171a3a16541f78d5108f208044884117a80a047c1038323124a1f8a050d41300da04e401c851505ca3be4774905b01f245943b18765225a0d0c87a806d00de3c0c13c8355057a13cc0508e190b2a3b6c0458117262d028610380a0823301b40bf8cb280c301b40358121019e01dc08f806f00c2009400b821d0232359c6ab85730f7e0bac6ad810304b24fac15a860d1aca139c04785610d760b9468e8d55007e0c8c13c892b11b6046c490425980da048403581191ace033c03b821d02fe122408f87bf05d6356c081806f1aae0d542b980dd00421cbc12c845b08f211c423a826d03f623742248d531aa218341f0820104760b0427c890e88b7048408c8077043a05fc244806d00d6359c067811f0f7e0bac6ad806f1aae0b946aa82790e5e0964022810306aa15cc0308025002e0fbc68e83231256236c08d89210c1a13a21f7c25901ba01b40358061002e165406080bd1aa2156411381171aca354c258823b21d90966073806d00d6008c04680890116356468e8d51066e1174188411b86aa13e4278870f279a0af439087c7116622ec3a688590eba046c0df82410bd1046603b8121043a01b4067811f0272009400b80390a2a0964774905b01f23b04090807700da145406788fb02320d0e1758f0c8233231c090806d00ee14540378f03023e00e4067806106aa442c3b182e521ea3be413c9229057a1c4427986850e421d2445a811b0232229a12cc06d02fe0b9477c82eb1e1a505407d806d00de3c0c0f080dd04da230c0ff87a71c3108760368eb10a26145479241ef8e0e) (q (ReplayFast.packedGroup 6 0x1f0c6cd5161872e10b41df4fb38fde21dc1e28fb30cfd3cae26a8f2b26f1415682a8720a22f1d1c55e47c381c21f0c3324fb3899604e42ec4dcf80b21762567cacf1b9e31446e78acf1c7b1d145f84dcf959e38f47d98bf3159e3c0c5b0839717de19c421791171b9e45b288bc71117d214fc916871917ce16a4a24502791661c827d9ce3d1e062b3c7d98dcf204d434614f9087a2c238b27d9cf030a3e14fc91686fd0e161c643a28c47189a2dd4622866b072e10ac2d488a50dde222443487f5112618ac1df8a0703ce0a7c179908715dd3d4e1d7846c9d370e3c1a74e3da0262b3e5678f031d361adc6e78e3d0c5e19941278d9b1b4e11cc74f8f53183a2b9c60a8aa51aca3ae27a9c745170e2bfc637911715853ae614f89ca9d372b3c781853f245a1c2c38c8f531d3e3a6c3a28d6515ce305460c8c0716da0a7c33485a71d3b0e5c9f34e9b98ba31c45c38c6f188616943348397269938f67608acf9d3a3c0c8468acf0d6e18bc6e78665049e366c07085891b3a369c888847305c60bac13681d91c7a3ecc75c8e9b18122f5477cc5a71b693a6e86885a71ff6136477c8b5d1d362b5a868ca9d16ca2b7c74dc149085e3a6a75ccbcf182e304c5fc8aa11cd23ae27d9c7451f6643442d38ffb09b22bac5b88aa9222f0a7c21589caa1a32adc5be8af5029210ac74dc29f1d353ece6368abf18b23da46148eb9829213e475c4e3d9c7a1d145928f83963e2c647aac5a51b6b13646da93849c7b2d3c5a48b3321a2169c26c8db5a6922202567ce9d211a14fc2a080eb0b1248b4018802f003e12e488886fd1ea60ac41898db50cca2b3c395846b03ee099c30d4acfa45a1bf46da851f01c203047aa8f030b1244440d186f10ade367417582ed159d36d6396863103ee11aa567d1111e06112c397866508e6093c0bc8acf1b6a305c4db8bd520c60a7c26c8e3c9b6b3e0c0a491171b6a19ac14f8fdd09b644e26dacbcf1cd236d2567c745159e3ecc8c78ff78b4e3f5e2d28c549f6719ac3a28ff6959f30a46308c3f157e2b3c26985a702924daa7aad22d0dfa3d54395846b03ce3f5c3a28fb29faf2d3c5a48ef5166d3d567aa91ab0e8a3f5c5404fb3964a2c8477a8b1a9eab11cc3188da69ea714fc578c6b922f52b3e0a48af10b4a2b3a74ece9d0d6e3c0c72380970a3e3a8c30a87190e7a48b439c848d0a861af407684b91f663d4c866866b0d2a224c43b8f55270a2f52866cc670e8e305a7a9cf531eb13d563a38f5515793ece31b90cc9b9f1adc6e74fb18e861d146054ef589b636a274ec53f1aea48b271ece9d1f2a3ec47d68e3d1dea3ebc7d9813f028a0d7c07b824b0bc2209282dc83f112a164c82d8552a3af05142e251c98b4e13642e14d9b9c8e025c2a19269003e041c3aa93ab273e02f437b846b1b36119a8e2c05d09d146ae5a78b49166e469e2d3918ea33f079c179846aa32f136c957518f89b63fee7fd88530b8546360188312a303027c108517b871e36728b7c107017945b63a28adb17da2fbc5b0829f072e10bc9f15161a67e40aa8a6c2f3140d44e60a48f4113993cf679e8880a26f136c33c50758cd60a7c83a511782922ba45728acd15ba35e43888671072e479a885c7f110fe4b0a7f0c6690e2a2be61cb91cd1b092b3e7f08af9159e1fac33890ef872e1c543ac50d5a70a2c62868d385166542e61cb83bea16f2dfc80f8af6a13713645ea49cb82920f1c4e587f309961ec42b680990421425e99293d0a0eb1a5444988770cf541961c9918ea0b70c845035059853e19c481e5057853e19a481ed3412055409e3a28c4d15de0a7c81387f116ea40ae1cb842b077d409e335887f0cf5407e1cb842b053e0efa809cb1d20171d145a04f838e8a2a8453e8a971f062a22804c745150d3ffe2a993730cfd3fee43f93829fef2bb414f8b731e1a31041cb842b0e2a0efc3f887eb112a1d6434a85a50d7a444461a4ff3872637da7f0cacf1b0a2b8a7eecb5f15b235e414f93409fb71ce435e86949faf1d1458d8b25158e027c26d8fbd8aa64dcc9c14f918d7a1b827c3c05501893e0e14f83971eff10bc95985929efb0e5c21783be9ef713149cd4f6d87823cf43f94f69970610ac60b4f65813e154a7b1c58901d93d8602a80be9ebb3c4c7acc7430e8a2a7a7aac1490e8e31a45bf86710e2a0e5c21592730fe21fac44a87590d2a169435e90710e713d4e0a487430e8a2d9c60683970e2235e433887f10fd622543ac86950b4a1af48e48bf69e83220444187f510aa3d041e24f47871e0d1a6b2c4391ac93d0637685c89e7b21542e54f2ba6e6154a793c4c70ced3b067608d6b8e8635aa789cabd0e8e2a9a786cbe50e8e30f2785c6bd08fa1cfa783c59713913c0e2458ee98e361cf2772c4db2129373e6e78e471dca3ba277ccaa109b22a52772c4711dca3b4a774c47108ca1bdc949855b1dd13bde3a2894a9dcb025c2c483791dc93ba61c7834a9dcb460c96b80ec9dbf1d1c3a189b69db7052494d4ed98e321c12537c25504a229ba769c38f0dc10cbe19786e09193025c0198171119135766ae8aa09433095450c4ecd8c66138494a4d819b023dec28a8f7c9d97224c43b93829d8727044b1842b00c134964da89531a4a25fa6efd0b908ad373e6ef8dcf08e23b0c37890531d63355c6b84dcf88e20c14758847105e6147c76186f10e16) (ReplayFast.packedGroup 6 0x2ddc5708bf716ce0a7c2d28e9ca8e3315c2d2946d96fe513c85b543ba896355c76087430e8e3a8c3358bff0b4a3024a348b6f072e510ca1d88650a3e14948ab8f0d03ce51b2a37c717269551b6a3386f70d6e18dc2398fdd003a00c42748562a8d3122c38d8f030e761b44328544b88e61c241d494691d82519c9ed8d7128961d148a68c5ea8d7111c477544ba896303aa1ac87b109e38b4a1a85c4a8d30ea438484731aae1d0c3a39467181230748a68be4a8cf1adc9d4479b8e2e1e6aa32c433086229a2a31c51f140d518691885c8a8bf4e9c3f5545d8a4a50ea3adc5a90eb5164e14f84db0b265166a2c8880a8b74cfc4e6502b89b60a7c81587f328b3215413f54579bc62732a1dc7170b5250eaa2acb5f17b22c6c38b85a9072e47349fe47618ec221e2a06c5252819514e0a283c2a3cf0ebc8f387bea5af11cc01692d6a8a321e4716544f8e2e51361cb91cca89730048a68bdca88f02dc08d5445828a0f02a21c3970e2e2222a20c1e7046550fe4188880a87b4b4c0cf802d076e3f72a1dd0af208d50de33488a6a86b04e414c83dc9b7b36f4a165433899619faa16c66b0d2d50ae14f8329284a38b298dd31b1fb950a614f9401065250963ef8882a847399c453541fa67e38b2a0ec29f26c5506e3f68798a833161c32854158b12504e7bd8542a81b49e4a03d38f0d29500e01885bca7ff17246f19382a74b4e949b0454f8a4a153a9feca4515b22d7c21693fb853e42e200ac8730029147644088310a39453629284db04fe36a442981e7112a453423553f5a32a139a9f5cfdd08d600b49f553f1a47a143a9f5c0310b7a0a4a9efc4db04fe4f766f18680a7b73c349ebc74517b942a61cb85a721514f561cb8713279f16949a553cd8b723b629e5c5870a7d4eee2dc8704a773147c2658562a767079c9a453a7a16a189a9d2c86510a209fa9cfd35100ae08da84bc145212d459e0f09166a737134c84a4fdb8c763f6a9ccc6bd0e714e568f487430e8a30029c4d32b0c4d4dee35e86290c761ce29bac8b50e414dae2d384d30b2e14942e1854f107e214a9b0c5a70c4d4d461198237020e03029a4c5a720a1180692d871b09160ebc78193ad0da2235c32886010e094d0e5e584d317b54c9621c8b6096172c8c2198b0a80833fe472b8fe70082278298ecc5f0b4e312a98bc5c918954c4627d8b3314b610dc5ea4a21a50a28845128433146d2c165a08b1d08662c1291ad23524d54c3e0308938a6174aac232430d80460a5c18680eca60b024c0148fdca50b49d494a9284a5d31c443878b069b4f369c2ec52e388ce11a404a92aaa5bf024c04a8468a5bb036c13a920ea5b711cc955803325af07d47ee52bd88e648340fa8473033a496a959c0e10ca14aae1da83b700654a6e0498091046d4a5e388870f16c540d68469034a52b10e4215843714794a165b7842d14a949d6217843b087228e2935cb7f08563042933c36706252dde387871116ed496e1d7848b0e36479c21352558b1e1cea927c0eb0ca137a61d78de909161c6c926c46511ae1c12733c5a30dda399c2ec5235885e10e45b352338b1a143a90fc1e70c5548361d7848b08cd415e179903b875e122c2324e4789721502567c85d10c9232656787071c8e232482b50358336182a6f3d0352076144c6f35071a80622d282bc7c31d813ece35c92929f5331bc60e8aff18e2415c5c34d9b87160bc23e1cacf0e0e391c3e188c98c5a19943098d9b0a7e1504018802f003e131425c88c90bb211cc109872f0d723f747c7c6fd24591f0e7518fb30a8200bc29f8f03245a1c640d186fd0f8612e4262801f00622b3c3838f8f0c6a11cc2ec872f02c21ae422482b1219a47a4838874714aa2dbc5ff8ae9085a18f414f8fa8a0e3304457b8b7f14e641c4215917aa4172bd4604901f16f942de85b8c109f1f1504018853f01d60b2401785891c8e07dc7c791f58d723b4a7c7c4b9098a007c01780310a3e0ac47ee90cd0e5a23242ec81dd1e1a3e3c3a38c1b1e0e2f527c7caf716fe309c14f84d51f1d47c63388c6ca0eb1bac1e24fb39d462b3c7d986fb0b6a48b42a14fb38f862b3c35b87070c661cbc94991e90a3e3c0c866866b089647c43a38b6f20c60e5c14f90751f661af44328739208e1c645ff51f198222bdc8688b7ea3d3317c3a38c089b4f058430e4af180a6042405e47c3959e2bc48f4853f0a8200c426284b9245a1bf4751862d0cca1f0c2ec821308e63f7435c8da6a3d32bc45678d9b1d45479e1a18464a35718cc05b84e10ad93f76235846706e20c4a578cacf15e23f7429f854101d600c4017801f098a12e491686fd235618b433287c30bb2084c239846b1b4e1ae418951ab9e0648b438c81a31eb218d423985d91b4e058435c844905621d143a18fb116ce29345fb8ae1085e45ee0c3829f1de13f765678d9b0d6e2bc438393a91eb1366e31986b70e0e4ea46cd4f2b875e243a578d1ab0a7e2bc48d58541005e07fc29f81f7097213140188acf0f8603ac8bd866b0a3e0c4c781922d0dfa11ac39685d902721d143a18d6f15c23f7404f8f2aa35707fc56787070d6e18cc8d58d9ba526366a8d5cacf0c661adc8bd866b0e0e3c0c94987450e862b845b3829f072e10bc9b0517b83fe2b3c8bd853f1f621f0e31687c2a2f72b3c38386b70c664a4c56781ff1f62366e31986b70cca))))) (q (q (q (ReplayFast.packedGroup 6 0xd22797cc550b4a482a761cc4515de31445ba8bf3188e16a4a364a0b89b651ba4ddc66124d524ae00c817725350fde2f28473260a0fdc4958a0b1ce524ae76183f71256179423993050c96444438c8f2f0b4e26ea797c63113de4a3a761c3f70bca11cc98289db1ce718c4325928f2221388e8a7859e925724ac1fb4dbda8ae09fa495c5e508e64c1432587191e0624ac93589d19d86252a495c70928cd21162d392990c4d1fee42793568b8f20d442243f788e6171c38d892b13a242dc1fb8e73188a2bbc6288bf328da2dd21fbc92b13a242dc23987fb271e0fdc6218c7109b619a42e1879b9c46214a1fbc71b0e1611cc8a68c3516e631041fb946b03ce1c6c5b98a630f3618ec2f2863108e61994109885d87b20b941ee43f788e6424c2338dbd07ae0f7423e84290272057c2e28a63109a061c3fb885907ed1fee85b871b25ae068c3858473188a31445f98c3316822dd4627866b0a4a512479781e720a2219443387fb10ba2254503869505e651ac2328a6908fa061c1fbc3f70bd53cbe627871b16ea314438584732126119c7ee846b07ba11f4399803105e6057c2a08a0714d2224c0c387fb10ba17ac79783f78d0e0fda4e8cc65188e315461c85a5231d24ae37894668b8f11cc49585c7216e274484d940d1ce74c9c57f8c1d18862e1c26d8e73203d4c9e335914d17ca2bb461a944d16e5426e2398c4515de31445f9866b289a50345ba49d19256171c85b85e508e64c14993938f0e124fac0f389d108e6453426d8a0b0b8649ac84d884c93a32744935863b0c4e2194428827f2877136460f538f966e453474f53278b8e42dc2f28473260a31144ed8b410e121e4c9f58b7503ce49ac31d879b28d629a22e3c473260a17946328c4715ea27bc62a8c390cd6169426d85c310a621fc33f8299053e2d243c983dd28d62df409c8a6d030e49ac31d85c6a13742d499349bba4d626ec7fd492b88e64c142f2943b216e519c3848723271e426ca2785e528b65174505892b12c6279ca36c66b28995176935864d01da02c4558545b891a1b4c39d544d8e2e513480f509b8bca11cc982943b216e519c384938f17e630745ff866b289e2dbc38b839721364d2aa27c47328194e3e5a0894b271e079c935863b0c4e2194428827f09b22ccaa1dc54508e631946238c550cd61694a3987091692482ca06d2bd24b6122c9edc1d323cd482e5be944f24154e3e239846708d64274973864d24d718c494787389d873b0c4da50b78b4e16a46224de980c225fa6e7d24d0e751e4e46d92bc8bcb17943c98fb118cd35be9c790508f271d0c86685e58bca3b02300d45b077d17962f287450f2619ac6f48601075e1bdc1ca923515c2519c14f93db077e1fc443f93791add17966f48c5f0c020ea45a58af7053e179431a83af076e0ed437e86f70e0649ac85b943b0fe2519c307887f187a40d422489cd0a4a3e942658dcf056137a66f48ec0a06b4f2c81a4de98e8637a27edc695271e18a26f4c5e51bd2183c30083af0dee0e543c99285281a0efc3f8887f139a1d1c5ea94671d3b13547864de98cd618041d786f7072a1d1c5ff8b6f28ce3c34a2e91e88f2718041d48ea28c033b042f287930c0218d438384730cd651b43a28ae11802519c14f93db0a4a3a742d987191bd24c6c91a8fda9d3b1d14600946917ee16a474e546d8cd617943c986010c6a1c1c2398af7053e317ca338c3d0a4a50ec2d987191bd24c6c9358fdb83ce3f6aa1dcc5f0cd6315ca3485a928d924fe96b847308ca0d0c49f50578e2250ea3c9c5e51d4618d430092d708e605b41ee83d9260a1e4c82b544b8c761cfaa19c4df0bb118063a18600a62f1bb4313505b8876294a6f4c60f0e0e37a2300c5e50e0e11cc82d86012075416e2f293170b66183c8f486350e0e416c2398ea3250a3b043a3866b0e32519c574931b1e1a0a7c0f385251fb750cc43288931fb618a29ccc63b273150ce43b87ef078e0efc09c86eb2866176298bd46920b647a498b8ec0a81b0a7ca3a53179d461794383866b0e8e519c5ff8b6f1e1a0e5ca2e50d189161c6c8f350ab981210ac5be505b8bca11cc0b683dd07b218d496b9305280a415e22390569bd311cc92d92bd0b6617dc6f45057855e0aa43848d71209a17648ca87190c3935c615482af0065196e32d8cd69aaf1c7422290ce96ef1adc2b645e58bca3ec42f290cc93fb438496145e58bca355c6b88d57289627f42f28b7708e63b043a28ea30cd6300414f85a71d3a496c2fb8f029d3b2d9c91a87111d3935c63a28ae093fb355c6b845e596ee355c38c8c4b18be4c7482d8c6b0cd627f423985e516961cec39e86bd0da618ec85581e70c4e219443387ef112a42dc82b86968bcb1c242f281e70e76519c35e940d27b5416e6ab8c6b15ee122c6088b7f20b643445a5505b9aae31ac3358c4b18be2bdc239870928ce4f6c29284db262e079c93c886510ce21dc82d531787524c74635846b21260bcc1ee869b0272224c42893169aaf1d0c6ab91e90e8e169c60e8db517a951e640d876ea8ef1b8c33d4dbd8752424c23583dd05e604e46de54758e8e2ba2a39d46718713b2e765942ca8e3218c4488627285a18ec35e8740a8cb10cc214843511de291aa24c42911de5192a1dc397085e51229f3c397085e4f9a5bbd44b28763b046b88ea30cd651a491a94710e8a) (q (ReplayFast.packedGroup 6 0x314e2e1827f0b4a314a790c16d07bd3c6638e85bb07661c1278ac71d219d3afe05d93469cb7065c20e4e5182be0f7a726c703083d38ee30f92a90c29373e094812b0e09371635a872e9b5b09940764d1d8c6e494a5acc399072e2d62511c27d14452ca694580ed015e3472510c6b508f226ee318872e927702bc1a5492ba0e649a4299907c90bb4c942178b048eaf1d145e446db804e24aa363c93b077d173e0c38ad086933c946b085151e4101062e783af008221741a487070bca11cc3068613287a519c4dd92750e8a4a5c3638bd315ce2f8c26a90710e411b1e3a2929708e650f4224866b0f861b6c3ab94551e2a1b1c4f0cbc916ba061c52149bb88d211243a28e9f16422c045128b1f0eae1f0c49fc1871e291f0e9e587c292632db4529818717f91d5e335852528a91b1e82a93788b9f0d242f286130c1a173c3839467008224fc93a8745252e1c8445a887b0fda4ff43638bd315ce1354a0046c78cd64de436346db9e5e2b7a363cad71ce62d722e7c349008221742399305127e179430692e90c2611a439088b510f61d1474f902b16321646335937888d3288421e843516010ed617983b488cf24c4987843312650ed628f869a86532bf414f8b50815319a4a2640418bca18c41a4870708e61cbc306885d0c264af44e8844928ce010437e83b528b60c4c054873d0e7611a416492d10c9a198436d80930a7e0ca411c93b711960bc2194c7010e0605ac2eb830d89924aaa054c0410dfa17941a4885d0c62183430992bd13a211cc23080a9253626ec11940a980820ed42f286fd28b60c4c381870106921c1ca33885d0c2618c430692bd1d8611244e884730e5e112c0b585d7056202a432686610a7e483c955850d099102a60ff926b0e720b24048892f129e1b6c14f89e080830d2438385e528ce217430986310c1a4af4761844913a211cc397930500821194054830d0cc208e423383290bb1119e02b931f09ce037c8c643298df61b6439d430d8e0e1794a338473260a02a4326853f25a211941a184670c1a184c95e943d0ca607fc0b585cf0bae084c10d8dcf0df21cc426492db050e0c3407783930b221d5c19486c71652152c2a4901696532bb414f8b368d8f023c7088e431caa3944726806504921a1c36343299ffa3de47e58e5b065240423abc08f1de23e2c7cd8e3b1f3e3e9c7d0806504920d542a58571234116467d28e571ff2403c7e28f750653125c88740a98c624a42020c473260a0d2438385e528ce2174318860d0c264af44e8943d091a01042c8823326fa08e4231864d0e6a1cdc04c93b7137a03bc054810906524fd42ec43298a7e184c761844913a2194c2da85cd209a143c13b8dad05320a145948e2d11061f7c3ab8dc50d263f8c7f483290a8e2bb26e2cf191ef2408475f81a714b51d5e80d90231b8a40548128fc50a2615cc343875700ed36b67d48f931fbe3fac349857d1fc63f947f48dad0092144c2a38d1e9fd7023c7fe8f191ef2372c8148feb06a615c445f4fdfa03637147fc90151fce144c18e8aea9f273e4c7d586931f49164624686310c1a26ec330928b0df61ccc46485910bb2392625b850a808311cc2f2860d0c264af44e8848d0e0e519c7618449287a07fc225816b0b9e175c849937d0c9a1cd439b853f137a474498d80ef1f52118c10d839302220b744f0804120321a4c7f18e491fd23f7c024835925a940667fe902920323fac72d835300924b52020cfc504f201024f0cf8b1f3638ec7c98fa104fa010c4f05093891a11cc98285e51376084c330928b0e663f74464859120af00c42854fa995fe2d4c5c38c5d22f629ea761d2851d853dfe33586949d872884595843116212ca67d48b5290bb0d2423983a902da21722c9c52518690fde03089c086930d241fb83a9075e2ca41fb83af07521bdc1ca83490cd63b0c3a2946721263dfc2d39057159a164c5af4f7f95be2d945ed829f1efd424e5908b011636169c388934c9d870fdc1d783a906921d1471ed16d16393596133863b26f90fde1a483f7127e38f47618b298e8a2ca45738b6d053e35941cb8711117a0efa761c3f70e8a24fc7618ac715be2b342d390569d8724fc2f28473260a3cbc2d3914d2056415c4a98ec316bd415e3359056a0572c6c4998ec29e5f2c845b2842f1ce70e5ca0e4e3d869239cc71e493f8bca11cc92d871b091648848f381d3127d39ce1a48473260a0fdc33587451ce53b0ea3386b70de2516ca2e4e738bca11cc58e8be915b6262414f8e7317ce1c3c2d493e716c2496c38d848b27b64af21fbc7450e12519c1fb8ec31e5e301c5f18b6d09b61c4413f885511761c84214843511de294a797c5e508e61c24a3383f7260a3cbc2d3914d16be1c44a1a88b50e4210a421a88ef14893cbea33899117b6136c7fd8e730f253b0e384946717e22f5c5b0871128ca4dd4335887b26f22f1a5facd7107ad1e4e2d385a517e90fde2f2848b24421e4a1a4c34907ed282e26d943a86931bdca3383af07520edc37e83950e061794239945b1d86424c7978a0b0c9644449be861104d20d22797caff188631945c3902b1839282e3358f2f0b4e426c5798aed14162b4284dc5a70cd60a7c6de84db16e62f94a268c34a1272cdc5a98b111692136c33585a726961c545a84ec38bca276c4ef8b411d86192c93543498c6224ac0cd860b13a2) (ReplayFast.packedGroup 6 0x1a02a89c6eb077d45de8bb948aaa1f438433c4cc780ae1c1c6628c79007201fc3b188212916543c663855909d5544633490eea7db03dca45854927d9543ea4584a7097213fc2b98d14aa1b0924808550581fa5122582c7092a09217642e8b0516ea10ac5f9550b82922aa2a84c6f70e4e038c8a68490aa0b54145a35507a51a4442a82c707188a052455a55038c9e48b2a80c051236d53fe38391b6a9fb28dc14f8a74a9f71c1c3848b4114d2050455954f99566051454348ed82721c9439387070e124a6c47654f7833653d601682c8a6b71d1c63449df82721c9439387070e124a6c9ad89dea9e71c2453c814516a153c639287271b5a03b40848238a9df1c1c3848be729db2c7c0a48a9aa263040c8984ddd9fb6149434c86e91bb93f6e2928fdaa9d70e64a74c2f908ad539e057834ea9cb1c1c23c9242a9c70e5c9b154e18bea141aa6fc70708463e9c487819ca9bb0a4c189535d8d7a4d728f1c01d23c5536e02980c4a9a71d145265333821609ba983d33300654a162c79306972f2b9460c82f9172d179e03185e687370e6c1e045e780ca01a46b142a581f60d4c13d803b063a0df42f382a4a0ff125c1ab907ea2d345a48b2404b80964a123b0c5a70cd6136c33c85250ec142b684a85a52159240e2d489029c43534c71082051e7153663a385a0a1130c8c07a9088a9af18d42ec522588824892a6ac7270e4a08caa69c2071c41284e50a8a1b0866284a70ec2070402387288cc7090e09393637d8e4c9213446448454d18d4a0c4a463c581118d3a2e078807c9d0f0dcc18c4e7f8dda17aa101c2031bfd38c67188df284073a5c1018e869c6339fc1018e8a9c4338c41008e20a99f00ec03d47e78f761f9aa66c02b09cd532e08e818aa993373c0b854c785260c428dcd1b904c54ec62c393b0a98b0a4c84c5169a2d20df2a61c3611065530601b807aa97f1ae435b8aeb013e307a9f2c01b297139c61cf84529ab706d49f24d3f9ce2356c69f53e5849e39b49f28d40a2630d6489847d384f60c743e954bd986a061c5b954bb8b9e2bcaa5cc02f09cd454e11e9153031152de0d381af1bf1434e0468353063a434a806c35307093bae77883e71dd53f3e7e78fc307e240327e7c3eb07d23f3aa5ac12d033952ce0858274a963006c04354afa4ee1404006c00d1183004c46054ad8b061b22a55d3b705e152a6092819e960752a45af8439160552a6219842f1635529e0a49272a93b527457654a58ae21672a51c05d0561528623783dca93f05b4966549d8e8a2b62a4dc5870a75526617991eaa8bb19ac43f889528ba19ea78fc39f1e3e11fc3d5880108a5525e02e9020a92b2e1460d842b16a1524e10a81fb004249c2a48c1030b3945d60319174a61f07c4987807aa91f0fac8c4548d812a0dbc076548b8af212c427f5489862a0c4414a86a8a3c3092c8f04e71836606b473854878d961aaaa42c9e70872263aa41c47d2655520607d807ca14b429410542b985721a32a3fc43b087a24ca847c58104f2423aa3ec06f00da51ee38086f9084551ce1cc87589b87367c3438dc2a8df03f408081bea8db1784732546590f62244961945da85a0a641798346a4fb11c493e545789b24ffa940c6b52501513e1b98293278d1f3613c87cd096527d62b989f4938f0d644e3496d848a25b2492c3eb12494fa60d3944ea01f18ec8074d1d81763472728c4771ca1376e3528dda823311c408c40a581ea0292815c46f2055070e09281c2a4bf019c9f4510380ca440a2b3c23f24bd15962b387290ac951561f384b293cb0d5c8a387e913c9423e343908f00ed513e11e9010a893145c01e807a9ccb06b44fa85152106228c00880031cc950f68bd85e4a877094485d540d809a021a9fec87b0d014fd623a82ab07ad4fae0a49144a7cf11d439753e180b613929edc08501d94eee86590a522894e3e9c38b86a51b1b4494650bb8b4e050c2e290bb21954c1e1b69306a70f1d145b6456b8122025c2b5535788420b3421353339e4a36ba584cb0926662c829a6c19308454d1e1678422a66710bc5b24b09887210cc58453278df61bf409b532591fe26e421b894ea50b04140604ec385f247aa585d235161527467618469a50a11a2233c9d108ce10e4692485d90ba2c126adc1b3034e356a1fbc74507ed4c7e11792d303c94c561628296a61f1e843b2530584ce08bc0f2861125a54ba62d385c8a5b716dc0fe52d780b605da96ac03303ea4b8a95ec5b909914a461d78f14a4eb1c749dd513b82a644ea92dc34d069e0e2418c509b8d9e426c370520f8d9e1aaa905c2f9064935067368d7f27c235028c6ca670d2d45ee23989baa29b024c04a846aa043025c810510f86ce0c5284dc36706da1aaa849c367062141c617c84509203010c4805039850e0c5a815c3a907b140a6096819a8b2731542c98c5ca04312e4019501987324cca808c1150315403e2bd9038a00f16343054acb96a62b2a262c4c50a753ff60ce8422861b1c0c380830c9fd70be45cd4fe98bc24c527f2c3a7270d36ee6dd90030a26401a7ebd0b71fae311a7f1cd9d0a7d3f7e01c807a9f53492c0f24fa788463e96098870496a72c5c17c8b529b5f1c746d74fa18d5e1b3c1884f9b82b200ca10fc21f0e5d3e4e1d583ad00653de62cb8af69e4b0ec47924f2f8bfa17cc3824f25876600ca4aec06712b9))) (q (ReplayFast.packedGroup 6 0x1c1c6668cbb19ae334c081861500ae53fc3298cd522a6145465481d118f51d2621486110e9219be3a18b668cb709641de80b501d210a409c87250e4e1c1c39187090cde2ffc60b8bf30c2205246088aa704722f5426c87490cb601544768d0b256e13a401888cb1d7e138a476c7270e4a08e402a870717e6305c5ea84d90e12165c5f292c511960b9c016803103ca492c2748d208cb7196c65d466f81d204e421480b504b223b43378943128a0ef465d849519a20dac4ef833b13ce53c439287070c2a1934332494585c619ba4a1c13906762c12337c8ed04b20ef405a80e90cde250c21481390e4a1c9c3838945188a31645828c230472136402a894b18f21454516849d198646dc6624a2d8e0e33bc8db8cf092971bc437b81d1268d251637886f7219e065c16781e49287333424e8cba91db096421580b516f618443a38b7e84b302d43848259168e18445a587470e120964595433b8de21bdc867819705aa079212cc0b501d20cec4768709163e10cc583866f04b2250c5a18707167225143928b2d09b228b424e8cc319821854332889912963312516c7070e122ce45a18b2d09b22c7c2198b070cde09644a189450e4a33b467786150cca2264678894b8a2a193424793db18f123b680380b48e931bc437b90cf032e0b740f2466f99921274679433b8e8a0cea275c4db27050cee074833b0e4a19943848ea2867702d4074842902720cec27585f703c913ae21486f70e1213ac9508b0105aa074465544eb821a01ac384836b126e193c076433b8e122c7a05ac0e9016a0cec0d581b5194e1c9438387090dea274451685fb0bee199471d433b816a03a409c87070e120cec21c8a4702922844a6a81e709d618ec3838a472a421c2498884d9274a292a275c7070e4a252a19dc7092a4a02d212cc495092632f205ac0e902721c943938709196228dc1de88ed047209649db833b016a0b8c66b433b85c631ea05ac0e919621c2451b83bd04b232b408080b50a2e296a05ac709146e1c1c534814b00f21d8c1bd872702721c944768239013204fc47c88fd14ea02d43a4866f198e287c962833b09c6334a05ac37b0e4e1c9411c809914ea1c1c253866d198e287c962833b016a13ac6694cc78656509433f4cad85c632ea12cc72701d204e43928709196228dc47682390e0e29a40a58a6b13a209641f08ccb18f2546403c876310421e34a8b8cad1992329c2fd8cc50ae6145427f8cc70952330a656c725093a33cc65685f70cca33d432b8a7298f331e424e8c8099971c9c09c872511da4edc11c4cb181d206ac0da8ca7196210dc12c4cb18e4a1c1c3848b470bee252e332861e91db53ec0a28149143509663838a55028a2fca0c6d1590f0503a6476818d0e122ccc65888ed19960634a02870904b21c1c5a08b4f0e461b8426c80e9039a4aba074ccb111da332c0c682590e12252c39186e113be0de407452af8e122d3c5a886690e0e2d0435e84290dee4a845888715255d5016a028258a55f32ac159868d255e221aa02c70904d63a8a12cc7070e122d0439186e113be28dc0a18a8704b209a430f42598e12252c946418d91da1c1ca02818d04b229a20c6d405034a0ef466588ed196210a437886f70e0e1c245f9885d08560632a02ccb111da277c66587230dc205140a494051436547ca93ca730e8e2952a8fc8fb04d2541aa02c6112a3e1d1c5538265280a4a32a8fcabd0f6e099494654858a3e3dfa0c6d0cf032e0b4416e818c999723b43838709188a332c5a34cdb82164bfa476ccdb0e121d1458f88ed200f1c24a8f418d98f6546463d818d1951336e21c842f077a23b40d284290de21bdc3838cdb17ce2d844c690cf032e4a841ba82d105ba401c63d8ca901de063266dc43911da32c409c87230292549ca958cdb290a54a4a77552b887210bc391870908ce2a24a94c2652a474a343704cdb827210e40a4952719b60ef447684290de21bdc86792a106ea548c80355278e4a1c9c94d8906aa470384132810b152a13641688cd318f6335c82f947f8a2a335266dc439085e23b421486f10dee1c1c5fc8b69134a2fb486792a102920dd48038265154123b665888ed145b1c24516843b19b523b638488ed0de21c1c3919523087610f4a3f8b1d02862a0437095030da64a2c75155238e1213eca9195258e8a2892a91d5210e0e0ef421c8a4709b22944334867d1102215413f8a4aaa431c24a908a4f087228caa90c7090876439621e8b24a00f1bc437b8429219e01bc074c0ed19621c8c0e686e101d21bc437a9077200d096621b8bf2831b096408a90e50319547e3088ea2aa130454125818a99972c140a28a6b04ce5452658ccb12a12547c1de84290de21bdc17182d71952108c665951d07d62deaa8fc4290de21bdc3848b47163e10cc16b8423160d542665881cd2a115476217843916c5542638482e3145a06dca8d83bd168e336e21e8b1e945b1c245168a6b08722922658d5090e120b5c37886f7085232c420f89d09963043c476836b0de21bdc214870913a2108c90486f12a0532ae6558cdb07d632c2a84c6f105ae1bdc2148f15039a542436e873aaa13043c37887090dea54241b5846701da193c8038738a7db07fc9f6551b85da31ea655c3e907ce32aaa8ad51518ad546607e80fb19e5545e08a818c857f09e415f55158e8e2ffa9b9c55526e6) (q (ReplayFast.packedGroup 6 0x8c46f582bb21b64e82a7fc379276a163401580ec84630f840858df31bf20fac6f58231039252c2a7dc5f51c0953de11e823f29df37ac20a8dfaa9b30d4c8ac4fa5825e3e92871d0e300f9535639b8e06a9a706940d694a5833637aa8dec353063a46f417f52a38bb61784951418f8f1a41241f08415080a37ac6fc81b1031d51d69d18deaa84b37e41668df0a8171a4418c540780d6043407654059c06043c6f780ef01c237f497e94490a2e1db4425859b0ca6195c3288e04a7b708fc1ab8832a74b37b422581faa71b02341ae911ca68f065c70185730ae237fc998c5071c014c4e0e6915ca5b3465496c403580de324c8b280791be200d4142803d006646546fe52019bf2102c6f5516b80d215c4047810122d6496470282ed1bee4ac4989911d1066446c9005313847a08ec989516b820201a42b8808f05da37dc958916b223a090411e823b1c0a4c4e6f58ded25a704b40e8915ca2d74ac488d948b0bb61f248b5823f047a08ec6fd8deb1bda4b4c1f084151be6391495ac2e71be145ae9588069011e15c4080883322d548069688dff240245ac6f752019d56480292cc08f05da37dc9588eab1bde04042b98069048220cc92c52b186aa47ba92cceab1bde0bb46fb810122d71f8417782dd1bf237cc24e916a83c709e41aa857300d2040c070858f0b123814700808f24b237bc1208657106644743da884322364ac42888dfd0142078c0d28df9093a0982958c5730b36522c97e85e1014207446f55259811e15cc0348eab240220a488d90db223a0aec125824707c237ac92c8dec9aa73aac0348df7020600ec03e8763104243d46a98df306aa09e482e82bb1c0e0f842c785891c0a3804989948b0496091c2ed8deb25a637b26a9ceab1bee040c01d807d0ec620842b78eef1c0e163c2c48e051c02023ca4585db0bc237ac0e694f7296a10546f68dfb048a354a957c10b25f2346c755803b239d4a8e0d18dea870b0bb46fb83851c054a661768df6a40312c42bc948b0a024374703868723df0b746f950dd8bb647bc90090dd1bd548062ed85e11c0a198432850dd82160724a5a81a1271a37b41f0836d06f20dcc1bb8df71bf637d46f98e03020609f486e51ef8bb6163c70285e11bd6077c0ce91e7803641aa8e7c0fd00f946e61ab8dfa870b46b46fe84a907093aae28a85111a3646b46fe43859d560e128acc31d0701453e2838dfe92b302344ac51359bea4b2c6f650cf802601da866d05d211f0b9c68d505d82060d8c803c515118d3cde2b98e028237093c11e823b1bd637b40968dd103fa11cc08d4f3199261cdc6fd8245049237b46f58dd1025a502a1c2c3851a353bbe6fb838586b2040c28a88c71be615cc1688df1007601f43b5876d0fd2212ca6c83849d570d6408182ef05ba0b9c6fc8df31be21a1c84793bd0a221f246fe87e5235a0e1424e8dee9d1b477474181d11a353a0e28a8e0283973a0c6f791a9039604b40d08ded048e3a262fb8e049d0708ec6f681d3205139f603b8dfe9cdf4a8c8a14c3788b211e484c4c3188f202bc11c4baf8e36122c237873b0d96479a555c3d7218601640b94a6194c22aac61b8c3117be50ec5d74d5b9ab639bc21d843717c939be58d843d166d39b63a194d2827b1ae41c7813c9c973ec48664e3ba8ea2bda710ce211d0538be2fc85f10e0938ae334868e9c1f03e489a4e0b9c160c8418e8e0e9c17382c18f8eee9c532fcc55381491655389630487049c3f19a46534dab8c6e158a6c7ce211d21363624a84971c423aaa6adca63145210e45224d5386ae45d2693c0fd239e349a6a0c22100a605e269ec0570e0e4ad269cc05b02f1349e2a394a4995332a41a64d23979e34863a28c2899eb453c2ce4ced80ae53fa668c4b909d1004600884fe999b169c94c862499970a7c5904cc79cda35046ad8d390356354a660c745135532f60b684770c6a4a6a65dc09f029208424d8c5a702861712483c91d120e26c44ca898712d625d617c809701220254049809f1c96387c29281eb12e932c63a28f3b136123963a2933091bf239446f88e5087a24da472c43908762392656c091012a4802654c019005232a2655c745134932a61c782b0994f1494a03862491b30244049822f012a236469e4c798d76417259cc2f91002412a4b9c5a921dd236604a89731d1a39bc0d688d8965b38bc1028f368a47148c73e4b059c523cc41028e88945b44bc90549df840a38aa101ce250405196e32d89df1a460c7469449df863e0c846c740e381c612424a5c0950126122c7a94945812e02548f749439002450a3a4c095012611bc958465b9a4e36341918daa865f1cac365832f290d0ee6018802f07710ef61558e50867716a4292944311261a5212cc30b08e204640a5c34d027f042405f413d88ea0aac1a340e9873a04f41e040b582721c1c384842901d202d412c865b087204fc0a583bd067621721dec70717cd052e09f837b04b2196c21c842f077a02d407481390e4a1c9c0a594ef047202641c78add06561f6c43b874891db1d0c5fb474997f22f2426c9400829718442148139067619ba09fc72701d204e439282590cb610e405a83bd085e1d24a7782390e0e2f9c0a4813f02962fe40d28bc909b223b44a18cc319de03fc1738615190e194c8dc49438e4e1c9411c80550e0e1c2427184e9258a00c446548ed834a) (ReplayFast.packedGroup 6 0x38142c58dff1c061a1c25891790a02346c7468193010d12167008e070ade022c06480670f0a20e48a388710d2212143108e050b161b0c6ff44858ade00bc00d85310a5e12ac2a284e71bf90fce2b78113005a16342c785891bfe38147008621122212c46d743ed85aa37cc033812d1bda022c09780c9022600b423e82451182120c8d787a507da15bc2c6858f0b121e146ff8e051c0220e431089110962113469a853087db2304241812d1bda0b546f98131025e00bc717860907da3804a27907c87db00bc4608609090604b46f680c9048a0b546f98067025e04c471791af10261e9423e8113005a324c51187411bea1cc42268a2712da1c140f9848507e60fb4333862311121ebc24d82109447019c64986910e621c143518a228c132304241812d1bda022c064824505aa37cc033802f025e04c47178785107246bc3d2847d022600b46498e0528da38043108911089a37d43a086a30d221c1429884b11bfe1824919546d9bda150ca27c0670d221a94511ca231be938be649944f1c0a15fc2bd8dff1c0238969198e2f1c49513e97e940b9e6e37fa97ec605246546be4608483025a37b412282d51be6019c04580c9005e03648d78e051c0615cc2b88dff1c02181428351af8afe4ed46ff48c18906230269ac6910e8237d2460ce07025a37b412282d51be6019c04580c928ea447488d8d350bb617ec6ff86871182141269ac12d1bda022c064824505aa37cc0339475228e21c40178d351c0a46bc343850b1bfd46be06494ad0d2246ba69ac2d51be604b46f6808b048a51d401791ed1bfe1a1c69a82b51bf134d669a81d3034134d616a8df30d0e04b46f6808b0192091469a51af825a37b4122847d05aa37cc09780c9005a1d046fa947512b11d0618c93c306250b5616a8483aa62380a16ac7411bfe01a40968ded29ea10546fd8245081637e409781311926106c38283e10116032492c8e071c0615cc8a388150906124c24a8df71bde0b2c16a8eab1be2346c01d917489070914064802d235e120c6fa844b0d463a1a92cce0323730b7468d90dd85ae3bba3a0d4f5082a106c0cc802f2466143c2c587409b5f14c4066c44b281503261a8802d019a03241644407a96e0b6468d40c987660f846d78e07080e03340648c9305ae37dc1a983571bea37ec3518415082e10143828deb1bf204d46f69535036245cc01d95289fe700bc2844dafa1ba0332203c0cd080e43747034407819a0d44089802d080e16342c785891c0637fc7028e0105920f843218daf1bd617848f09085291536be01680cd06a20b24649812d0262106c20a8dfb289e5522321c51524b2346a203c3510042009c01680ed080e0c646fa83531fe5101e0138351004203b4066802d05920e4c24591b91bed03469e1834308d903361a88021004e00b46f9835506b637dc6fa80cd01a2460c18940d19be60d846fd83631c0e034406bc7371c0903466f9835b1bea0d8c70386a51c021a441b08dfb01a2118c6f6844b06aa37dc01380cd004223dc6f78e0301ae034c08986570c4224443d4883910e614c4297864309624bf4196c5db23b237fa068cdf306aa37dc0138351019a501c68d83611bf6008447b8def1c060d6c6fa83631c0e035c064802f005a324c18c86a309220ecc6d78737080e381409892331bd651b46ff40cd9be60d8c70385891c0216346ff84b10b1e3814701835b1bea0d546fb83611bf6035c06980d1019a0d44089802d0daa0c4c18c832d0896118c6f88ded04f2188448887a30f521d3c439803b0c8a346c32b9542880f1ccc351870485231ce437c86a8843315d46498219080e44f46f681a1025e16ec2ed85fb0bfa37fc382851505223804310948b104e55364378648852344f401782911bee38bc703836305a637ca717c5890d431a842a1429186b20d4c70389f91be90a3e82b8c93051e0a44717554ba2ca54a2aa4c35d1be9551e16b8df2aa8b212c2cd553181fa0404a985543846237baaa0c51123fd54fe17794b6aa7b0bbc6fc553b8b0615ec7038e01097e4ed2a9cc2e31be154de1498318aa6b0b7468d553381fe03eca98cdef0462346aa97c0310a1154b68248df4aa5703ec8b2552985a237c2a90c2db1be5547e31685d8a9ff14346ff54758b02160c2be8dff1c0a538470051ef85b637e286ec359060118fe1698df886ff47646fe42ff8ae212ac296423186fe37fc11882ff1bf50dfe8f7837f1c0e4ed400f906a86ff0b9c6f8837f1bf60bbc6fc94550f921f941768df709260e164e38e0285ff0b7417f8df284630e1470382dd1be60b9c1768df11bee08c40f18e0286ff18fc118430185ae37da17fc2e71be20bbc6fc94550f921f941768df709260d841c28e0705fe37d41b98095021601ac70181e301d90bfe1738df1063a0dfa118c10b05ce37c413c82b300d64b9c6fa835b05da0bbc6fb834504620c7415d87c70f96449c84182ff08960c046ff83851c0e0de479b80ed21ba024c00c80e3124637b4043819728e90c06035810b25ce37d41738df105da37dc1ad827905de0acc11882bb0f8e449c18094ff1c0e1a4c9d0d2b91c0118fe8f785850b1615bc035810b29fe381c94c836305ce37c413c82b300ce38040478e051c06040c9d08dfd25fa0bbc11882bb0f8e1f3c3e488351096447422d863f20dd4e866f882790566042c05082ef0392)))) (q (q (ReplayFast.packedGroup 6 0x20ac1f785890b1e38047028e0307e712c42f0864309fd0fbe6fb9533019a37ac12180c90116019406b878510e61df489380d91be60fcc1f88dfb07c2121416f8e070e6e38141f78df501b237cc13e82d51bfe03346f585e10486032401786490c4238042a1869123a90fbe16a8dff019a37ac16f8e071bee0fcc06c8df307e237ec39b8e050bc254cc12180c90116019406b878510e600bc324862107de380206bc0cd1bd603646f983f307e237ec16f8e0705aa37fc2bf80d687e70b546ff8f371bee0fcc6fd953305be381c0668deb0486022c16a8dff0192044c899844d8bc2035a1f9c4852a660b7c70380d91be603346f5824301160b546ff8065019214043be9147115a11343d08835102a176c2f08df51c0a0fcc3288661090e125c6f74485aa660b7c70380d91be603346f582d51bfe0de41b98dfb1bea0fc479b844c85bf120c16a8dff0b0203646f98687019a37ac121808b00ca03248a3878521b620ac2f182df1bee121403b8d1b00260014282818721f50b7e0668deb01b237cc2f183eb1bf20b546ff8581048603240458065228e436c34382df277a37c22f1c2d51bfe16040668deb0486032404580d91be61a1c16040d981b20c06a9983008acf0fa48f740d981b2381c297c2d524b237fa06cc08b019a37ac12180c900ca079c28080d92106451c40a932705aa37fc089802d06ee0b241f083b3226647842ed8e050b1e194439b86611bf610846f7848705a6125c6fb450185aa502a226c2d51bfe03346f5808b0486044c06491330bc2381488181a500ca1df43d09203089a07fc2b3919d1bdd0fb61f883858e6e37ea16ac02f05aa1422181c03d2a62349c2ce8e010a8a418216ac30307c203346f580c9022600bc00d802d01d603842b7858b0b0a0b247028e011c0637cc125808f2a620fac6fc82d5104a069428580871d66346c0d68dee85ab00bc16a4303819a37ac0648113005e3fcc2b7858b0b0a38147008e030496023ca98913305ab176c28542b5856a01f2167d481056b001415d419587e20aea066c0c9022600bc649812d025e04c46f6808b019a0fb40ca8e0706da0de41b983771bee37ec6fa8df32a66113403382b51bfe4bf47028e251c0224442bd90f0856b03340ca8e0706ee37cc1bc8dfb06e637d415a918907ce37e40e980cd032a381c1bb8df3056a0dcc6fa80df06da37dc1bc8dfb23120f9c6fc83e1025a37b4226953303420b946f887d3092e488413a8dee856b03340ca8e0706ee37cc033812d1bda0de46fd83731bea113413e836d1bee54cc1f680eb0116032401787c70f92449c88e83030af21a44167419585aa1f1c06682b51bee0da46f983671bea09f40ca8e7c85ab04b46f680cd056a37dc1b58dfb06ce37d422683691be609f407580c9005e449c18186910d260b3e2a18e00856b0ad40ca8dfe856b0ad46f982cf1a36018c0968ded019a0dd46fd836f1bea54cc1f680df011603240898581228e289c3f481ff070a125c2498def243237e2167c12d1bda033415a8df306ea37ec1b78df5089a37ec1188def092e54cc3e982cf1be10ad6a9983ed019a03ac0968ded011600bc15a8e050b060b5468d84850a1237fa242d5330d0e505c95a42d587da019c0968ded0116032488e911b228e436c0ca8dff0d0e01dc1608013000a0f8428290fb0bb606940d04195819a03ac8fb802f032a143a15ad47500ce54cc1f680cd025a37b404580c9005e451c86d84851bf60fb40968ded0116032406680eb005e0b546ff868705820ad41f08df903a64772242c0eb06e237d413e807705aa37fa1f6c0cd01d6037c0968ded005e00840138247047609147028def1bf641dc11888f706ea381c68d8df71be60b546ff905d1c050b56302850e819b12140668ff31bfd03360668e0107da381c0138021090a03b407782d51be6019c0968ded0116032401786870b02178c6f7823b228e21c42a186910d9103361f68e07004e008424280ed01de0b546f98067025a37b404580c9022600b42be852f1bfe1a1c2f18def047603648a3850112b21e944388e051bea244406686c88bc703bc11892f90a633aac4638d1a8a5f1214017850f07da381c2be80270042121407680ef05aa37cc033812d1bda022c09780c90bb6424470282470c42553406c450181160b04a5783e11d190fb60138021090a03b407783ed1bf60b546f98067025a37b40458131025e0324089802f005a324c39987370e0a381412386a11c0215ec31080d9228e1e143d2886f21b620e448886490896176c28083191bea477c8c445018d2214c491984b11bfd121616a8df3090612146fa856f07da37ec0968ded0a0237fc2c585850b1a38147008e07048e1a4c8af45019c060b546f98483090a37d42b78067025a37b404580c90a02381c2c785891c0a3804123862101b221bc32a450184fa15bc0968ded0192006c03b86870f9e256441582470a02381425885871c0112162b782d51be604b46f680c9090a091c11d8e051bde163c2c582311c0e37fc7018d1b0d0e3aac2f144858ade0b546f98067025a37b404580c9003603648a3911d0f0a1e9486d911b10720fcc70384850b0a37fc7018687219e140607088a11a3607440434485825a37b404580c90ade0b546f9806701b21e943c2883907e6381c88e911b01c2044c00d802d1c02121418c844b1222) (q (ReplayFast.packedGroup 6 0xd8c1808dfd096e142c2fd8deb0496452a180c5171a4d0b7e08d8d1b05c637c401d82d71be60bac6fc905f1bfa145c8e7876321ea51546fd836b04bd0b560d281e31bd50afea698dee856b486c8e7425f80e203b4015850884630afc01d90e2839f0b540fd411b846237bc08d8deb1c0654c417682dd05ce0bbc6fb8df31be237e4958849d07d61d2c722411b9c06097c1188def001a324c0e78241047e08ec7028dfb1bda18143038dff22d638042c3811b0a7607f4230939c84bf00349df41cfa532073c6ff81d1001a078e2fd819c839f54f41188def22d6380400681cf1bfa01ac02890210ae601a4a988c93093a0744173819d1be217f42f990d3052637d20e7c57300d24ac41188def2a62003428884a903a245740ce8e050bb6195c27f81cf223637e488e849d1301073e03482311bde00340e7819d033644f42ed83e11bf613fc24b882722361eec409911d04be498404581ff2749035e6ff8df301ae37c413c81e31c0e417403b8d1b0f9208c43f28def138e1274a9e40d786aa01a4a98856f001a433470385890b1e3804702808f0962190c06b91471066447486d8763223613fc95183e1056a423a06bc00d0482092c6f78deb0462035c68d948b105220ac86d876d01020ad40d2813483c70d541bd85891c02163c7028643011e54c42b780eb03c6346c01d8d5322ea09046f742d984960934a7742d588964982169cdf7012a0b141638df9093a0b04a9982d31bf60d5c16a8311063645a4a9442d5858253dc1f09533001a112c1d79261102220543b39105006a106c6f542d39bf2127416094f7049e0f84a998073001a105420b840f1bd6079488287e905a637d446c80350ec61da43c687bb21ee383c27a8dec85a71274a99900c858306b40dc9200830b09dc8de8df4826b0f840cd40d9896e4ed206bc00d0bb603360e6819c8193018c824811f1bea37c4046835d007643ea010d4311be5003616a8dff1e6e380c0068e0705be120c06b82d51bfe03346f580c9022600846f7823d1cca2094a9f8d1a8043003470382df01b2381424180d7026a37cc16a8dff019a37ac03280c90042009c11892851d56346c6fb877f030a20a441590db0eda0b3c0c18080830b0b546ff8eab001a381c06c8e050462346c0668deb0192019406b848305be1dfc36c858f005e522c7008f310a75003670182d51bfe04d46f986870906035c0668deb0192003411e8def046214c206bc48305aa37fc0668deb026a37cc06c8e050192035c11e82491bde37ec11887371a36381c7018eab118d035e09a8df3030a0f841608dfb05aa37fc06c8e0505a604d46f980d71bda03244ac92cb1be90b4e34394d4830b0b046fd80d91c0a0614a6a42c185aa37fc0668deb026a37cc03280c907e2061470382df223a1d9c3e482c109f212cc15a908f1be10b060648135058237ca0c2c1351be60b546ff80c90d0e0b0416a8dff026a22a46f9413581b2381409a836f1bea023406483691bee54cc0668deb00ca0dd46fd824910661ed48a38815223a44240758113030a37bc24b82d3104a228c20342d38492176c328865304c2061c24341858462346c09a836906ee381c16a8dff1dde380a09ac0d91c0a03346f580c9022600b424181350a5e381c16f82c907c244cc1248384826b380c16a8dff026a46e47034135819a37ac09a818501b2381424180d71bda04cc16a8dff00ca03240108027005a0b7c2c782c9106603b43b187370e364d5c2108df105a60b649578110826b54d40668deb0bb6380c06c8e0509060324089802d060204d41248dfb0e6e381c70182d521ba37fa180c2d51bfe145406c8e05005e023c0008e0100f6161c29d876d0ca2151442582e98ca6166a09ac3012205036601680d91be60ba41ba813506030f84164413581b237cc1748375019a37ac12582d51bfe178406b8ded026a04cc0648113005a324c1809133011a023c6fa8e0108c6355416486a7082e1c12174c0d91be60c046fd83ed05aa37fc08980cd1bd60ba48f0910901b237cc12580d71bda04cc032802d271a37d41b782c90e3610821f6c0d92a410ba606c8df3019a159c6f540d989060b546ff80d91c0e1a1c0668deb04961784064800c81b303646fb80cd1bd6092c16a8dff0bc2035c6f680c902260db424182df104a44cc17481a507c20fc46f78dfb021e12440fa826c85bf00bc16f42e981b237dc24180cd1bd6092c16a8dff0bc203240898825035a52dc1748d1a81b303346f5824b05aa37fc2f080c9022654cc06c8d1b046237bc1f78e0707da54fc41243ed805a02340478df51c020fb43528e8687df54cc0668deb04960b546ff85e101921a1c00643ed81ae37b416a8dff019a37ac089844b08c637ec1f891e12336498206cd533019a37ac12582d51bfe1784064802f001a1a1c70380d905bf02340478df513f2380206cc0cd1bd60324125914b1bf20b546ff85e101ae37b40998113104a44cc0d283e107e237ec224837909220b94a50400da4ee003428240d781ae0b7c70380d91be603346f5824301160b546ff80c902260084013836d09060fbc0769407021e346c6f78e03035a15cc7f4910307da38121f7c2df1c0e03346f5824301160b546ff8065019215bc2c4858f0f0a38047028e0310560fca06bc2df1c0e03346f5824301160b546ff8065019237dca9980d70f0a) (ReplayFast.packedGroup 6 0x16741c08545063614f435384c50e090b0608d82d51a3509f608d8d1b0ec60b5212fc0131bd6092403e80ef0236346c03188330ec6380c12f82d51bf9097e0098deb0492046c68d806300fa03bc419876307c2038406e80db001a324c16b8df702221e446fc8401081a06146f88231a55e086682f8dfe830b0a1496c4135802637ac6fd824900fa03bc08d8d1b28620f840098deb1bf6092403e80ef01c2046c68d81ad1bde4be40878df7026a06146fe91d91bfe145413e80010016489ca404185807a0b5428b91750ec6002c87a82ba826b01f40098deb056637ec077800d0bb61c7445684271bda035e1d781fc8193195c3234013802604d46f9401381ae0b7c06488210026380c06b85db0236346c28a8503070904d616b8012819301f4009810f1bde380c06b80ef0236346c00687630bf637fc28a80c929a60202064c07d0026380c0878def01ae17dc7028657019237cc3da80ef0236346c20a840b058253dc6fd8df9092a0982064c76300fa004c0878def1c06035c2ed80ef0236346c2fd85f71bfe381428a8573048202040c281a503720d846fc82191bf5004e06b82df04be08c43b190f5104237dc0648df306aa046c06b85db00fa00342fb8e050afe13fc00981110576073409a425f82363a0c68d42318236346c03e80ef001a08c40cd81a51d060202118cdf7019237cc06b85db07c23a241aa811b1a3601f42bf8185048237bc97c8eab07de0b3c003923b0f9d061603e80ef0236346c0318e030a2a097a064cdf701ae176c03e80ef01b6046c68d8063001a03240cd871d082a104c6fd8357030a37fc1188763006a49241608e051bde15fc16c92f91d56097e3bf800107dd08c66fb80c9101a00340cd840b1bf210546fd849306ae0f848ae8e0505b2121a0c2c5fb01ad032606b82df034a01f4077811b1a3603243b1954a8193035c0cb81a5046238146fb87d100fa037c0648dfb05a2412416481851be103262bf807d01de037c08d8d1b049a0322118c00d2495035e06b800d00fa046c066811081af035c6ff800d034606749a381a507c201f4077811b1a36380c28a82311bf610546f980810ec643d41f68750846301f400681a3033a06941f080ef0236346c16b8df306c248a4a9c40d7801a068c0ce9347034a01f4070811b1a3603348ec8111280a4cc203ec00d01ae37fc12f807d0b163814120824b1bde37ac18e80cc80fb035c6ff823100fa37cc12f83011bd609246fd807125ce37d41aa953306d21d8c3b590f50fd2523c8ac8df905ca37c2180c31d1c06035c6ff823100fa37cc1aa811b1a3600340d183e106d21d8c87a82bb000a141c8ec8e01060237f21b4c31d1c06035c6ff811b1a360b541bf431d84be035c6ff831d1bd6092ca7d431d81ae0b7e2fd8dfe84bf380c12f80d71bfe08c403e8df306aa046c68d953305be37f401e851722ea023c9d042df81ae37fc25b80d71bfe142406b8dff0a1608c403e8df306aa54cc08d8d1b00c6097c06b8dff0b0a38040478785102e16347039113063603ac16f8df519261b1434885f10bf2537216fce0304be035c6ff823100fa37cc1aa811b1a3654cc031808d26324474438876705aa37f425b92b9276a380470386930d890b5601e8517239d0b4e11e8dee84bf035c6ff825f2a76381212fd4751c0e035c6ff81cb8bea4c0a0c1c3e1001a06940c194a481af380c277823100fa37cc1aa811b1a3654cc82e80d70a2a15cc70381cb1bea02541b980ed00da37ac12f88cf04fb018c419911d22ea1dfc3b187c9000a02040c382ba84bf092413e8dfa839701f46f9811b1a3608c482e8e0709de035c00681cb1bf60de412f827d1bd648240498ded048e08ec70293131bdd09f61bc800d1926090c11e8ded1bde024c07686d9095e0544397425f80fa37cc13e808d0ae6046c68d851504620d54a998063001a20cc88e877f0ec61f242ed8081057606940c3825e839701f46f9827d011a15cc08d8d1b0a2a08c41aa953300c600340e58833223a1dfc3b187c90bb6020415d81a507e2097e0ce8dea839715cc08d8d1b0a2a08c403e8df306aa54cc00682491bd6072c15d87cf21ea1d8ca408081000e06940ce85db2475072e1248deb00fa37cc1f083e7039501f6118837b0236346c12f83771c0e380c03e8eef1bfd01f6701825f06ea37ec1b78df506a203ac118811b1a36417c6fe803d0a2e01f2147d2d11c0901f6a99811b1a360b6c168807d1bf237c43b58493063a440212fce0304be37fc11882d11be2046c68d803b07de1dac3f4953305b653646fa904900de08c41bd811b1a3652341698d531bdd097e11895330236346c031800d05a24b446f88e05007615d412f8e07051e0d6416482db07c20b646fc92b91c02023c3c882d521f5097e2c6825e8463380c6fb82df046237fc70183691bea02548c383f31be5072e0e58df886d30ff47008dff1c06551c1b4811b1a3624248bc43fd8462025c8c38df31c0637fc1f9c6dd1c0e0d8c1f942319bfe0da411843f38236346ca9890068463046c68d82e305ae37c46f9803b0462381c9de90f50ec6380c1f7c515239d08c608d8d1b007600342c78e031c0a54c41fe851525460f84118436985ae37cc1b48dff07db1a1c1c2c6dd1c0d0da670182df8236346c1718df100760bac6fc82d71be654c416f858b0b0a16347028e011c0e))) (q (ReplayFast.packedGroup 6 0x12169a98f228907016c74284e888c302647058eed06463c12226c01d005a05ca20dc3750921105e06f826c882b016c8f9440f820e030a206c05723e5102e8e5873c838b07140cd44078af64bca202c05900aa08da200c27307fb037c24843f381b609ca1f7c4db27fd04ae0958e5c87db1a5c7408450870b049c0fb437f820e0dbe02980be86d3050421681bb283649ca1b0d23d0a150d6e56790c4865b0bcc1a5431d8d964942181cb0b246a2d2a180c03106220c5c1b9817e85bf118c27842d98d6e414a169c6b9055a3a6a167c6cb0e750b2e36791fc858313840c842bf874e110c0b183da857b0e9c2218f14857711d41559224851f1aec1a2834f0e5a11c46ed8568850b15b42b484b90a85097e4ec846484631c3410cc745180907c6017801f02e1073e0e78aaf02822cea0e7c143028a2a0a0cac09700de0ddc7b1418f812e161c0764189831239ec78b81b71acd06260c48d4b03623aea0c4c1ab0352371a0c2c1491999060e0378184826b0e6414f94eb05f21f8c10283c4823705249ec85ca81bb1c249f340d388ee4a22065c78b029d020631a8da680fb079c93d403585322732010c6b506161aba009c033209a137ca6b400f88e61c1c921400d8d763afa005c575049a20ca004c57501ee152431081f10f521e9441c87750a56001c05140058202488a000c0011be60b5c08d800900090006000800d06c20d6c6fd8df5001637b423181fc8017004c6f5800b1bf20fac000807d06aa37dc08d8d1b001237bc0d680ef22e600eca9c400b80020d541758df68013000403e810f1bee0d5c6fd83531bea0d6470383551be6034c0098deb0236346c0048dff00161d8c226818e801701f497c811b1a36043c6fb80091bfe145400083551be6004c6f580ef01024abc0d89424801300041ab8dfb06a637d41aa8df301a6004c6f5807d01de038406d811b1a3600346499049080a103c20b8df927e206c42ed8035031e1d8a002c11100f900060008e031e6e37fc2ba828e800300146f9800f002637ac03e80df0236346c00081a5036237e420282cd09221124001c3a9294100060098deb00060b4c00180131bd6092c702800f000200840048dff00fa4be408d8d1b1dde5352004c0131bd6092c1474003801e00146f98001002637ac03e80ef0236346c03190fb000600ec8818df107c20a12000c0131bd601f407780df0236346c046808b019600040048df51bda01e423187630f1a477c0c440058236346c0028df104f201f407780df001e03743b190f505760f8400587d1026a37dc8de8df5057a004c6f581952596497c1218dec801700146f8827901ba1d8c87a82bb001e01f4077811b1a36018c0c1800b106503760028df10236346c01d80131bd601f407780e100f206b46f792f905aa0fbc10c8dfc800b004c6f5811b1a3600140d882e51bf1002e046808b001637d46f686df0575001609a8df7001e004c6f5807d0236346c0ca8005049608f47028def25f2073c3b6884b01ba37fc82e94d481bb01f40098deb047a37bc97c824b1c0a090c6f680e101ba036c08d8d1b001a324c2ff823104be0c0c6fe425f80ba12dc01982890c064762118c07d002637ac11e8def25f2092c702811b1a36145c44c8dfc839f01f40098deb047a37bc97c824b1c0a03bc08d8d1b289202046fe8eab113237fa002c1351bee004c6f5807d01de038408d8d1b00c620cc88e90fb12ba1d8c3e480050bb6020415e84f929fd06560098deb00fa03bc08d8d1b011a022c0658df51bda1b7c8734135801e004c6f5807d01de046c68d810f1bde08f487383e10042023404591348043004c6f5807d021e37bc11e8e0301de038408d8d1b00c620cc87d8763000600f404088251bfa1454196400f802637ac03e80ef0236346c6fd8249001e37dc0878def035a00840098deb0236346c03e800f1bee043c6f781ad1bf603bc1658df1007622fc03c80090ec61e34479863e801f01f4077811b1a36018c0098deb1bf609240e7911d0f9244244198763026a038412f8dfd046237cc1f89431059e06547018075001e0fbc1969396846304d408d8d1b046200ec6f88285850a01f4146c0df059108c609a80131bd637ec124811b1a36018c03e80ef039e20cc3b1825f1bfa003487d94d3036237bc6fc82cd046237c212fc11b1a3600f412f41cf826a37ec0098deb00fa037408d8d1b001a023404780010012002c6fa8e01039e37c414394971bfa097c3b1878d21ea06546f982cd1bf206c4479425f80fa03bc08d8d1b001a0b5403c92f9057d073e0478e010012004c6f58dfb00fa073c6f7825f1be60fc425987cb21ea420c3b19397255e176c8a7425f826a0234a9641cf8236346c0458ded0002004c6f5800d035a456c0ff81f6826b37ec09a8df304be073c6fe800d011a37d4146808f1c0201f406e94971be200241f080131bd6038408d82d7022208c43b1878d272e176c8ec8dff23c2381413ec661283108c603e80e10461073e12f800900020f840098deb049201f4077811b1a36073c6fb810f1c0637bc28b81ad264201ea0e7c25f011637b40478e01011a37d400483e1002637ac124807d0236346c006827d25f237bc0d68497031245543ca81ff102a073a13ec3e1002637ac03e80ef01c2046c68d8c930a2e09f43c68189036237e4200840d05821dac3b687e91096) (q (ReplayFast.packedGroup 6 0x1cac1c786e115521af456087130cd213e432a8887114e16a455b46598b5218f48e044a589f21c4c3958879092b22147c8865488a711e425287e708a6445c25287e708a6250c238872d0cb22eec62f81eb0f5e10dc91a8a730e3a183c625931d02921254402880910a21ec443485c9250e49e4265854b0132147c9298c3c892b07ac8a1847d092a1cf4865863b274e1eaa3d7c7af0fde050453247ef98be1f360f591450fd61fcc40087b12286126c86547af98be07ac2df814927d634d43f587f316fe42d440087b10e3a346a32cc74708a51816852914488a71f9c2528c110fce30243f38c170fce2f543f38c1b0cd21cb423c8659154e0c6c83181eb17e626d44dc84a512861c6445f8453099619e443c8801228611f439d831d26561af460e928d1fb6353478644538e3219a42d981eb136626dc2ec860f0272295431182530546082c3d787ab0fde21dc43e90b51002451433c8453228610b426786e50b6211f43e686050e7519664a187e708f20c6c5538149217a213442b90b50f66418c0f590cb0cb24d826b3c253217535660f58b0a9aa72c8454081eb1625353605982858e5a1cac1424d359b0a43045854d1ba286356423e8c5f263a4e22532cc4b0c1e29ca3f3c7430e8a29944a187e7094a30343868d1b18020e645268c0d0e1a183c5f585a7217a21343ac86691815324e38c84b70c9e1422532c4a508e21d0c517c74517252856052910d22410a3e14786e09287129423a8ea290330064a6647e7894a11e423a87e71eb2052475147e7894a11e43a284750e863ac47518f590c1e0504526479d8b1214ea321c091068905e6017801f02f106660cc81368b2b16546a684371481129630884a48a0b01748db437d854e0ab4019426181fe0df43f38260839f073c5328149145d13d610587af0f561fbc85a9317078112964a1860d08ea11c46498d351aa605243a287190c961ce439e847d094a29b452090bd03d61412252c7450bb611c421b84a5184a2ee408d84d918c1129612884370d7a05243a2847908e20c6c50a90bd10a6215c44a88190f3a1ecc3fa84a5038206ec321821109ea36141bd93a301320a643c783450d9644b41798bc30d321e0a6a9cd530e8a29a26a9c43704a205043a28bb32776311a69acd35201535362ca8b169a6b34d43a28b169a6b1d145a4943b146d324e4a1847908ea402423a84791422250c306847119261d145594c939926349e3a28ab69927324c3a28a92992728543a28c04942b4f6485e49438c1a11e423a84710636250c54e8a1115322a3454090191429250e306894316422c745898a250e32192c39c85a703d626c485d884d049e1b2c85a86931d3e18ac2928b1a928718344a18c9317d2291c5c687190c961cf421d814103d611f47374c938292324c5c88a4b0462346e21d8ccd917a4512649c1490b4e42f44268855216a200445d8453147e10ec9bf872088a70e640f584530c4e11f431d9322928718346048bf3180a418c85e87190c961cf40f5884d08fa250a602cc0529f2050c0a08b40980b29a450d8149146d2cee4018456961711fc7384b0387324d8a508ca1116062a1c21e8a809607284421d8437154d2b3e26c811a95773ad47b781a71e1d2abe16b8d5506892a469f285d895072c0c59b8be508562dca538cd4d06891f3e3e78c0f157609445384a238b9648c43014a19887210ec52749f98dfa1bdc38195368c9f193c97d49d9826607ea4ebc15702ca00ca0e2c1250389271e3868e2a92db15dca4849598af2503a488c5732a8124260ed940c91e718cca1943bd888e0ef246fc6b7246d236607894c0919f00dc74548c7839252ca460c6b1290d0dfe110837e917f1c64a8148ad8c624a3a454c47325a9228e1d98fa691431ac47d048738d72496a438ce691ed121be3848fe490731ac484d482991be4c92260c4b709821762413c5070ad1205e083926c902b2c248558b48884b041c2124813a76e183c95b48118486532a124c0650492451a406c0570972156427347e586e61a9492b46898df61a223e9d3f920391e5633487948fa312dc27347cf8f9e094c12b8aa48f9f286452947cba87e410a3d4c6b929c91e96218879b88fe1e1228ed37909aa14723cac79b21291e462d490c48f170e544534785873e0fe23bfd3b7198d1dd63cd8d888ea30ebc245874b883e10846e880d08e831c6c90683af0916374a36fc5a7217a189c09c94408d93099c9be46c78d764a4a362c6930d6e09ac94687390e7e1b84378871b06d61244349862f0d6e3ecc46492370ad2015c08393aa8d8719a426d879b1dc91a9e383817a8d2718bc33246558cd21a2a324c0b31255191e0a485ca8c870524105463f89c613a402b90728c4719ec99f86028c131c6c7fe44838bae120a303c05b13ad11862308e0b1c19181635e868c86d3061c1b4460387320f122ffcf5f1dfa06b46cf437586ea0b222fec1eb04a211fc86592831ce117e62928d6f0d2917c633491368bc71acc9d44581873e229a2b7c5730b39159e83a867a8a7b0a7c298c87b0fda14bea89867a837f019403181be8a5718d411c822f08e64b6a1f8cf8b1f3e0fc47784505a53a450a281c5731cc914060a08145153113d68a083c70282051454844f183e219dc84f801d02e112ce33487130ddd12be1cc86c6895b1c4c42c88850959125e6eb85491ba9) (ReplayFast.packedGroup 6 0x281a221c7871a46279c2d3870905b21adca1c862f0ca627040f58c5f17aa2f4c56b82f9174e2d7438d83a7245e0a1404c8d5f1486110c6ea8d9d0c76192c313938b03f22f2443288671e863d1438788510fba04043ad90bd064e04547004d9d802e48bc33287390da649c26afc9b102864aea62fc1eb0b4e1adc3a2943b15d630b452d82f918be18ec49586270132219c9c587dd09460c9a62fc0171fda18bc35b866503c20734135928d0dc21cfc16b8c5e8f0f005c7f686b70d961b843c386cb23321ce438d92ec9a9f113c3178a3307ce2fd4692cd2513cd34b6616874517a534962d38d1b138207ac0a490bd109a215c85a87b30c4e3c4486549c193822aa268dcb330e8a2c625fac6b7017600341c78d9d265249a2519ca3317552ea69708232974f0e7c33582f91e6a115c35e88052222222438b8bc88eab015c3aa4ba58d7602ec1a64ba3802e48bc70a44c586e2522426294c49743042411a4967a422259c460444f889e2f143a28c1e973f43cc1a54a05873e1c44444444f889e279e61287451795113e5028d2313ce28ec2d384db089e3fec5e947878c9a4192227c5a709b62e7c292866b0ec24e0c5ce863b10f221fc35e8739216a223c38593490d36113c3c34b9f8e8a30b25cec5251075279e4f38a3b98421d145e349e79a46136c36589e717aa2f443ca8bc90e8644445e649e789b61d144f38c2a940b2e945ce8ba11756136c51d8ba9174e136c3ca8b9f0e32281251dcb9d0d961d0c5d19111173e1e545d34a338e8a2e22502c52509b61d849cc883a93ff1af488849ef805a500a262c6fb098a380c90a49e7a8b24fda4edc7130cd246fa4e0c745152926d62239080935b30845058c28934f1c144d0c017207d2646a858c20931f05544c4c01717e925fe26d8bc692ef506435449678ce6526a4b1c1f51465254e35b90669273084c1364919802e05a47cd49139226296c2188b70922710cc21e8a3a91f704940ce48e39f4a067224bc4971a5923862898fd487e30fc468d8eeb1de512a625484dc8ff7079c8b347b78d6e34d23bac16d01a61c0ca6b4263a426179212ec1431285031e13180c704b91a262898f848c071364334877488cf027c19543f791be1a4c28f83f58c7641121f6c16d29ad01862b984fe80471c0c2ec4017802e10a403080230e8a2702073c479068d01be23c806e80e321fc89b406f817601b635d834e80d7090412d402582da11dca6b870307b1005e01183f700461d1401183f507da01ac0738025002e258c4e08467092225dc23f80710d12144c0368a0509f2353c4f3406d80de01b448c8f1a88cf420481590bf053204e44ed89ff09b24f742e543f580d61c6c9e943ed87da10cc21e88e087db258c21888fa80d7119c0118ef70046238c21b843911f61edc1f6861313ce1fec4ed891300de0fd44bb806b13de42f442b87f50c060a64499c6dd05e1244e036806b027205240f2826712251fee30989db0b4a1c6c036806b0e72281431d8661218a07943fd885a91c7270421c893887d30fa47d1407180e201bc03688e292330fac7e648e39f9e3c72344c06f00da01ac6d083eb1abd0fb6036806f0d1201c432592a887d31a1c7d543e78d720372011c98f12a626d44bf89a71a4a24cc6f4843511c626244b3839f01ce124472e806f00da008c39d82cf0d7a26b418c8671027a246417c83ed07d20f9c77d49899c82420481590bf053204e44c489a109b219a479e867c931f269c72e897f1c8201bc0368423083a1a24a3e83950dee0ebc7318739131e26b435888c11da653124c7c671131e192c3db498f8c76263c4c891c09cc701bc0368e411cba108c20e83950d1226d44d3870d12fe01c435e86cb0e6e26b43058671131e13e48c589918b52264272ec9a70f6e37a44da8e5d131e1c744a984350c22238a72ec71b12fe13e44da870b1bd201c4037806d12a610d44718e631dfe184c1f28e5c9cc737a44da843511c625fc1f186131cbb26844c4866909b24f3a720c4291bd138ce23782d8826b21e444188010fbe1fd409a4e2f89aa027c2cb93728aab027c2cb84d50aa938ae35486af06e6531a713c37113f1389638d85e51c37122c1674b059aaa0d0c22c834e8a472c142914e0f8d921852706c489223e18bc8d14e0b812603b2582cb05040e080470d4d8f8aee44c26c6c22f0bca07f2249ce33092636346c74e079cc640dc2a5902e9c0b02240478e269c07161c2624e01893a06bc8a94dff88e211926fed04d0bb137ee93a93069bf307e409b4df78b522fa26fac47f152512169a984851c2e15347964df3804216249404df1810a37be13581109bdb087439f4deb89f2080a6ebc2c505e136fe50c8c1714ea10dc5a74d439bae36fc0d58d429baf06a40d88eb49aa339d478781b71abd2cb6238830b2369124e6c6847d09262cb46a8425f84be11b26eac8d121ae107a411c91110464692461c0951185374e045917e9b5f3e64720831f1f39369e339867513ad353686387209a6b1c1c8e94d1b87d63e32519c153045d286650c90e51465317e1b58491074e1c6c2114c4b88ea0aac1ef4c3d8ad2042443e4a8788824b32532c7030b6a16dc6b880d29287136c79e913690fb15a406785628bf316a40f585f88fdf1f9c33490e08fcf19a49bc4309861219d498a47af88f22afc23a8a8708e22a4c1cc8453156a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2a3cdd0f90d251586038860d0862348c3a28bc90e1e2e247208bcb03d616a42b08ba717a63c7417c871b26ea1156401947108fa1152377cd6f26711586038860d17922f2c2d48b890e0e1b2c35887870df21c6c5e886ab16ba19a4179839f1ad21bba131c47304c510c622785611a5a2704038860d0e0e348c09084310db628cc3ab8d1b1c824fec14f87eb0fee1e6c79a8bd49a5b15844e080710c5a0f9c218870702da11dc65e8e1514ca348c16c94d7273e079c36d8d2c886310d42188bd49a5b01c430687571466348c5d3ce410f0b1e145e98ba70b522f2a2b0c561138201c43838d230db63c7469180710e0e048438d8787146634b40d293111c82346c14f91410fe21f7479a8bd5185a12649054f3587321d149f18bd09a5b28cc0d293111c82346c1cc829f22821fac400845105f234b23c3c6cb0d621e1c1678739098b13144b34ba992262d722b0c9c100e21c1c0b68477197a348c36d8f1d0e3639949178ba90e761b4c2b04f1d9e3a2d72798c1eb28bd3cb60f58c249e4b26d41a24f2390f2223ca164f1d8e8a2dc278dc429148613ec21a846f0e822d72503c2f9140d3c5e09b82c100653c4606f82729caf0a9c743834a8eaf1d5c6114e5381c209b2242c485092e06c4698cf1109af135c2a485471ca5135e80a854d1cad125e24b84d70a8e15346984f119cb2408c2a590169e1f07f411b4f0582da2a1a77fc16d20553b3614f84ae8f0b11fc58593350f09004e76680129df730a4598cbcf08722cc277bcef716652e9623c8ba48ac318d4383872f253615844c892db04653bde14f8aea8ac318d42ec866124ba08cc2b08057297207f25d4c16d150e18d438384770e5e32f40b6849101be2ea453286350bb219848c8925c975311dc0b6863505560f743308ba89de711341ee4a3ba09e07dc1db924c81870424061436984a20da2038c071147537f622c896680e301c42274017802e37f2461c0171185382e00b8e0a9bf7005c6fd4da7802e369a532c01714c90df600b837c93af005c4eb46c5802e1b12778c01720c9063e00b818e8257005c0954eef802e4e42165c01705953bb600b92d88027005c0094eeb802e548a75fc01726153aee00b95069d73005c9464eb5802e4a12454c017115136b600b8dac861b005c1864eab802e4082746c01724d53a2e00b8f929c67005c7924b29802e2ca26b8c0171ae135e600b92aa9a43005c9714a95802e4b9a4dec017137923de00b88f694af005c8c149b5802e49c24c8c017251522b600b88ac9307005c83b40ed802e03b2019c0170065128600b904c88871b2c1858e8c87ef1b2c940830b0df24844a0c8738830b254c04c8211049e09441fb8a5680e3110c0c28bcf17aa01c454a84a109ea2c640a4898317924b0442b87f51af22d7438d8f03245e2f2c324856715ad260e00b84f50d6e1c6445f864b2222516c34986cb24e2232483944f58e1238ca250cbc509b613d42508a4289eb2f1426d81430b96214c43f93f717a101c64c18eab178a136c03884a18c222f243ca8bd080e3260c7558e8b16322f2c2d38bc51486475c5e888530cd201c20c2c4431a4213d425089b50e8a2aa459989910c22308c2d28eb51d7218ec3268c250c922bac0c284cb0b92214c43f9400830b237c28f81849d733c0c6158fe116e13ad62218c1f135a16942e4884d10ae42d43fa8d8516e21c6c2458f03059e18ec6168903184926d625084f51a42110c384846f0c220b643a28aa9135a308c2d289b50b9204e4223902a936b11bc38482d9183e214c41f89b50e5230947408aeb013e154c2928c2d088e1b2c759d0811d5f0b8c3704e8d92ce1ce24dac87f08de1c249098c2d139a0a644da44a189ea34842218473265e3aac2718745135a005c1338473265e1b6c3788cc328b648bc25084a319f233bc0ee94f08db718c423981212426010227acd2108863a3498886db02ea1d1452d8aa9166630141288eaf0d6e18bc27a84711d722baa27acb33262213d46124eafa622110c27189ad1d6e186c2248d5f8916488227ac2d9193a1124781920d0c76079c27a46db9d1a348422184730c621b6c755874514b62ccc6158c25135a051433485a70b9221348778b710916357a755c01708e60b645fa86f10de60104a2d922f059e2304076846321393a3669084430e1211bc16c8e8b0e8a296c60f89ad1552050c30d91110d7a1b2c6168c250a4a169c7bf8eaf0b913a2e3848631024238540204e898ce64f32742d4b508413a0e1d7848b25413a061d4844727e939f636385e3008139ee860901e86e30dc41674e71818604243704e639cc62f12732c0170e3649aa731cee5179139768b192209c832b5c3a28aea9c2b1c2423b92129c07465c9ba4e018cd20e7c38a91bf1615192600b8fed0d6e460c37086cb0c924a326f4c7f509652816502880508ad368637e87010756367616790991181357e910861a8acf0a7c0a490bd10a6215c43f87f50acd110e51d8443089d353e35b8ed29a4b31e4378838f00de4db4143885118bf0c6474383710e7521461c786b726511d6e23c80bb1a3a08dc28f921e889f113c5ea8747184d113e3a287431799110e519844f1a9e1e1c2218d2310a21d6c4f348518c5e34923adc6b710a21d1458c8bd30eb62b5a428cb3315d630b43adc29f05f236f426590671b56026428f87e3254a) (q (ReplayFast.packedGroup 6 0x2942713c8b9111622cc7138f93163129966098a6516492b265bc87210c3a18b445a87ed0e8a19ac3d4804100e22b2459393fb15c92b2645c888b116a200c4598e2715923e4e27c8f930d1529963388e2687db29941f646bf94922c7c2168a9a89fb19c435f84fd0d150ae633886c105713e4e35e88590fee28940c383f90bda11f4a254e7da9560d3a733c347069e4124a554a139f26284a713c8b50fda22cc73390ee9abb254c46f86b70dc24edc28382eb0fa52e5e5f084f511be2e5ca314a6f8d7211d43534a17942e29bc6ae8c0a8c9f193c97b498f8752263a182c0270609104e37e8412997b18dc73e4c9399263922064c5750191140e07c8502885b10b499e4a65997a2992327c7190c9d38160458e0488bf117c71348f38b6a23ca7edc35521112aae1d38aaa9d7f00ec8ad40ff81fe4f6a002c2410009032612080c88013091c00446a1898e1a8212cc6b504b12c3e587949495734b7c75f43b5974a0ed468e44cf899e19b433c4a179542285c12b8ab89fab1d1458d4fcf872e43243904fcd8d721a9a7dcc6bb1a7702cc69d4fab8172016c2b64fa780a6013455782f09f4b46549f04fa38e0616dc2da8d7107b506f631985d911e606f273fca6511e624620dece7f099606f41ed4fa1816e017a790c4771e413e7e38188f31cfd10561d4870923e6105415780029cff0eac57582c11d150fe60c38e7f07f13e7624689bc9bef37dc5f34f9b97f24b045f64f33873e53a24c7c44708de263c8154e3182923ee4a53430588e200bc00d8ebf060a03b258ac38526352b2674f8b1f162a2b244f18b069c3b027c0f592f093bf38c470e89df1e653e6675c925096f31c345bc4b0f961e10bc2198b26961f2dac21c8b0e92333e6415782a912313e6623b923907be05a4745491988ee246474583d89f2710d421e8a889de70eac7794f8d8e8a19ba218c39f08612de6387871116f13cb604f8f2c9f0b10cc21a8a509ad335a41a34f698e8a2c9a7b1c39f05f242ca7b0c447217d3d1635d8d349e872b8c60a82f917293cde2198435149d3cd63a28b249e631d0c6054f2d8286000278ed3eb02923ee241ec70928d611dc0af883c9e3710bc78d4b0d9cd22c3478dc43316493c66a5a93569def1c3c386874517f53b9e3a2874315c13a1632680ec9c831b5429d4e1780aa016411c4e158e862c8a700c48f0da64eb26efc64b0cc9020630980809b9f07643324d919ca61992515ca2b087610e45234d6f88ee26ea377c125024e1bba515ca2b087a2c726b4cf61069534b62c3887c9a4703841394d1b8e3640ec1a18ad6994f304c5f68bf9182a2f7c60185a5184719c46534bd5a13e373a51ac43d087228d25e8c3a715562f2e84f8f1882330e3c08c4bc9a9121ab25e2c04d0bb12ea62659094974f07840e684229713123c0764b7180a60d3a209c7030826182a575c16f15d52d361d787bf1d0a0342206c563081a15a25a1c1cd0cc9004e0b08012966b3cc48a24aeb82b600ca56bc3af0916109ca5a819d08da00b49e34a8587664d3251dc3af08e6483424594b5084d28ce5ef8439166927865a1843917f12706542843915412606319856292fb228c7fe4977969a10e460942bf855e0afa489c06f001a23ac02e8cd090c3169ca309144907b0eb4318826724ba048416c804b100f3ea4332479b88f202ec31b82348f0f1adca1c475b8c6e1d6a0c2c39f05f206123c2c6cb1d0d1bbe06884268c9337442134605a7ca005a262c6cb0d62131416745e98d961ac418e82cf2332158637c89768aa319ac402880710ee1f7444a867f0fc6152c34d44d1a09e07dc1c28a9088ab43bc813443185f23642207c1eb054316a437741858a4a16a40f58ddf0c5501c62278071030a0a843098a5a84c71ea4383863504c50e8e32686488543113c0c280710e8a184c5214185889e01c4306862d086206943838d2305424c441d18fb3081e2f545758ef71666308c1288141078e1fac3f990b50f62084404f8c1f030a132c4a3440f8e8a2f2456b8b190e1e0a7c0a088bd078d0e8e0d282a1262210c41d18bd516662eac12881411e5a18121d1c2a1034a4c44038860d08621d145e48b8916320e86387814119990a8669180710c1a18b4218870707ce115423784f50d4e484c1508bd5297e09446168c1f184611bc0ff81a5184a16a429283a303ce48341d0818716e10e8e430862a87430ea42378fdd034200c42a08e17081e3b9a150c1ff034a0a8421e8f1a8543183431683e703fe13d4720870708de484c3a28bc5013e3904150871b0916483451d93ac85432f4c5e58bc5179225f44c081a516ba27845e885a90a4a19ac3878721116a22ec43d883d10c62244453875d1c5a4fdc2a8905112061a6c7bf83a107460a84268946f0aee091c17a90ec88ab10c469180710c1a0694383845517aa2bac5d58c2304a23cb42b089130e361e1c616871b245e07fc61285a90dde307c2f482d88ac301c42188bab1e5a2f54128860d18462bac0ff81a50e0e30942d48561185a1e143778b71183e1c6c16c922f0bd30a1404c879b0c764e2a2b0c0710c1a308c61285a917562f5438387870e3630ac7008b7088ab348c21880710c1a06943838e410ac210d45d4843d0e362f245c487870e1e2f4c17c871b245e07fc0d28bcb03d616a43778455178a216c16c828501321e6c31d85e9035e) (ReplayFast.packedGroup 6 0x21721fcc71107f21afc39088b510f6213c3c387748d7f0fe400a83b504ce1f1c3888721116a21ec4278775258a1afc2d288b310b21a4c31d8071270a431460947758b7e1dd49c28e628f8f1c4409c815f0e4222d443d87ed24e6435459243f9876a18c400a82670e220fe441684770466079c3e3861317da01043908b8d056e22d41cf8b3a905b00541da871107f21f1c39088b50fda184c1d247c784ce4b143099055053b0a745f643f98e2204e40b0815f1f9e2c721dac71107f20ed43a18429002a2fac5fb83030b4a057c23b83d907be0e5414c8c0d181619c44fe43b587f21d0c1da477597da2fe45e7939b17bd0ed63888721116a224443d8beb17ee302c70185a50cd64e0c7168bdd0b02132c14c8b93076a0102360cb1d25822c7a1fcc635002a05841fc84290e8626741818477004a0f6485f8c4b1cfe4e7c2658c0b072a2e4c57081e727060be493f887887f31c4439088b511221fb443d8743179a302c33593831c5a1644265829917ba1dd41da83f88d7f2c7c56e8e7317f119be229872e8c8b0efc37387208b9741f446445019b4a1404523445795422e547a1839f08ae07ac601455791d63aac00641e98d72037c1c889f9068d01d63f683972845005603a93870aae07a403a80150e8a28e45b48a890c1a01c45b08143a70a13640a18f3c8b5b05041e345ab8e8a2da22abc0751f1907a63a28075002a255c33791110c9622b20c0d09f1db101d63a2871103d2060439088b5109e294c03a8aa50aae2fc40a185cb182a13645e9455783d2155c00a407580ea07a400a855717e21c440c08c151c061e1c5f140758e2207a40c08721116a1fb400a87451d3e0604529807517e2155e3068ec0886b2f540b943e397ae14945f442b7971a0be456d41e983d20adc1f187111e6e1c8445a884f0e8a155a1f1c1e90e8a1c4427e843500e236d42d38a4a856f0adc0f4801507c61e1c2d58745117e26947d892212222192c1bc8eee8b5701042d58433086a287451f8a4505f2136c73689ff1d950f8e38884690e4222d43f681e90b561d141f145ab8e2213f639088b510f64e1403843f996464fec57042b78e8a07a438882b71e6e1c8445a884f07f213f42abcaa1149e26c460144fd85561c241c7812100de302c5e78bdf26d6300a1fcc7111e6e1c8445a87ed07c7293c03a8b24856f0adc155801508a607a43888071270a21fc45c81b708521c8215bc71108d21c8445a887b1c5a0a6400a8453089206da0f4c01503d20f8c15b87450e222fb456d8a47086a1c8445a887b112238b414c8eb122221af4a1682f305f22e3423783a90082000c235904f07c90ade3a283e303d21c445f68a47086a1c8445a88b910f62f1c2c88bd70d7611d41c782b687c707a43a283e287cb1c6438483a916290f8e00a83e3086a183473643e387c600541f282b90e221c8445a880310f618343a180711eb22b842c88bdd0f6e11bc6008f6317250f9600a87110e4222d443d83ed0c1a132c9c18fb087c711d415583e3085206da1f1c711002a0ae439088b908ea0e3c35c82b79f2251720f4c71108d21c8445a87ed03d20adc3a283a597da2b6c9fd8b1c856f07a423480150e8a0adc15cc60d1f610ade3888721116a1fb443d93830996183415b8e1527f649cc50e814114f90ade30685b30fda535c09c92731d450a765eb8591178d07a63a2801508a61c442348721116a1fb443d8449036e0a647168f7d164906de1c786b91ccd0606219843514a504ee05780ec802b005430d41238d1e0fac2ab4075872e5112024c7091add00565bc8745002a2db44988c1914a62ff421a8721117222cc44587f710b22f4c27c83f90bd617b423e86e90c764d3c34540158e861d1400a846900ea2d9c5378b6916d62d8c5ae84f914722de402484cb1c924e0c44088310a3606dc0d885d7034239e2024cb6316ba13e42348429004a284c024888710f622449c1859102462d7c35e948511bd0126566813b16c62d7427c8671147210a4347868b0d7a1b040918049270620b4440851b0f6206dc0dc82108277026404f895316bd048e5668b5d09aa2d7c35b895311be13d437093b70a0e2d5488782f91fea145c6d8404992aa254443d8e2d2706133c14c8049053a391484087c716aa1d342d6813b030207a41d2812280eb2de47c2874500e210d452484f90ce201d4443888d056e217c37683e50bd501d621a8a4909f219c434783e307d60adc42d80750bd50ade45380758b52292a00acb790e4222e444588b510f61d0c3a2801516d62d8c5b38b6917024e0c2658b5d09f216443458b5f0d7a357200acb790e4222d443d861d00ea01c415b93830996005215bc721116621643fb88b911161d145278bf91826061c27c86710bda1a2c1fc863b1e1500565bc8721116621643fb88b9111622d4448887b0e861d1471693830b22133c024801514de2e5a00acfd10cd629bc00a8add17b2237c27a851f140e2e3a00ac4fd09f21a3c3458067056e1af400a8d5d148900560c383f90bd617b42d685a9049a0054322407596f21c8445d875d116621643fb88b9111620bc45a887b0e8a1afc2659383179e293c5fc8c131346267c59284f92082061c33882b909fa43bc1fc868f0a3617b4a3785ad0b560adc03a824d21d91afe5bc87210c3a18b445a87ed0e8a29943358ac90d7e389c5938aa3085a))) (q (ReplayFast.packedGroup 6 0x39d20d5ce9303563b8273bd2d11b22143253bd38327ee29da011c02307b539b67d185d89ccf2dcc3a28b5e9cc72ef417c8afa9c73447c2b64e159c2a2ec2145d23d05164fc26cbc2af055618c41d683cf03fa4d426bfcd7f1b2e3dc26a8c11101d9350e6a18d509c6f424c1784e2796de29545748ac917fd38565f28b7315da278c6214df78cd21a2c95f867a933f31444cf8bb293f31c0c4fc43bd85560ef40db4301860234a26f0c04b03be08e26b7c6731add27f63e989fd11c137660f58f1e8297052c1a34db19b6236e46264dc79b62370696189cd18e136e626984d9187d36c626a84d9186536be129825118210956539825514a936962428d959b2a2ab20d8c1b10cb5365e2898f729b2b2ec45b98c390bfa2f926c9c509276a4ae40758bc892c7258c6bf4d6f8d62228645086a89ac729ec50d8a6b14da290453a8a63081e287a6aec6d50e7d352e2428bb1155a30cc85d8c389a933dfc8f886949a5314dc90b4c4991b6187a61dcc4909a630ea617c4d509b230ba656cea91d9235247528ecf20ba3b42654c1c70c1523362898fb48f8b238446685150a2e3fbc3e29000919b23343e28dba979b40d4017854097030d245c08d47034e2f325cbcdb70a9a34a25c0c1a917022e5a5e9c517179f14548004bcda7de352a5cbce950a263a5a5c0c1b3035a39dc2898e78854b196c5c085170a2a40047f782a51f592e0632d8dbb119a0a946d74b6d813e14947de4b5d805e13a259dc53f279648b258cc31906952b260c38460958b2b146cf49fd87d60d261a489fd15912c5653d848518852b267568d62958b3f0c28a8fc6858737641618de095471aac3568097134129be02d84e892c7258c7bb49eda6061322470c8e113d929960e38422948f00bc00f8172947336546cb85111b25284e9b78e2c91c3238428b85151fa523864708fd8940b00e401b800093ff36dc2888db8836306c41a489fd8a2e144c794499d9c72145471b47d38fa62674a138dc693f31c0426449b189b23cf49c2499f85f22bba4ced3f30a2237024bfc091012e15924b1c5171ee1255e26c93dd1b11254602d8607005e05ca498c64b1cc9229e46f854320fa394c34948738746199242fcadf234e2b6a416c87b11224e0c9dc8f7e8eeb1c343878bfa80eb2f7426d8bea802b01d400a938683d307a405f88728b833fb441644fd86ee1cea00ac4fd00ea00542e0874516d22d84308877516c517062e084fc8f1705241e345b9959a10e456244fd9f1a01d63a28075002a3054760885f17fa184c5f88c190c062f4a22bc6330e0e1b1a1f2c795183101d63a28074869b0254048834c80eb005403a861109fa1e2c00a80750c1e0f9475887431eb23ec45708b930cd60e7c17c8c010b4e07ac50243e588ae13f43c5801500ea11bc3a48447131e40ac2dc83e489fb115c3c384fc8f17005403a8611002a01d422b878b08523a049fa813d111b0eac1d2478b8c1e114c38887431d623ec460085a70e4222d4335878b2869115e4468075002a184422b488d80ea005430888a7002a01d427e888d0e220ed43a18f591d623a8c7d88c0102920e5c939866b0b4e4732453c0150c1e01d2446c453107a155e05d863708a61adc38c8d25117e516c1c786c11b5a4db470b8963050e155a42fc611002920f635c8095012220f227ec075002a184427e483d99520d2a417c4d512fd13f63a284fc8d8332b452b94e701d913f603a80151f621d0c5ee860f1d62463c2d38c0088af1d0c7d88ea315c20c0c73943b58e860c0a03ac74500e90e9637e8e8708be1cea15bc0fd00f50a7677886e0824714947b24075856e0e9427e8c130ce21b045f68bf9085201d41da8711002a01c427c882f053a216c4438122853b200c14e84f508ad20be38484750d72312c74082ab071e4fd416c8163069e07a405f42b78d820adc03887c71b691dd67aa8070856f1c4403a83a50d8213f43ba801517ce0adc42d888700e22fbc27c89c707d61f1c2f5477588521ae43e387751b6a01c23bac4750e12414c9fa807117ae2fbc1ca87ee89fb1b041d28075076a1c4427e8bed0e4222d443d8803109e20bc22b84f50ee920be384847505b21dd227ec075074a1b04417871109fa00549ba82b78cd621ec44886791c5a132c14c844721020a7415b946311bd20be35c84750e121c448299375053b213c43d877505391f1e3c98df6874b1b041d2842f1e363e0c42e43a58d820ed41d28b2515422fb43e381490fe621547cd43a580ea1b04388801500e21c8445a887b0fda4ddc4c6829d074a20b61d186c48f8f2c9455094a717d91b0603a85c18c2600521fcc66b2a1d01d603a87431f6201c475881bd9eaa2fda03ac3f90852005403a871100e21d0c7d888e517ee19ac60684f9037a216c443868f07d617ac140c5a9180106f60b3887b050216442d181bd17b90fe63888721116a21ec1fc8fb100e24e1475843f98e221c8445a887b00ea00540b387431f6201c414093830b22168c265819117b90a0633587110b023d845c9407587f21c4439088b505023a8c38885c10c661c8445a887b1f6219ac9c184cb00e9170639088b510f61d0c7d880710b222f721fcc42f1d450a061408ea30e220e5c798887b0cd64e0c45385c11d610a0642782810d810ed600a83b507f210a441e83f9085e00541da8b1f16323c6c7aa86bf8c26) (q (ReplayFast.packedGroup 6 0x267413c8fdb0a2a01dc7c44a7f951629fc5648ab497030b940018ed1035e111c6b1844105de0b6c175870907ba1cac6eb81a106c22e046a8c66108152e0691780710dc22e04369881926d235423c0c78121ae1cea6ebc72b0c5a01c437d85d909964f948f1819f062e1b843958fe30d7a1ccc6c18d7d270620ec43c85931002129470a8b9d18c5360e61f8c61177a2e0c6378f0915f535f66388c5d1ae312949fb4d3f9a7e29526b3caa714aa2e6c6048bf31ace30426b0c6cb1d29357648b88ff12f625944dc85fd13e535165748ad5143e2b4453f85fd15e934fe520847f147906be0d782bb002a2f7635a8bd18d963b4a5d7c6b502961abc355801f1c81234669f8e8f1afa06a476e441b9a8a360c0d38d60854b15b402980bd0ac6038470c428b8a764ec46ae41af9dda106c5d788d108360e9c776828b054a06bc24bc497005200ac555c677121d125e319949f0e3a1adc1d387091c0222fc5e587b71b9203b4778856924de447c05684df006635c46eb41af88360a9414588d11dda125c35b80491fda18bc35b8611155606bc52388a6892f125c30f4ae78e121cb45e84aab8e3a0e9c3848a87273a1032543c709254e2f2c6b84a658e3a1adc1d38709117e2f2c555872d1b921032530c0191545125e384841b074e234414582a5057a0afc38e88bf1b9247cc93782d124490a96145841b1dda0a94468849712fb184c31986b7074e1c2438d872f0c120b142e882d1254d125e24b861c8ba31c240b7815b0ba1125e152828b02ce234420d8eed254e0aa431982bf074e1c6c4728f36854b186c14588d108360e9c38482bf054a103e31786b70e361cbc91791f3282649ba152c8d1037b1d0c3a28eb11d82392c0de807085173bb420d849705162344a4f8709179607ec45f853f0c1a103c7c382a4881f3bb420d849705161c244688bcb293e07ec45f853f0c1a4a9ca6d82a58e861d147ac8ec117ba2e4c5708e1d18010a2e20d87091dda0e9c468897d0c120b4420d87091dda0e9c468897d0c120b1438d8dd5092e527c1dd92a7244a05bc0ad94db0e560a2c207922f00e214fc3a28907006612847788f1f232a1b8433382dd0d7a0a9456e8a7d15b22b4c56f85f915cd103e776841b092e2344a4f87431eb21d147608e4b17ba2e4c5fb8ae1081e30024bec41b1dda125ca4f88d1074e059c953871b0552430c39682bf1e6e1d14483485f973a292a24bc85f11a2106c0388497150e04e44d8850980921b6488844978836217c77683a70a120b4478a82e705c61c244688bcb20723e1c555872b1fc61c6c2118f1500e2138c1f085fb0e8a1f1424b8be314c2291454b814317ad01d63a187451d62392c5fb80750f2a303242fc50911a2106c1d38eed0e120b4430488db0e123bb420d83a711a2142416886090e360b9c1718e0110bd182638d8609213e25f242fcf870c2a48bc3a289071bde03b2284c41b244a1cb477692a7074e48e4468870907761c6c7d28a65117e1c6c6ea94db027201c44d891110c961b746ef8dcf0a1207543a282a515b22b8c42f8ae693633b0475889b11c952996776841b074e4a9c912861b0e36299471c86149b6719dc6d94e398e36071c210872d0e56373c39b917c9b370b2c3554aa3805613a42b5430193420c0401948d18d621b2c7578f3b1dda106c5d783a70e124a9c91c85bd11a205bc0ad8f2891a31c6c36587391e763804358844d062248442c3829c8b7b4a9c38d82cf1e761b2c5d786b1074e1c2415f816702aa2a8c45088d1298a00c478a85bc8837005436586b11d5e3d8400a8f3b0d621b2c7768709210236841ed923907ae1cb420d816f02b62a8c4d086a912a21b8457885d716ed254635886cb0dc20e2c84980311b39106e00a86b10d96186c92884c5083612446cd89511c713dc635886cb1e161b8437c909311813d8600a86b10d963bb47b88f61217e059c6d08eaf07b53dc600a8f659e761ac436588bf05393d8600a8eed13123d0e71b80149ca31b2c7574e378d961ac47574d9da93637b24c4ce5121023cec35886cb1b3a00740168031075619d4551898907b61aa4468872d03b2076c1788af10c2a181c5bb949b0cc9367684086b10d9636741ed816303b6055455188d11c6d367637e87011b393cf638d848f058e107a450c9a100663dec4504f31a232176425e86768ba31cb43958f310cee00cc38285d10ad53cde7d180172232427c55d4f3189be3dec9374f298e36268438294df058a128278cc71b21a248342458e891e311a36334868c9e3f18b42eb8e770991365e23b88ef1b2e3942262c6cb0e32131278dc7111c053c2e36584c5898a1ce2776c4411da20052770ced11d671b2c3588eb29da31ac436594089d9f1acc69a4ead84a2082a12bc25704a22af26d7c7e700e1351e6d78d4704ae2af2754ce93052a3a5a752c003075211bc7798e97870a3f7274ac6b10dc13a4e1c2846a9a8f29546d78aa693ef351c344c9f70a2e1a2273fcc2d183e149461245098a1214343068a469cf311840d4865a9ceb29d46268c61177a2afca1d8c1684ab095450d4e2b8d561ab4339853a9b271c241ed87030dfa1c041d583ad0602251471580330a6a020c77882f12092483c1644d6fa572364c0188d6e9cdb15ac7364cd199a241ca55dc7091dda0f6a0dac01f276906be2eb895083572aec0d581b5035e) (ReplayFast.packedGroup 6 0x1f9c0db41b1804603140b1807703620aec155847527ea1ad437e814b057f0c1c0eac491059d06de5e08ac118c635645c241b1804603140b38077036d031601181d503620e9c38d82bf00ee4a9c15490c30e5a124c14c8c4b018a375479e81af0e120d848f98071033e36c420d85cf09931c6c9178ef11be203b2249c077189606bc0cf8f36890b392c2f78dc111023ac442a90952a2911867318c6e883731bc5de8afb18b231b417c84f91fdd06c60ea8077189606bc0d8841b030a0f2c2fe8a0b03d1106e0d78077189607540d88185079617f40cf802309c601c420d82991b8e21e44408801111e215470a864f2736317457989e3176d061661f8c6f177a2afc5c18c6115f6061462c441b80ee312c1ed87030dfa1c041d583ad245e13f429f850d099200cc041805f01860bc20d8c1af03aa01dc62583cb0046184c0d8807105c33a740f4cf0d23d23b043a385251f7a2bdc04f8abc83ab01dc0e2cc4b1b422a420dbce37131106c661f8bbd157e2e0c6338c6115f6027c6ec41ab8d5e1aa436b930082f711340bd419f941e245c4bd892f13aa25d44f94189855611d49fa83ab03d1008e011861c82f7291c6d940238c3606dc03b81af0e1218b41f38d6300e2008c0bd83a70e36182479e922f06c223ec16882c5074e375416e853f29b606bc0c480ed04da241c48b892f13aa280c26a841a831306bc38480db07262bac8ca84850fa606c4576417b804604e403881af036e18b41f38d63079635140e28d9509aa062414c8dc110f222043fb87b102f609448c04189835e008c09c8d5d036e05bc0c487030dfa1c04745922f0a7e3c7a0c4c1af004604e403b81b70c5a0f9c6b181c500e2365426a8d4529520f2ca6d816f07ae1cac0cf8781245e14fc0c481d50bae021c2c9839314fd06260c48070833f01c4316818903aa021c33283930e621b820c4c1391b2a0714a5484611ca614fc2eb8da4804701dc0db870900460e9c953811f85a21822011c1af0c5a0f9c03b81b70796358c0118f87023e1bf44ec81a11aa2331c17092ff01be12440d584931bea2a2a08fc023055e0aa40d78077036e18b41f38d6305ce047c2ec80170df635444b08cc6823f01dc1ec872b05ce0aa40d78d6327ca206455d819f198e391c265903905320f2c6b18417235a047c75781890e66360c6a18dc110f2220c400888f0fbe38543278f0108fe12642a4832b15a9008e0d7862d07ce01dc0db83cb1ac60f6c01186fd13b24da43c081a11aa2331c17680a114fe037c2488492836f25441d3807715260f3c1e681b71b422542549c95100ee312c6d0495180ee4fd43848a9312a211347b8495180ee4fd43848b711c6e2a4c0ad816f035e04e46ae89a100ee4fd41eb872b0d9623044a886a896e31c6c7854ac9893e36dc5e79002952701dc548ce3707b5276e1ec872b07b60abc15493f50e123e8c09b88a0933b113474b488d8b662a420c0c5bb030108b61168a548d132584071891712f638244b2440b826e4774205465b8db6313461f8c5918de31b46308525258219c4429884d112a42d434d919f2691193e5ad8b8315a22df499c8b868bfb2dd46238c45189e31345d985fd216e0e7c4ed45fd96ea314457789e3176517be78684db1d61173e8f48eb11b7a3b0227ec2c906ea13f22c9c2511f0238d47718593013e173a230c4d508362a2c5618ac1156a2a4c55b87150cd60e7c2d4950e8837094404f85d71c690fb637c88c087972ba45538b6f17ca2ffc5cd8c09030a3072116cae9154e2f947968bf2838b2afc60b8b8318c217f45de417b95162ad43d28a9281a74d6c60d407785ca0bac03b83d101a605ec1f386b9045a0d3a0bdc0d300ee0f4476882eb05ca111c38481c50e3205ec35c8b7108690716223861b01a601dc0bdc5d507cd034e03b83cb05ca111c0bd81c501a6106a0e2c44102f601dc0d78ed107960f4417782eb05ca111c38494db038a3bcc52386771db23a5c38c85ef0815071638c8071038a04e430685b304e23b6475487811a8a549c32d84610c1a06b4a08864f0d1105ee223861b088201dc0e281af1da20f2c1e882ef05b60bac223870902da1874038817b0db20fb450f8a6314f629d450d809f09aa3ef42928a6c87db536c03883ed15d22a9c60b8b6f17ca2ffc04f84d5030e175c70943eda9b601c44468e5307da1434a6d8e970a7e478c4708349297a52ec4ce8187156a316c2c9809f1cc126765458b7d170a2e1c04f85251cc1223631685d71cee0d244fb84a304a206b46dd8b9715590fb620b83dd8cc237b203bced105ca000c03b8475027a22341ee407780ee0fb220dc5090c3d0fb6223861f0882111c30d82e50006397203bc441088e01dc1728ed1133a0eb40cd83c900060bbc16d82eb035e1c240fe841b07da18d49cf441b8c1a09c42d98719179a01c456495271e1a47a47608e4b09aa149420d8ec503663e02564c60d04e216cc38c8bcd0f0222fc038936920be174c39786d92a4e3c348f48ec10a4a32b473c8f792701277e3a38a72933b16cc38c870907ba3b6439685d90a47478c8ca867680ef0b94001807708ee0fb431a9371040707f49cf4077888e1874316844100e20b940018ed105de0b6c1758447035e358c5c087030dfa0eac1e483a513b217640d086a71cee4da436c8e270e7219844688a7f1a6e277c291820304a2)))) (q (q (ReplayFast.packedGroup 6 0x1c6445f945b025637240768181082a07dc2b2846b0166495c84084471d49000e012846f00461edc27a80031d021862001c023004a11bc38487b728ce0ea43a4807700063a5c4ce8031131d000e81582e5000501de770802580461e1c01180250d6e01dc9fa813d071e1bf41d5932918bd01de01180250e1201dc1d3871b018a047c45f812b1baa05545328bcb02c60af4168815a82ab008c1d388bf092e04ae35b86cb1e760a7208fc02500ee1c6c0628023023e04ac1d38dd50e1205ec0aa816302b60f5416c861482b71c6c1d386b70e1248943968aa323e6056c0198f7b0819056e16282a5052d04ae1d3802302ce1edc0ad8ffd058a174208fc3a70e361adc365811f0b7a45f447d8422818b009403b83a700461adc38490c3254e1cb415482af018a047c5e5815f00562aac55140c580ee009495382af004607e408f80c50c2a0e9c0118709081d031638d83a7035e1c240388361018a061404889eb122e28241f98dea823f1adc72840c5a54e008c35b8e5112f901de03b812b018a39740d7811e82571c6401186b70d9607541c586e0823f392c758807101c747a477c8ec0818b01dc38c80230d6e1c2431987b70b66038c0ad816f079a3b6406285d70549038e03b871903f2008c72e860f04e200942d98633035e038c08f83db05523cc208fc3ab02563e7a071c7190d963cec6d089db0bee1ce203bc07702d2185203bc025023e059c0db80230f6e01dc04880e5050901de0d7811f004600940b381b702d21adc3198e6d099601c43db8f9f07b63abc35e86d1050a44a47258d7d00ee19ac76580e31fd506de01186b71ca2364a0b4c11f004600947f686130e120b6431786b702d2373c1e6864d1de21b843658731282a10320b4c62f038a05a446f8953223e06dc017801f22de201a0dbd07d0a8603ae07586d11bd905a6309870905b218bc35b8169005e12e4839911f0eaa201a0b4c4e90c7e0abc83e85431f1e0f6a08fc11f0c3904ae27e8688823f186c012870900460b6408f83d50bae254c0b48031025505b61c986e082d31adc45389530d962bc4370411f9fda3e7c1ed82a9023d057e396872b1bf600cc1808f27097a158a095d11f15e2014c178828d0179047e7d18f9f11e606840fc8f16804b008c2238025055611d435d813d071e1edc77987850dc100960d78441088e009408f8e5d025505663c0837103a904ae6b389df23d23ac43a38abd28762eea08fc025088e186a012c4470882008c0d78709004a1c6430685b31c961adc3db81f907920f4438283d30582199c20584cb018a19e407191e91d8221e45748aa716de2e6c4008f6281c719e4760874710f22eec57b8b3916fd031679d86751141009601187b707a21adc2238441035e5024768802480ef2bf45798d7115f50096368861d11e6142c03887b7004a229c14284cb09c2447c3aa80bd0d260e4c0d0873700ee29d453c8a6b094a29da03bc8d10932128c6c04025982e29545b78c1b17fe2e6c60487150cd2061c27c839f248d008e0118077004a40ac0ac9081055e0aa41d4946b27ea1d2448c84770e123c640cd80c50e3204ac744923d0bca192c30540c5835e01dc01283a927ea40ac09c80231dfe11dc38480c50cb61792062c02500ee3aca012c02300ee095c011802501c63c14624402581c606bc15d811f053200940388e4b1b8e031443c8801111e385476087470c9e2eec4f18af6804b057c011847700ee05b40128635111a080a0afc11f0532038c0d782bb090a008c03b80e30c3a23bc1d6815f08ee009431a8202823f038c15d802308ee01dc1ef8f21027206da071c2bb004611dc03b870901c60e9c46d92250a12047a071c02300ee365c0b482af03d205b430d91112442192c45f86d301c63bba0f4c63108ee0f649a883ad03f905a603b80230c6211dc38483df07ae05a40ac86fd075613f40fe8d510e5e07a411a42bb804601dc12b8da11c6e48e212bc47705760ef2116cdad263d07a6025833f05e106c62cb865c804706c4394802300ee420415483a927ea40ac2378e511d2d06c603b870900460ea484082a927ea40ac23792131d2d062627c8df6830b0e9c86192a70e5a0aa41578f36809b36c44d6402380ee01349fa83ab00460e9409e402380ee01349fa870108ea0aac15d80230e320afc5d7404d8312013401181af0e1213140388e4b1b620612026c1af0312008c38484c5033e22fc29f807722221b4c03884e31b6206c4a6d81e9074e2f2c264817315ce1134523804d1bbe19dc127886f1e5e39d46a585a3162a3fec53441e9a2221c643848611086a1134157804d09fa24ca0d8c023035e1c24262819f031201c46d884e322221b4c45f871900ee06c41d392a7150e3bc47c3923d099208b41738ac90fa506c672e8022831301c40d78709004613143068e4b018a22fc0c4816704e2549c29f85d704ae3c348f48ec109aa14947c04189804606bc38484c500e2183472581b1053206220d8c2e115d22a9c5f28e2f1821062601181af0e12131403b80710c1a392c2d983df0e5a1764265818583d2031678691e91d82306c60885970a4a2722011c1b1004603140b180770312008c0628167036204e40c281b7936201c20c2c0c529b606c4011816700ee06bc0c283a71e7a067c264418580e204e46d883cb030a17f47fb85c910a6213443f88011c2a) (q (ReplayFast.packedGroup 6 0xae412e8bf90e1e2a841f1871b1806184c52783a10e422e5445a848b1e06218c167863b12063052000c25d15422c9415c8bf9002a2c340008ae309a23c745f683a108ab184c527400184ba0ae45508b25161a0c6c04f801507c62a8435886cb1ce2184c5b48b2517f2293c2248141030e0004a548e1085731d1422a825d057113460108b9488ab000c12e8aa1164a0f8c50c86111c950f8e19f8bec85671b2c888425d80060acc12e83cc86c7261c21c893c84bb0acc12e8d5b0c260d8c159825d1ab611543a28071130e2f5c5ec80df1eaa2f8a1b1c2b304ba18446ad42b380061d1426881a507c60974214871f1d463d642c9874317ee115438d8f5907c201c426a8c0d27ee19a427c88791102221441889c70d16146c28c82b306c61af4039859905e21ce4914838f01864b3c773809f1c7d164e3a1807109aa30349fb888110aa191c3078bea89a3000c3a2825d07c61d0c1edc3db16450f8e1f1861307c6097422a800310521c6c30687450e3e48bc7788d6107be1344335853b10f24de4988453ba16a14ec21d8a4b14920eb451f453b963e2c846a98e6a87c71d1429d861108aa1c6c917807109c610542868591131a2fbc5f380df09f214fc5f883e320591646001859317f626ac7aa8c1901bf164406f84850d621b2c73884c88b27136c334879529da250a2c8c71b05961ce49d6864d171114ee3a2825d0006115438d8a2b09b620a49178ef109d635841ef87c71ff513ae26d8a1122221af4365807107be050c42f425d8006097427583cc89fb2f2c0fb44eb89d61c1c12e862d0e8a2a5c58d86130c1a29145ec84fd02821c3c56c8ccd1f662e2a275c25d0e8a2a5c5eb8003067e2c6a242c71b05431b2c79d848484bb000c22a825d075e122c15087071e064eb42c784eb09a21944795818103ee1dc2268c4550e3618b424593ad075e13447a980d106e6184c23744eb88aa0f26245871b059d0a8612e845509161c6c3a287431e064eb431d86bd059e0a847588ec10ec23002150cd5f0f8e1dd47018bef17e2387c5f4425d8e8a0f24150825d0e8613ac2c88c0d0e1a14ea2c8c4eb0c1a16441cc8593082a4e0c441887f0fea22e48a281410e421c3c3098a488b272a7454d870f0b5201c426a83f88b2318345c7870f0a771c8445a887b0b2201c2275cec1154a2e64309860d14a60e845fe43c98e8a0a8412e8455079213ac0fc853b105e4e0c44187f527d645145f4850103d611142718f4a8a772a648d38a9c89d72fc455284db0292218460343c9951a0cfc5c642a18e8a097474f866b08aa24dc5408b130e360f2458e82a1158e3a8c306922f14ae1ae458f8b211f2217e2150cb131d46183458f8b211aa60a821e4ce9f09d621e485a83c884bb1d145ee845504ba1c6c29d4551853e353229dc7071e15106e35886a684bb09745c68b1d15b60e6414f93e317dd0976348845509b61d0c658841b0a7609742c985510d621b2c738459382923c744a38add1dce184450e45519c022c8c2648a248a772a047668a7c88372c4c569841b1519080e10188c088ab000c22a83b50a75150e0018b268a77005435884550a761d143a18b670d960e5c60693e3053e3b4c773453b80063a9a284d51d163e10cc58344558006115454189d116122c3c03884d50fce220442a827f0d7d1156284853b002a000c22a453b802a046400180150d9601c48888b790a761d1439088b510f614f43f38ae48a771d1459390550fcd142600a80030a12115636591111faa1d145bc8b5f17c214ec33484548a772f6c2d48bd88a1300543588bd1002a1ac4001847b0d4e1b2c8888b790e8a380c71e44fd853e10ec0a0853d078e22d43f8872110fe51da27aca951e49129631788728103183c04044978b121a82249c6731a51121635c8ba288ef01647d344759abe346a237cd5f15ad11367f686c4888f000c8e84443876e1bba220c29f0aa110f638d8a3a886b0b4455741cf83fe073a211c5251d3d008612c801b003e008438081f7253d00860108df30a75106e0a48946882b1354038440f86b24682205cc2f18750ee61dc8f7a880b0ebc245874b08e643421f6c47320750f7e74f843920b63a7a1edc43b14990f6621c843d14610f5e74c8b3e858f123c1638e5a87ab3bdc39043d1946a2c9c21d8a50879b1d0c9eb43cb9d3e10e45fe43c99636354c9a48b20877b1c6c1d7848b05550eb62d49472875711143a043a59d463d6419f8eb086e31c3c386877508722d120b5c635003605ac787419783ca065c30a436183b6378219fc14926fe3734390430182925184a5342e1821a0d3a15ec63b21890aee2b4853501d906360c69206855f1cb41a742ab8c924f0a12ec25d0dc6380a154cc5918c231bc4818c3e854b46540b3429791ca4cb2146c2f903090a265d885251771095e38282970941080e33986cb1b3a48420f4ca6d0a4a298a0e2d2b9276a1ab20dbcc3f18c2149463741af94861d1452d41859e4638b20bdc6b90e6a1cdc5d1416f86160fb4221416997ca30742928c0882cf0a249224163880a4d420afc6b90d81056e04f85251ffd05661498c5e82ab1ae41c486e0827b1d145b3411f823e2dec3898b84823f1c5438b8c5a818b1b2c35892110d521be40ac40778ebe1e92012c02313ee12743e940239b762f4c4ff4003804a0ea4237874900461c24a3387b70006) (ReplayFast.packedGroup 6 0x1d6001807502761d143a1819704661c6c9178ef11ac20f7c33580c70c1a24c46af84fb14560f2c50881431449031e03a874304661c6c9178ef11ac20f7c335813b0e8a065c38f8429018e2844140847b077a28ac1e58a25028601c21e5c43b0a020a7c3118a3e877b0f7c335870705b2037c6ad82990a765142140c71b09162d32063c0750e8608cc38d922f1c0203b47788d6107be19ac3a28e65018e18ec1638d5b0a4a13ec9bc83d110f20a0485a9045163d0b1e35b80b112550a0609d819708760a04524885b0f210a0643d829f25860f420cbcac708762872063ca4b08762c8203ac00300ea18443a18745085204ec03a860f1d623a8c773829f018e2a7c2b38c00818f0b1c45f80ed010a1d0c3a28e8317263ac46d68071032e136409c8a2280eb000c3a2828100ea2c7c58e8593164d01d603883bd018e1d1403a84d90e3648bc09587931b6a0f941e543bd818e01d43a2871f050204ec1eb8adb17ce19a438d829f0d6e48bc33d80711de221e427c8494870f1af432a40c7834a031c227428180e2069430980c78e861d1438f813b1d463b9c6068bf7053e1c6c33484f9258637dc43c86bd1002216444293ad0e721a3c23e848b0c762e4c2f694212286470c22840758e8a04ec140807509c601c40de871b1c0248bc076850d04d6132406381ff1f0e037a063ce010e3648bc07680ef0ca606941f084c91de2021404c802313ee031c3dc87bd0ffe1fa421f8387201a50a2140c61300060a021b8c6b11b350a0609d842905020dc41de843500e21d143a183cd1d4630345fb87e70e8230043348879075a2e4a21ac1610c6a058c0f386350e0e1d143a183cd1d463b9c90982631ad62e4c17c844129d50ef609d80df0c6a1c1c3a28743079a3a8c77380712426098c6068bf7181e2e4c38d829f09aa1e0427c82f91f2e324c7ca428182760a04a34847a85030dc423987451d460a0403841998b7606621c6c0b3071a37c2187c2ad061d0a9e01984a1054d0eae2388740861f020c23442a78766064c0ab8df8827704ec15386110d72000c2c880031ab6000c229883d0c1a28ac3a2893109d50a9e001830f02760a9c2298003107a0e3c35d84530aae358477583ab01663ee472b86e0854f000c187813b08a6000c41e838f0d720a9c70088bf1dd636b4057808502210a9e09d84530e3a000c21480df054e0b8c16882e7061e4a44542860f0bbe065c6918f11136a1ae47b28b18827704ec21a861a837b136426a8bd682770ef40de8479000620f423c86310d72368c700922f027613220dec435037a000c1de8479107a0e3c35c871b0d963bac9598738886b1ea41dec003077a1ae421a85590b233b4c35e86b90e36380491784a5090a26d41ef907312a6147c265883a8ab3000c1de830e886b000c1de83d10cd20dc498880df1ab60b443f3874310f208cc3a2871b1c0212141ef846f0a75107e0768a57016637c21dec003077a0e3c20f8d610b8206f220fc3bd01be0b4417384e30006037c214871b00e21854917850d083e0d8c3a285911319107e35c838f090a3f8c38d922f0ca62a1470081a506360f84264837d066a26d44fc802513ee008c470841f0f8a0d540bd82c3048209821dec613077a18cc1c786b90e0e10a44728fb31ac20f6c21a853781663baa1edc38f1ac218cc38391fb0d720f6c775918501c20a12234c0b902ca138402f417f89be05fc29b89ec87b70bc40428eea877b000c06f82d10c263a8c21c837100e20ef4140c743079a30345fb8b930cd21f9c1cc887905021d621ecc48b0f7d0c3e3a1823285770254321423387b20f6a037c3471aaa0bc2007c00f057200541c7806f26da1acc00686a51d5d08b623986b3235616641da400f845a005415c85b9000611247f686b30c6e3584159807107160e4c17682330c36003c06285590575054e13386131fda1acc31b847322f6054c0ae84690de60c3c05882ca8b7308b415c80150d92193409545998d66137c29b8daa845b00541168f650c3908b62a182b90c1e005438381610d6635843658f3b00e2519c1c582ed05d62f2411985350ab208b22a1c0151eca185205bc637016e35ea234c6b30c6e41cc2b6925d0a6e29ba119cdab0a0e1f4a0fac2b1050e476a0a9c1f502a608ca219c6b30a6a36aa1f1c63704664b6c0c8430f82fe4b94187803282bb0574a2343b58b3222a215cc3e300060ed41f1800308d21afc1f1800308d20ae4219842f0c2214242a185938c0601c215cc3e3000611a430983e3057200540018b0910ba21441f180030b721d14580856715110f8e00182b9002a0f8c2c9830b0b7a48422c9c2b9002a1b2c1f185930b92173c3a18b79057200543598b590e8a2e4c5b38a9f180230345fb81eb0cd216a445290b110d218ec315851f0521173e00a82b907c6164c75345c98d960c740aa84908b270e8c8cc92ed1ac10f8e2c98ee70b263a8c3a28743053e0f8a2dec5350255164e15c80150d96164a2ccc30f1571164e7f6862f0d661b841c9887d0a3714d4778451989963b2a268c6bd10590f8e5b3839707434f8c60642b99e86037a12ec8551dc9037e12e80010e8a2f7a000c00304ba3ec43a282b904ba2a845fc8b2500020e842148a1901be305438d8c030b520f8c3a88b9487c726940f590511c02184c43584c917da1ecc04c928681bf09744d280de8743))) (q (ReplayFast.packedGroup 6 0x184c1da8eeb0a1a107c4da808509c60092193c32718990e1e4bb8c6c86c7278462c4157870e055c308837a82af0e1c1b1837b0026278459883ab14660ef43098327273621343a28e6510b2055c60943bd86c60e1c1bd80df1f0e0ed670084c88757004c1b189e1070e0dec4bb84f90d6e1c6c700922f0c2613240958ef101da0c9c22686e1016218ec35e89c1095a1d144268d8b16490e1e1b18013143106661d9819886c70dec0098387169e004c3088362870f004c1bd838707562d3c0098c5906c631b46268c290e2613e438d8e01245e399426480ed0c7602c402690ac870f004c1bd8b4f18b22afc61483ab189a31b40a485a50b8a213442c88010e2613e4862863b0e3648bc7748f03070e11f45de846123d50eae0098b4f06c6184c1bd43878e361b2c39c863b025636e4856437b8026392a1b1cc17086e29d2193cbed08722cf2187c4712419057635c84790c26099c05d815d19a2254a184cf410d010af640082a78d7a1e9c8f54293a9322302146cac302923142116cc4f02922b020dcc0b30221005e2f984188027000c00b8013105106c66af8280835707ac5a4419383d6450a0c4c8e3213e06720c1c1f111e5059635980e10a6a21f2072c29f0311038e35e868a80eb0e640b240178026000c03a80170306038c0d582b301ca064c2d38931180a515c98841ab80ea000c009818301c6005c116871b245e3bc46b080e51eaa4c420c1c0170c1a1c1c009842903060ebc38d848b050249f49d68421296a238c46b846c8307005c31687070026000c03a82a70e3638049178ef101da35840c191fb050a02cc058847a830708b40c985a901ca356c29f8525045a06ac38993110a1a13e43f790050732127c59540178026000c03a8429030606c407181b9075e0a3438e8ea30e8e3c0c2458017059e295431d80d1028a064c0f38844851b004c214871b09160b3c14041b980ea000c00981b101c6060c0dc8ea30e8e29540a289b1262106e67b280750006004c15381b101c606ac3348183045a1c4c2d28ea30e8e51cc52a884d27a105fe26c817e8363004c214870703620ebc38d848b002e098c16780d109fa0a020d8c0750006004c0d582930e3a4c4400182a7117e3bc40c18ea30e8e06c435b87b70256114c07286e115d21af414f828c836329543348d5b0fce3c1c2cb851d110206e443a81b10c761ce43658168854f16545cd429380261872119c4d50f961f9a116cb4714d610dc5ff41ab94f2306c21b8b5083272d2453684371811060e6088a73086e2d2a072ce9f14f610dc60e40e394d22fcc21b8b408027004c03a80e30c223fb44ea8a0901ca025c048802b0a1e27ac4e2881909f213548168e5f0a92381a071c075265a004e071842900260ebc38d848b002e3cf42108193075e122c12f8f030c9a03b4162871b059e132418980d1015e07da0a9c1530081004e0718013000601d421481830d720e3c38d8071090a380491784c91dd6107c30889b5010a1b8405784e3260600947eb8bf317ca38a41f78c1c832f013426c89131551060e0718013000601d438d80711c0248bc2648ef101323584308818316823a7c7aa8b468307060c0cb8af31eaa2bfa0cbc4d9053e50a44ab8bb705f231720c1caef133e50ac6284165853e44aa071c18302ca22fc778807100ea35840714183802618520bfc4f90e26425485688530c76222c1c3873882d70ebc93e416580263ac20abc5a50579020e7d68faf0a2a28e200bc71b07b1004e309801301061c1c21480170c66055c7d983db1aaa0b441c786bb0a6e0d120abc60f1b4e055c2da817e82c30a4c0a5415782ae05944eb837d1c660c22009c083002610a41d5801711e60c3c1ed82c5054d005e21480830c1e004c35c83ab071e01d438d80171c021c6c16786cb1dd64acc10e4143875e122c93e4083802610a4041871b0c661c1c00191fb08f6122c1678404810701d43078082827713545ce40838e361c1c040801780e23c348f480171d81020638d8e1b1e15005e26a9383173a21e444086bd216a210439c854f0c76165c4818c5680271ea403a8e3b0276004c020848b0459004e214816102761c6c03a8013002e1c0c79e80030c1e02040418143058a2e9c29583e301621cac75c8eae810701d400185b70e06168c14c87070852132c0c186811c9a21e423e880101062eec5a58ec31aed020e340887900063a8c76087470cd62ffc60d8b9b0e2651ca040d3010dfe058435981ab25ca14d41658dad016214aa00bc7070582111a009c16111e6020c00984730082122c1da401382c2020c38d86350026020400b82c527921e04219812a80271c6c26585cd02c223cc0418e330c1e1c1c00187050cce19e443c8883216a20043ef816b00262684162947b174e07446c682f101320dec193832b053e2d4a0b5c193227610840f3847d02d6065c8ab8b4722862eda0cbcbbb22862d2a0b5cbb922862d220a1c635119612840b5872b0ad9020e0b0808309c23e8209dc0751c7601d438d860f0e0e000c1318f0b23d23c347518ec1053e14947168a1310f21af485a888f0e724ce431d8903176d01d609d8075000620a209dc13b00ea000c0a18613003200a415881971fda037a0cbc1970122024c133822f027208cc1b189430cd632c2119d32f0e5618c45304197928210e44c6414391ca01d2063c5351791) (q (ReplayFast.packedGroup 6 0x1d9c4674005800a3f1c07080ef01b24c0c2ed85f503ba4ae47e4810d020a042c26b8fbb1c863d7c153876f10da0322077c00501c23f2c0cb83291f923f1c2bb80ef0a2e367c086810502163eec7218f5f0a9a0a9c32b8e2286533f1c2bb800501de038444c94e10bea3f047e2850f0a2e023c2a3802f003e367c835810d020a4f047af8fbb1c863bf4153835900ca08f489140059f8e03bc5628fc3021a041408580690ae614447dd8e431ebe3f0404483290ede44b41f38fcb06b21df4002823b047a3f24224cf3f25a63bf21f3c10d1f7601a47e3857302163d7c0828e4301120ca43b780ff1f7e0f9c39b8fc8887b1cdc7df43ed83a23bf21f3c10d1f76041472180511f8e042c7af832907ce1de4425857301de195c2cf43e79f8e0cae2a285491f8a12e4273432980a20a9c2a48fc509720842153c0a505ce3e2a11bc1a50bfe06cc2fb88fb1d4108b62fb8efc8423139c30385450a423a820eecd9f1f8e2b1428b8197a0be3f020aec29f02ba19ea0b5ca2d2281057699f914080fb08dc179807c826f394c20b8e0b241204da0a9c72d1256364414240d3952a230c39d409f8b4e052457c404982d60124560800316a2034c04f849f0459027e001815301a6000c0cb8c4f16a22bf425683c70fe61ec43ae860d18b6306c0248ac102ba2f04256861314f209440dd8211030e026404f8b8518823c0c35b864d025624aa0cbcc1b01a6000c5a88afd00922b042568197078e1fc43f987dd10aa0774251825108ce0cac53c8c41013218444a98ba918b507760248ac1095a0f1c3f987b11976310435b862f1395065e0018153865231b2024c0d300062d440ae8bc1183631b40248afd053e054c05b82e307da2e148438d6118e1054e60d815d1782000c5a884730c6231b40248afd053e12b40a9819708922e146679087242631c20cbc48b0e36357c1f6843d059e0d0a0a9c00316a205745e08c6d00922bf414f861302a613cc2718cd30db505760ae816b98361d1c0248c6882bb000c5a884ad18da0ca48a087eb10022bf40ae816b18e20be4153846882d70574700871b000631b41948b51089612b436586b117921ce461584af0b0e13540958c4082bb000c5a884ad18da0ca48a087eb10021fc443f8afd18362e1482589e305e631c446086670cf501260ae8471009211f435c816b0c5e0e8c6d1873c82d7012423e922118b6000c5a8816b170a0e5c35c815d08e21a9c62784ad1882425c53c91f50d9631c43688c1b1412318c29f8a571d721494135849909363daa0b5d1f50d9631c40ae84710d7a012423e93c51dd240ec63181e70c760e8c1798ddd188105768fa804908fa306c5048bc108fe2e1436586d30da23ba46318c710746295c5948c410a7e2b040fc852503d612647a440498d723b4c0ee8c4f02d61ae42568a090d7a0124238815d1582000c36586d10e6e3c0c5a88c71170a295ca5387f128ba31b20aec16b14121cdc45640498d7207746278c1b17820f9c0ff812100920e3c5a88c6d08ba099c0ae819709c6330c2518cee88bb0e3c62784ad29e645143f5880123d60bcc073936d053213cc24a43e783ba313c560845d09a22f020eec6b9095a1c1c31692931782000c5a8812103ba2b020b5c6b9094205ac62787070c5a4a4c26483e716a113265e08ac1095a077626487eb093e45120b5cc2b09422b0425685bf00062d440a484d1178205ac67b8c9f03ba05d20b5c471029212b416c8c631882169c269830125d22e14426816b278a42d49d98c7089a312b49f587eb099320048a181eb18c51286636847923ea1ae461584c9188213544dd87a90941132636e8479001a23ac4898707261112b60098003161d12862718d00893f05043098a78892b1fc43f9887f10aa4ab433f446995fa0be45a88329285a299c8a0445d80062d42228c0f921d5111e009885c88832a2c0a48b7486130524184443f80262c3221dc0130a122d1c5bd842b17fd101e255854b080e51e405144378bae4b5a073c6b901cd10d60469204886737948a243c18fda213c1e042538282094c9dd43c187821bb48eb442185f246348a24405916a0a6499d43ef940a01ea0b1c3551c8902de05b84050d960b8c05b8e95080902de0b186b7016e0fba0b1c3ef0036016402a8163045e497422e81fc82c718c41f7805902c60254134842106e60b2c92b4163850e4b2461b81628843198439f441f8026274220cc013161d10162f2903887df0a1c00182b087cb141c724856287bf0a7c1ef43e38c5e1adc26886e087bf000c58843db800611221ecca1f05f229021ebc5710a8e22da1e8c5110add0f2e40d845a80231e3441085e10afe00443ea43bd80362d721d5c1f71fb90e366b68f510a2a3d321c3ce551a56145472c437ba59e4c0c39c43638766429a193d4fd143d0b0e7e1857f1f91009604380a11789004e0018025002625244d2843914050096001802484c326d41a741579bce0b0c28a8517206100961bd8025002618446df402582ae0dec32983ab0d720e3c18d8013085228641b18efb034a1c3c1c68a330e3638049178613076a1214775832709c626d41c3850d010a1b849cd84d3004a008c4fb84f90d7a214c8568c1518060904130889506a61a621c6c3ab0026055c1bd8a190d720e3475c8ed28757055c1bd801318521ae41c784291b7e305c38d8e01245e) (ReplayFast.packedGroup 6 0x4ec47e440a581ee15cc2d08009116200447af80a51df904367e380091b3e23c47e080f7158a4ae444c8fc51f924bd43b991091c9203be0038ea10012176c2fd95091df9038695c80710972176c0038ea1000a2b140288813235a028430784e51c863d7c0e885450a423bf43b9910927d1029632981cd00d7001413a405b8bb6178401e94b51df9013e77e81150fa900f62f083ec806f54148b883d6800f001c01b803d1f8100de0708fc6800f001400389091b3e194c7e18fc7158a15cc07e804f1f82175c01b85450b3605cc4234037809e3f0407e8037000e194c004800524da4f8472184b911b23f143b685492a89013e01b80070ca60024052950522e222da01bc0070ca6002400281ff006e390c110821b1ebe3cfc11d805b1f823f1c080825b0f721d9ca82804e80b7001402d810d1b3d016e01b8e4304423d7c10d8f3f0476001c329800903fe3f1c080825b0f721d9c115800519b2016ca678f8b232626ea02dc073006e390c110805b000d00de00381ff0ca6078c7e082231b3e00dc7af8fc700b603c400488d9032e1da47e487bb00d5016e9be8899158900de1118d9f006e078c7e0805b03fe001c00482131e7e047477e90e903863f1c077818b03ba1514963418b8bf62b1208ec11d0486367c0788063011200247e382370f1a08940c585730ae2176c1538fc2846f3f1c6cf803701e200243b7876325ea028c46c8fc50a8a2b1425c92c70a0d089612180090f1a1e7c41990f725de0d4424083e1089612447df422383c63f04002810c83c707fc00480051212367c4788fc683bb2364078921c80ff367c004807e83af163c07641978202002401b88d90eca44b405192f50a8a065a0d3c101001246ec42341739b3e00248dd40a5800a15142a6836f1c85001e22780071f8202947e340f9879e177a003c00701f21852003c0f9000a043400384e2821b076c05040079b3e3f1c2ed81d71f86002428a80071ebe04342818fc91dfa195c0e38a58800f00240eb8fc30bb627d484180fd0a2a15cc0ee805b01f207640038173105608843b688d91c85001e2a281d71f86016c07c8009000a522c27f8fc5000e4adc03d8e430eca069c8968f3f014620440ff90691df9077607c83bc83af016c07c91b6834f084c13940f99f8e175c7e080e180e202960028517009f24246cf404386460632004c0091f8d005e0eb861e8013002400b8f5f034a00141364009802e3d7c0d2800504ea002400b8f5f04423a840278d9f0ca600e40218ac51f8603f42b982b4809f44fc0044043801206949db8009002e3d7c0d28cd91b3e010c0278ea106fe1ff435d80a50a0e156c33740a58ffa0dfc45591a2809f367c0218fc10a2e03f400b8f5f034a06a477e85fb019a52d40178f3f23da141c9198fc91f8a3f2c310854708b6171c0704043807a3a840d480431df900f625b8606801300f47e0804f014a069c77e80651c8603dc00b8f5f034a001466c80a11b3e06a4750805b01f23efc1368921127207fc11182250cc23cfc3978fc9023a15d40048a271f8a3edc25c869f06ce0ccc690831481f34bb4001826d124224e42398437137600b409486b101f211aa0d3cefd034a001466c947b00061c6c45180a1086e07746cf40f98666499a052c04f1c86005c7af81a5000a02940e181a1033a52d4750802702263cfc102861d0cc23f240048fc524820db42c49208814b390c01e8fc1009e005c7af81a5000a02846cf85fb0bee2b1416189210c1a02942a284e281df367c01b805b0bb612ec25e84b9096e21bc7e28fc3158a4fb4845404f807a3f0400b8f5f235a013a064c0f719ea028a027c03d1f820bc402e8d9f009e000c72180171ebe069400284831d4206a477e80431f8615cc19580a5806e473c3b2912d01ee028c68f81ff0ca609ba021c4b70085013e0d280050142367c56282f1096e14142eb8ea103523bf4021c5fb0a1500f672180f7034a00142a6803d0a22145c7e18d9f05ce021c1768f8b003e3eec19180a5276a1ddc7e587e906b20e0201ece430a9a010c265804f019203bc01e80971f8a159425584dd000616fc0138019034a24f40bb81451d4100f66cf854d01ee005c7af803d25d60b52077c04f1b3e390c40f82368193013c6cf8fbb1c8603242a68773106e211c3c180a512da0c6c18f8f8b1f963edc14387e506e60c4c7e2869105fd013e72180ef003e013c07c8f8a824b033477e40f98a9a010c07b81a505da3eec05287730ef2446c40e884b12da3f2c9da8fc30ae612a4488859b0b7e176c329861681df06940028086807b15dc2ba8fcb1d6a3f2200bc1a5000a00f46cf80171dfa069ca068ea0802f00f46cf81a5002e3f1c00280a11f8252d42ed88e705ce0bb47e193b71f163eec72183231045005e01e8d9f034a0014077801681e7001400bd4b122ba3f24750800501423f040238f3f0402336497f93b71f16390c07984071f8a0bb47dd907f22923efc3b7819b033a4f0400b8fc30586125c0348dd306b23f2a077c03d1b3e0694002940c807b093c0d28073036617fc750812503c601cc12780ef05863f0c0d98ea10bfe049407c81a5033a176c00184371f824d9c01e926523fd0a9e2838fc4846f1db446741dd83523a82086c5f5021a3f0a002c00500e1065e9d88fc4821b176c2fb85031df903be7af82371b3d03862bb859c8193))))) (q (q (q (ReplayFast.packedGroup 6 0x447e2808f000e3a8408a84b1008a1d3401e8f5f000a4ebc0038ea1008a1e24896803d1ebe00240ff8215029a390c14d80a680b700447e28fc31dfa012c2588579009e001c750811500d2023c00495170faa2044a8683e11f923cfc7df82e71f16011402d852d106e1d3c13d92cb1f6d018619c91b080b70014049898300223364348936505be118c39a8158809f367c0258ac5000e3a8401c80111f8a3f0c2bc80091f8e03f4975807a80973bf47e3854500223f1401e8f5f0a92151c7218fc100ae205c21281ff1e7e012c07e91ad1b3d012e0038ea100223f147e1857900d200f47af808f001246b46cf8ac5007201ec1128762807b001c7508009000a03541208fc70096040432b8e4300b63f04030854524da07fc12d87b9221201947e1803d009d01960258e4300b63f04030854500ae1f42030c04b1c86018403280631dfa12d46cf406181aa3f1c32b810100223f142bd8241011e46840258e4300b63f0406a8fc70cae04040088fc50af6090400480f31dfa03dc01e810d1f960d641af8fbb1f6e045c0ff85dc807b012c7218fc3007a12d4562403d80223f14258876722363f1c08080071d420024030803d1fbe367a086c4b70bf648ca07bc0d51f8e195c08080111f8a211c83740f3800e3a8408a805b1f8203547e38657020200447e2857b0012167c423910927d21f542ed8e491f85016e0258e4301aa3f1c32b810100223f142bd8241011e001c75080090956151c01b8d9f276e016c2888fc303a20bb477e8fbb00ca103c7e5930301de1e5c425906e80b7000c02384cb0202166c4238849103a1eec26e825b029207fc7068b2e807b0354003805b0bc200f407940d59f9200447e2808f25a23f0c034857900e23f1c0258ac51c8603541768fbb01ee3efc2668fcb0946363a07bc0111f8a023c070c8af01fe1f8206ac23b047a1122008c0d51ebe0044721804b800e3a8410380a0802303547af810d1f9209040258fc7021a15742ad80e11f82002466c80f703fe004408e87632a0a367c337911e80230044096410d802253847e140f781aa3d7c08080091f9203dc32b825a802303547af810d1e7e08ec045801100963f1c2a280e11f82025c002812506a203b2092c5110ae601a4080877a821b012c2ae855b19b2087c0088005012e03b40fb81f9003602f424683048023012c7e380e11f8214442b980d51ebe04042a280071d4200242c38fc901ee090432b825b0b3607fc10088431e7e00446e88efc809703547af80e11f8200247e38101009616142c38fc31f9203dc28882410cae096c0ff8489021a367a025cfc701aa3d7c0708fc1000e3a84092804b0bb617d42fb8fc31dfa15cc28891ff210a4fa2025c12d024a33640a78d9f0912012c23c81730cbe37149e541738ca204920a7c125029e194ca0c414f80123f1c2b98069024a03547af8097000e3a8400280ed06a2053c79f949b0a7e00bc00f84c7059607f494080c0829f022c11d820108a1049606a8f5f1f8e04040708fc100123f24120865701ee096c0ff84891b3e145c086c1a7116103de3da811d025a1ed408e80f7001203847e087b90ece54146cf911b1f9203547af80071222016c01e801101e703cc77e40f781c23f04288812c81ab3f1c0a7812d001203847e080f71b3e54143b6884b0ece03f4031814f01aa390c002810d1dfa03340e680cb0342006c79f808b024a091c1228fc91f7e123c0c741258ae603847e08097000a44741a880ed0b123f2c21a83591f6e0f447dd8545261904360a78113001203847e080f71b3e54143b1878d0faa0432089c0071d42044c08a8124829f03847e08009023a1d8ca828d9f01ef077c07b411d8bb603847e088210f1a24447e185f501de3f2207bc0d5276e390a06ac0e11f8204742ed80d503be4ae47e18fc7014203dc2a689110ae614440ff911b108e0ba499940d5823a176c04c8089000e3a8400480051b3e03c405082051e7e03542c284bf0bea17ec7058fc91dfa0d4408a824b104a160c9da8fca81ab367c2ed80e11f82001c75080091f864d9c1f7876310421e348ff80d505864044116411d800e3a8408e8f3f040a028208ec0cb1dfa09f47e480071d4204540708fc100123f1c08e812d8a0e3f0a08ec5110ae61f542f08797105647fa070c0071d4200244068e4301c2141c7e18fc7014203dc10382051ebe3cfc8d68d9f158a0fbc3b180cb1dfa0044086c27d1f91032e09680cc819311e46e240a5a2ee01ea050cfc701ee001c750803f000a029406585db021a3f0c0648fc1235a02840708f5f03a23f1477e854927d2498c05140c98ae60322086c0f7000e3a8401f80090bea17ec7e48efd01de04543c7912d0f122404051814f1f8215142df805123c9032e0528fc701ee001c750803f0132032c7e185071f8a15242b880a30ede1de440d884b0b3e04348d688991ebe195c7e4410d8a0e3f147e380091f82159422d92d11f92195c31e8f5f03be297a065cfc7000e3a8401f857301963f04064c54d0a220322065cfc7014a001c7508009000a46b40508f5f03a23bf408a823d01963f142a4821711aa194c46940cb800e3a8405280050142074477e8115235a3d7c028803f001212e410884e90ee616fc06540a59f8e001c750803f0012367c4788fc1021a23640ee87630eda15142a4884b1f8a03842838fc3014a) (q (ReplayFast.packedGroup 6 0x37c10781fb0d6a19cc02f8217038a27da10bc6b50d460cc4370421588a61c1c109c5d31b89084601992dd02e1083e61281af16662eac6138253155107f622987070baa37120fdcd4704a9054e75191410239045e64e872e80db138c274805700d9043e07b843303d1019e03394c281bb026c365872b29ca09c420b847107b9026e39594e50046026c1388e5319b61cac8e3815305ca013c229850f055a139c06dc7d300e1026e39594e504e2198404d8023238e336c72992690e5a037408b84c108e200bc0fd85b52a3e3ba400a83db0421026e39594e504e2013c0118cdb0cc2471c20b8e5308e21cb406e8707043a1ccc136849103f21af406d815324d2026c1be81170b6a1304a8f8071099646541ff821100f61d145508a97154a2e7454e409b8e0e16dc1b140238e5653942388e53082e043c138872d01ba114c107821302a649a406f8e05009e1ebc04d923f0045055e17680cd85d61f4a011c2710cc2394c20b810f1c0a0c6c1a28d5506320074016803120d6033428788e100460d242f3815703fa0d54807824b2225084e39594e5235a083c2388e53082e043c13892691c0a054c06f8453049e476410884290e56539406f84cb08e21cb406e84530f5e026c10a821318ca2d245368141228a1fc443f938318c108565db8bc30512290458b8141042a13e402442158bae3b22109c1eb04260854065814108462cda10acd731eb614547ab421383d6082c9dd87ab166e2d1c74f90b51cd5026e4df81af185a2ccc5d58c1f184a050404d42118e5653940a98471009e1ebc10885d700f61eba108ce7f175630940f58f4e841f1caca7290f8821f382ca49810f14e1081675c80ed0e760dac370413d827a2dfa100ce2d1d3d07f6727810301ea34ca0f8c8bf1c0203b20f4ca410e8a28fa0f1c13707ed0596317816483bb004c28441c9928a0dc20e1c6b72811069e0098a82833b0f347864197802621c2094c0131cd103e609480f8823f2de408f418f80264a520c5c013102905561bc815482e70a2c2a041698e3611ba0afc0030899054623c815e829f1ac46b7414d8292169c0f58b35290639ba09bc8bf0263295c6b0409d80260c0a04dc52503d64eec7379145047e1fc43f587f3112a42d440087b120a218a493d820f0dd216bc2d882fb05fa027404d86950b0643b2023c29f0cd60e6417c91411b3218043f887eb008e1f7444a88010fc6482c34b869b23d603d4102854b06ca15f41229124825b0be4009914508420af43f54125921a4d748384017802e09c208eca2f1775045e0f8861302f1044e64e90a0821b301415c890a80cb019456840018a8a0002080c04f001d03dea928a3681e736246f187e681df18bc363409f8e2e027a06acac3156e149455640cb83d229ea053c01502d2205454185251d3e02962158b868147004c00a40a1875e0aaa03fc441162101f60f087d280f70e1c1c6820512e101ae61e86e080cb0f7c5c14061812a3bc202dc1a5009f000c20f404b8d7a061201fc48b075e097a01ecab509f22aa201cc63708f202ec03e8ba4806f00a404a8019012e0ac435a86ae804b00c400f82b08023370c6e540098f4a4cd44f140078c5e18c406f4005800a367c0128fc1000e145c7e3400780223f2400480071d4200146cf8039007e03bc841876900fd004600485f5007d002601f850d004a3f040028d9f007e00447e280090b163f1c7e485172a0a00dc3ab87630c7a0f2a012c0071d4200146cf8039007e00247e380fd004a22647e491b301dd0096724803e800b00f47af8011000e3a84004800503be46b483593b70036390c69885650006028451481ff040a052479f8a5d209e0544012403f80963f0c0088fc5000e3a840048fc700b6522c415876d007e367c01c82b6807f013c0ff80a11c8600f47af805b007e099c9db405b809e00f47af81ff0142390c1138229042a2b1487f906a807f00f47af8fc7007e018407e805a80c300447e2804b1f86522c415876d007a3d7c01f80071d4200247ef805b918e367a027c04b007e3f0c01e8f5f00223f140038ea100123f1c027906d1b3e2b1401c80fd0149013e01e8f5f007e001432990791f8e00447e28fc30af2367c562803d1ebe00447e280071d42002401c80fd006e01ec7e0876d1096166c2a28549102e390a025c04b0bb600f47af803f000e001406681cd004e04c409781368097176c01e8f5f007e00447e280071d4200240ff804b1b3e00e40e6811301963cfc02786611f923f1c56282470c4203f4987404f807a01ac7af404b8bb600f47af803f000a0724a58819c807f3f0c01e8f5f000a3bf4027803f0bc23f240ef9114807f013c02580071d423bf408a80111f8a3f0c258857900d200f47af808f00b61e3c41a912d12b214b434880611f92188479f806503fe0854721803f014603d4053874d1f760c6c13b82f724ce3eda032c03d1ebe479c0fb40619dfa012c02d878f225a1e8403080d503fe03cc0328f3e81e707fc01e8f5f000e3a8404982151d6a390c7dd803f01ea028a032c00511863edc0038ea1022a480c21e40619f8600447e284b10af23bf4025805b0f1e20d429686910f1244b402780071d420454034803d1ebe023c0048cd926ca0b9c7c580450e9a09dc0328f3f01aa07fc0a688f50536112c053831700c2390a06ac03d1ebe00149d7406580d2) (ReplayFast.packedGroup 6 0xe609c8038811305643a2816102b2022c0478183120a268c001893502aa255400789850112246c3d4898b1dea264a044c089011a1f8c89793fa82ab059c001893502c206ac4d1808b011a0f24242896902aa246a0b3c003126a268c0c189050116023c4d781671fa2246c44b87a910d2262c93c899282c3066c0b041ab835605620c1c08b011a000c49a819b036a07146cc896903060f244d741838306246c001893502ce268a0c1c183000624d4046819b011607146cc896913263b6c22b898a838b056400189350336060c76f899b13460a7c48d838f13521c340e289af07c64dd20e2c003126a3b7c4cd89a3053e246c24281b583fe056415c89a283571d0c4cd419b82b2004c2178954830705840ac81ff13460ae400980df0532022c0468d9912d2122c1e4871b0e76012c4d74161800624d20acc9b7033627c44db8161122a022c044818310d61ecc106825111fa184c4ee928702b10586045808f035618c40da87d9216a2004447816113e225e493c847313ba1c1c9098a011fa228320dac1b5125a02240468a010fc605620dac1c513a6023c04489f1036a219c41f8a010aa613544e141c5838a06ac044808d017628044f881b510ce22547e88a0d0616325409041c592f20584404886913e206d60d581838116023c93c8182835726dc0cdc74713f50666428816e832f210440441838c5627742d4860d13d1059e044808d0fad05864628159800625320aac29f1b31052e09382b9029604c400787450e863ac40ce8f1b16cd052e3d48ee6827f049c773413180061d0c04e4113853e044a093c743021b000c751829f013a049c09e839727c60432093c0031d460a7c04e81270e8a3d6409883c9023a0e641d04131932e266c0018ea306361794607811d0cd604be023812c824f07fc15c80031d460a7c00981138a7a22d406d410d8e861d1460640db80261c8432286e32681035638385d3242502fe35386e102ea04343318112810f175c271405f887e065c5a74059804e005c2e48053804e114c767816f004f005c00a87a9004d00de26a819c804f183c3068719002e114c2d983db04e2009c814803700a61ae40fb8127179a036c66382e7010d014e22987b6806f006c0fb4027804e00dc00c805900a6017a037c6bb00dd017e22986b9117e295c1a74037804e006430681fb04e2005c1ed804f0e3216cc1608bcd1eea1ae445f80d514ae3bac0558e20804f18340fd8271002e0f6c02787190006114c2d98707004e00dc38094c900be35e41db8183179a036c7ba80d503361dfc710405f8006183400b83db006e07ec02782711e723a4402f93b7025e04c40a08d3f017d04c60d58b16817f005c2298f6f07fa3d1405f412f87b6286c663812f0335017e7108f12804f09c4027802b0122009c7108916806f1c1c2d98ed90c1a005c38c800308a600dc31991fa806f07ec13883db009e114c5e68f750d7239fc06a852309e200dc710923d00bd009e01480270421036e1ed804f04e2005406581fb1ee90086698819c802f04c401080170e3a16cc383890f02ce0a94261813f05ce004c06d413f85ca04c622980170e3a16cc38386b9071e0d1c5e587a902b207dc1874083810628e428b88cc80df18cc7d540378cee059c00e81608043052c306802107660ec41d783a7002e004c22985b3006e0664098860f036a535c2ec85fb0bea1ca403782ad01be496c10781fb276e258a037c3af074e1ca41d883950026114c037829905c60b9c1688cc7083a03dc0d783bf02aa1fc410e89630d7a1f3ca2e8a1680df021c92d813f00dd06d630781b5002e0ebc0cc838f08ed06d61d383b30f5205c2098c6330d7615ac098860f07a600cc0b884bf1a3900de01b81b503330bac17286b907620ebc00b845303320d1a01bc60f029600841d983b1075e0e9c00b813107a605c401b879a836b183c0a583b307620ebc1d38701002e114c35c883d071e06d49db806f06fa3f8c95e41b5871e1ae41a581999d0e1b820a5c70708a6174c27b413188a616cc35d80b90582016492d40218c1a1ae4a72860f04e1005e0fe81310d6a005c38085b300420b0483081b50d5104c601082ad0d6a005c3808021003e16cc1608143060e183c1d780d700321834001801301be04c4055848900ae083c0a586a90e3a004c3e9840303ae182a0a5c013293625bc20187d282871aac3ce86ae8263008422982d281af1ad4a7240378766035a010c01707620ecc22986b500421c0475580370d51021e9db82e1010d00de38385d32141008600b83b10766114c35a8037069a00cc479860d000616cca6b860f0262114c35a83b107660d3401987010042114c35a834d0e024af44b784130a72295c2018e7c8263004c1d780df041e114c0a583b307620d3401987010bea4af42c38ddb08a60d3438e80130e76295c13881fb07fe0d3c02fd3b71afd00de00b8701000600dc00b805f042a17d41d88701076600cc95e85870261017e00b805f08221c7439e405f802e0ec41d980330e021ad438e85b30c16008625f86cb0d51005e0a1801703fa243c0018453004218d40fc8199055a19cc33a883d0065008622987071b89005e0fe86b50e3a114c2d98707069a005c4d38199042616cc1e994d704b207e200bc60f03fa183448780030d6a114c2d982c1042a535c00b802100be4edc74d405f8026))) (q (ReplayFast.packedGroup 6 0x1cf491080a10c761d140038119194e45048cb810c8253037c14c80db116a1fb443d80130006122c3a280070232450419f8a8c82330804592407580c20a8400a4061823201840018f6900c20464001807502be1c6438580711e6a3f5407981dd1c0504660018061169e01840018075166e1c645a3804902be03cc5994075845235d437c88e90d661b2c354851b1da901863788119044a057c38d806118f20ae4094874518062da40e48aa080c308940af86f10df21c6c11481190e161c6403a87450252300c5b490a902922a842f186cb1182031476a853500c101d600182b9001e178c20c843b087210bc2d28acd00ea2d5208cc2250452057c6ba871b0e321bc40de8a2101be0a6408c41bd844a057c38d87190e8a046403881bd02522f7c5fc939b10aa22ec1ea41bd853e06f456e879515c904663a2822b02322d7c5b186c316d504663a2842f072e3df49f187f317c2097408c422b97be300c5b48f7d0fe6215487e8070844b08a437c86cb0d621aa42de871904521ac437c86cb0d52141c38d88c1209208947eb804902be01c402684e309f23f4c84a90330d062134877822b01e62dca0c3c8590fee0e5c4b9818707f61a142f542258e323f5c024815f00061c6c3858b7b18b20e5c334875910f244dc1128c3484572e0c9ea8c5884531c6438d8d7502be00547eb82290092088c001870b00e208ac26c950f072e4e3c7aa8b7a84572e0c62c8c6100be305c1cb809f212e2afc8e08d6500a908a600a8003168e2d3c74f8f55166508860d485ea82bf35d4001871b0e321bc40738049188e2d046228b75189a19a44b988790fd608a411080071b0a04846028c210fce30cc1d1815e8453039c0248c470e362dd438c8c4500062d04626866912e621e4577829f2585088600187191aea039c7eb870b16821c6c5ba8397188e313402486691112201437882211766288455981eb1616001a113c2230091088637c86fd044108967eb8c4516f6315462c839721de22949a587eb109a21a426585c50272052455a875b08764fec57942238cd219c46374221a4fa1ccc940421f8d0e001210ec0030772150210bc235272608e210ad2550e7901b68e2806c842742e48a08b568423172c4648f7b0a664d12107ca570dc1046608c8bfa8393052485441198e8a0122073c745000f3ac45f78bed0cd2083c1088bf300062c745e3800727c60e5c1cc8b61171a036c23888b510f61f9c33e8e2d17ae132c5f882d912a60c2c37980b30391001e107838f17e61ae45f68299000e084c00a82b9023211e40738da3057d084e5f6820f178e0e3c5f78bf301b622d443d87e717ae0f8c6b08bf08423000c223420f97e6000c5f68adb163a111c29e916d116a036a096c047025907167738e3a821b2eb419f8a8e81b7004c3a28743041e000c7008ea3038a22fc605810d15c2016475880db067e0a640a88f58838b1d0c10780130e8a07145fb420f80260f543a280130566183403887210dca1c3460c8c131b6a2fba0e2c70f0e4102260e2838280cf022403340478112011a070c08901c107f6044875283f7022412440ff811203fa005c089001507d604489e483d302244ae41d7811226620e2c0890e9906d6044874e8363310c57682f9176106be66381e500a906ae30e80170c3d066e32680d2831f1f340a0861300a9060e28f922a81cb1c4c0724167853e40f20b0d53713de0c620acc05b28a505563a28c02828b1d1c08e412f828a0f0207bc7070c35032e02f84d9088d02fe6268c61169e02368548b82811701342398631008231345018c3f036e318413f8da910a6079c41f8553013208d41348ebb0c35015652a800301ee1d1c5398a6d14ea023402a86cb056612145358a3d009219a44b98879071e3b540d787e714c5015604680550e8e29cc47f808b094a394c20b810f01d9022e05f8a63000603dc0458a3d072e29d4536870b0e3229ac02485a90fde296a05fc74714e648bc3a38a730a7e032c531808b07b628f453a8a7b0cd6023435c805514da000c07b818f11fe295c3708ff90d7a128c19d8f7514d6114c05f408b94f6023435c874714e629d453688ff0e36380491780ed14ae1b8435e810f14c6022c5ce410f8d7202cc558408d81121d1c5398a75000603dc0c788f9143e0c9c0468a7b0cd6421c51e80a9025e07a2054ce0103620b6c0b4408d8e8e29cc001832714ea29b407b82b302aa29ac1e485a9147a0e5c38b912b0091022e26a8a5a80ab29d4536800301ee063c0458a1f064e0154531808d0d6202a202ece0108e90156001874714e6022c193863101ee063c47f810f1ac20554239805d016e01520aac74714e629b41598a6b0b52000c1938a7501ee063c0f48399228237a4024410f8112000c0458327143e29d407b818f11f229ec02081e907b2011c0b58499021d0236001808b064e287c53a8a6d01ee063c531808d015329ec047804103d1023e8a08a67267102360458a1f0e8e29cc53a8a6d000603dc1598a6b0b5202340408a3d01520122046c6cb14c6000c045832714ea1c1c37886f314d21ce446086a909b64ec405b8cd281171d1c53986b929ca04841c78bf51ac229d45348a6309b60e3c35c80cb1fc6138c684405d8792484c1ed8cce80ab022c239863707260e2c046805500ba2dda046c4930d662ae40fa8d790a6a26f2045c38f26d9) (q (ReplayFast.packedGroup 6 0x4c0c0388709017a145468b80c18bc210ea05ec04f0026006439287070e46344c678824b0c2a2494332826b19be0ddc1648195006218fa053cd071a161454643407d80321c8c3708083260601c439287070e12132c30d86150cca032c03e40838e0e1c8c392801902fa0cf495c86e101b2158c11580828147004c641409785b60ddc164801319f9020e00c87230dc205f419e93b5003e00bc01880d90bb6342c6438cef1a1a15d4125808303d2337416d83770592004c67c40838e0e1c240d281a902ee328203cc0192a32040c6404073a8fe335a01dc6a5068500aea9788dc805300646788d03198a41fc64c40198dba0b5c176801902f61bcc391802900561aa428381fd095a0892015c01901460bac6414029803205ec3928723009200a41f281fc8053006438384e3009a321a00cc01902f61c8c28387250052209c6768562805305ec00c85070de61c1c391870909c60bac98186a90052342467c8013014d00a63838071003205ec28387230de64c0c35482eb0a2e01340518cfc80330b8c0148cd505ae337c13c870905d633ec02d801300760064038817b0e0e1c8c688895b01fa138c1de80790a8a18543b18765031a1e343e08c9921be34f4651863f034635040bc821b196a331465c83eb21b100a616b82eb05c60064038817b0e0e1c8c38485150a26335c6858cfd19c2025c01d84e3077a004c02d86150a8a063432980291a7a18fc0d18cb707d600ac0ec826700be329415c807e805732dc03987070e1233240f2869d03fe05e200cc2e305da0bac16b82250e0e05ec30a831b003200a40158097021201c439287090026030457880bd019e006c04180c30cca017c0e682b913fa0f7a061c6611f51030604b807102f61c1c38486c90c76111c02f843b0b4a13649af8418812f05ec07b402b821205ec39287070e46141c67685630182030c00f91ed0c3605ec3838e0e805301c40bd87250e0e1c8c64d8029192e138c4138569193212e428a84e900a231ca014c0710a2e0bb4639401980520c6c01580990e4a1c8c38482eb05ae0bb400c856d012e32346418c870a9a069a04bc07102f61bcc391895b0a0e4c0c354905724cd00661b38099003205ec39287070e46138c2a288270ad2322466a8cfb19be12e4078801300b6013c8b28a6f09d21d8c3b28ca3003a185487a912d0a420c4c9829455198a059447b8d0280570d9c04c807102f61c94383872309de00ac07885130a2a342c66b82d709c6186c2b481a522ca12e43b184e921ea0074a6882028057026403887250e0e1c8c17582ed190632342888c8709c615a425c8a6f18ea025c05a40298e4a05ec39180990e0e00ac2718827005208b4038817b0e1210ec04bc4f9095900ae04c817b0e4a1c8c114802b104e025c014402b82f61bcc3838723009a00ac01485070d5e028c116c22d06420bac671422d85d6333a04bc22900e2144ca8d832105da31fa015c0710a260c6c0bd87250e4e1c1c02680df012e0c840158c7a812f05ec39287270e0e31fc015c3610c3500a666a832119cd006638387090052025400c802b012213a41c782b1012e08b41148c96845b1c1c391872514c208ae03a804c8453334c1908ce4812f0e3c3838723012a1bcc04b86af00e205ec493892912463d5448f420399c2080c9de8d1882f70bb40bd804f044b0bac39287070e46320c67e80710a2e145467c8cfb09c64ae4676856882f705ec37b87270dba0e4c45f92511f3a4bb2101cce11a321a1c68841fd98fa32243438c9083bb01c438385170a2a33ec68380b5097229bc65141bd99fa145467d417b85ae1bdc6ab410f847a07f2052c013014901d603a810f1d8201d4087820301ce005406d88b510f605ea087c1bd079204a408741bd825201d40ee812900ea000c0de8e011e7635841c780c71de1080e03a8fb083bb0ae47d841bd81be0a6406d88b50fda004c7518f590f163ac2094c0750a8601d4030800301b622d440181bd1c020b3c1e4847d0252349410182f31d461d0c0ee42179d4607768f5811c818f1acc36a80c683931ae423c893b1dd502be35c8e0108f202ba0dec0db116a21ec03a8eb11d823ec40bdd385089d04a603a80d39dce049c7d840af83e222fc1c880af173e054203ac07500c2034c06d88b9112a05ec3a281291fda252c658896b134a24744c39339132904a6030807501a6036c45a817b0e8a001c45d8855116642d445c88951c0248bc31889311d1a264407687c70c76170c2e2810d025204e40de93430dbe189c39581e7045e042437086bd194e465c5c58ad9121a2f8a0dec04108e61b7c601417b9c0201849178631000611e40a8883d090a3a344c880ed165205ec70b8c31015e110c1da817681a748bc31880150d960b3c79d86b102321ce471592cb01a609a41fe86e108e62e82094c3c91ac202040848727042d043609582c680eb039c08780db116a043403a800302521d145508a7d0a7a2a020afc6b70c5e0acc6ef89b5156104a63a2810f01b622d4427810d00060cfc5928b21239201c208cc6b30d963b541c98204821f0ae408680030e8a001c5b48b2515420724601410d8006004c15c843e81430ae42d5407580ea036c45a887b01423fb406f829919824b0c65540a18d7201d47008061245e121406d88b50fda21ec009800314ae03b4370810f0d7a037c14c82d10252) (ReplayFast.packedGroup 6 0x694353806381ba129202bc00118c2010c028814100b62bd414f83c700a71fc443f92c3009100060aa93950462010c028814100b60ae406d8ccd116a22ec43d87ad0fda14f4a17875d01d20e6c14c82a30002037c0298251172200ec56f4053837e07040dd8053099e06d2029c7730f461e0c104824303e501460018050808b000c022805196421d145a4404580ea011426581a50086000c0e7805b1812311c1288f6d025e046c3238397073a1e6442b81bb0f663ab412181f30f46442476393a2808b01d4630804300ea000c02d81a5039e311c0ba939509b22b3c75b8bb90c36357c1ed40439a4e2a7201fc05307ed00ee00580ee8053002c03a80290792122c77483af275a1b4401580df007619440c08f2b00b2235c01f403b9c020f243098d5f02d20b34140402b80161c6c1e4848b1dd2252c9d68eb90da20ebc35b8d35050a5054056926f09be00ac3288613015100ae005894b075e0604795803f052a00ca014c0a1004b000c1f082b91c960f843a282b900322a840128bf9164a38c40038029085a1152014c3e10572006438888bc804b0f8415c8745002a1d0c1598c0a8033000c02f400b8016006439186e080170094177800a804b1c1c03a8709004a1c1c0278029088e017c03886f10c2210ec0bf804880530094027800b00321c9437986f70e4e1c1c39181db026200a48a68ed714c2251494d819e80531c1c30a800b004a013c0e88029067a02144c18f988053009400c804f0016077c098807100ce0744009858d005200ac66e8cef198632cc24e83eb16dd0096012800b0e4a1c1c391807103de33f401d8cfb01b24c0c67c92b90bea158c0ef8cff0816195c65f403b99fa07bc0d2807100161c1c034861503a2176c657803b0a2233e201dc00b0e4a1c9c383872300a2138c27484a7097215a4082890905ce0b748d68117199e001465f804504f20454087402980161c1ca80402580161c940128cfb276a4b4400f906b0cc9009600c800b00e233ac67e81030ca61c94383872300d215cc2888cf909c646b402884e90a8a199465f84b90b3e15a442184cd01fe33da005c02900863224038800b190e1444646400b8052002c38383bd004a31dc2fb915d0346074c05140258e0e138c014801919021c8c01d80571a7a1b8464684e900f20094031835506a631f463f82db01464122031cc7b191615c400c8c810016018c0368c7f29b21cdc3f481fb190901b601883730d960c4a031c00b00321c9c3918fb911860d1a012c70700ae13a400c872309c61b843928a61077a002c38482e5004a0b4464180b301760cd463e805b130634e463f8c8512be31d201dc02900321c8c3708c730e0e138c2a2801919021c9439387230ad212e48e2806d18f628541aa835318fa00ec63f40298052010e00580190e46072c370402980e200a403180710e0e138c053402980e200a402180638a2e144c6884043814e01c2014c043003233c407d87070e461c94530800b0dc2344403186150c3e176c2fb81a5196a00a42b48d0f00ae15c4274803100e6337c69781e91a0608f44c18107198901ce1bb82db0592004c67d40298e0e18542ed8d1100321c8c3708071001612e469e81dd14de471464c907b194601cc66281110051018e00c87230dc21c1c3928a6100e2002c3308cc500c6343c25c8d3d14de47140888c99194601cc014c983040e00a2031c00b0cc233143298d1100321c8c3708cf101f61514031857120de210c07f87371a05010e38383bd0e461c94530806300e2002c00c85150086198476a8cc900fa18fc68a8031094e15e404b8cd7010606940d6915d196d025e0188cc9003233cc0058709294606e407089831a09020e664801919e654642a28063001654ac07087630ed6341440d87e913060de429694d903721a441898ce880fb332400c8cf300161c1c25c8d3d14de471464d8111194a335c4c181b3040e3afc68240438e0e01c428a85450016006430a861f0bee06946798cb700fa345425c8d3d238a326c0218cd680fb01c428a80190e461b8438387250016147c2b4805709d200c400c9519034a025c6708d2f0e6e3412033c7090e0e032a005c07d0106176c0058c7700ce320c02780b5038e31d2033c00b010601f463b85fb191232340338c870a2201c2033c00b00fa31dc0e98c8d191e15d403c87250e0e187c27183bd0ca619942a2913d0b3e2274642884318fa0934033400b810601f400c87230dc21c1c0319519017a030c02780cf00e2145428b80c109c60ef406c8545037a344c678861f227a15d43298d030016167a067c5fb1a2201c468b857f009e33f400c8cf32a321c9438385130c3e342c33283bd113a44f48d48ce11a0a0f840eb87c902c60b9466b40c380321c8c370807d010602f42ed80c30bf6074c0e38071037a02d465240c380e2006439186e100fa020c05e85db0de21bd428a8517018203646548ca303a602d40de40c18bf6029a05eccb7067a01c406c85171965002e42183570015020e03e80190e461b8439287072606020c63b861b16861852041c0710e4a1c1c30d86150cca073465b8515196901f600c87230dc21c1c0388083260601f406081bd0c361c9438380bc818301f404187250e0e320c30d80bd8c2a0784332407d803201c439186e101064c0c03e80a70e1202f464780c1191102f600c87230dc2)))) (q (q (ReplayFast.packedGroup 6 0x2a400f800f0c661aec0c8856b0ada1bec37f87030b6e02e401982c501820cdc05e40a9803e003c06d88b500ea18cc35d829927fa132c2b683410179024631986bb08f202ec0488f0f0ada00b4265925b05324ff2048c0bb0c661aec2eb856c810b003c06d88b50046021414c8530811b47240734085803e0e3c15d86bb1da6015c36686cf016603b202bc6bb051d008e007805701b622d443d800304020a6400f86bb00ea18cc75380450c26008c252405797ba007a028c70f0759007e02b8051003e21ec00180750c6a023404280911fda1adc2b6812709964e0c494408d8086023405a80d2811b000c042c0430026007c0698745010a2b6429e8b1a80a3034c021805101173fb405a40518086014438d80ac803f22d4079401d803a007c1888142810b0144448800300ea184c306804f0002016c3ba85a9010a2c4c5638b27267219a474f858101022c02042c0510a7a2b4c5728399286d015e09f80570c5e0144001847b0179015e028800308f60ae406d88b50fda21ec00980df053238b402b867b0d021bac26d83bf1d3e106c07340578572004c06f829901b622d43f6887b0cf61bac1df8fd480a304fc01484730c620214020404d8a5e0802012c8f704c1006615c802516d1002e1dd841f00120eec30984470c22018421d83bb00e205fc20c40098016013402a8003169e002455f8141182e094400c8e4b00024eec5de83c90151002e026805500062d3c0048abf182e2e0c005836918b1002e0018b4f00122afc0268055170610b43f987b10fe222540a08c1704a21d1c63391110c1a192c000820b0d7a1b2c02b86211a9231ba004c009177a03dc00585e508e60134028805d80ba0f6a028c00300122ef407b8c6f00a61f0c00585e5011631640db804d00aa00641408b83034224fa005c009011a2ef2004ce4b0142392c2258a03001602d472e8a031c96002c05a8b8315f6112c0268055182e3164004805118dd02d638d8e651c0248bc08680ec80172bec7258003169e0e642258c171406002c38d8e65126202047008781245e18ec9e58c6f08c206dc4c882a91ece21ac24d880b20e1002e225804d00322e0c1ed80b518b21c64159878108c206dc0058fe6816b305c23f8afb0896013402a8003169e00243d28c6f0ff202b440186f9052501463658ed50716031c095404d9c96014461f8019000202d455f8613189a018408985a7177a02340268b830102122c07e8c6e809b02d455f8003169e000400c861300a231342d3804d060102d630980510032313405a80f7036e11cc0308631000248bc02684e30a7e36a43fd9014816b0184028922f0142013427180ad036e1e04230853f1fe101465018e4b016a099c309806100a102d67258abf00062d3c0008019022a044c5de8c4d0292018431786b7217a02fc4268f03075e42d431d8183016904563098e4a8227000c5a78c4d021f01840a64103853234ea080c5a921461c4c85740ff805a1812045c4730c62021404b80730c1a1844045408d88e2000c5a780191c9600ec7e680a102de000461f8c4d00c22afc63785a7029203f4245808c81fb1cf439d80490c761af461140fb829239ba07bc6b100f2392a079c0db008503c614f83c681df1ca4157405b97fe03bc02d8a490e86184c5fb40ef80ea2ffa01cd141228a0a6401c405b97f2016c0018b1e80b72ffc4768bff01de016c05080670eea2b742a88b8e81df06940278a9b00062c7c012802902822d8c5c7915101b5002e005821c81d3002c10840e18016288206ec00b02c103660058bd48193002c06440cf80164282065c00b06c5030e00581888103002c04040c18016095a05ec00b23f502de0058180816b002c20640ad80163c2a053c00b0989028e00590528143002c090409780160b62042c00b2425020e0058c7880fb002ca1e4079801645ea039c00b1f6501b6005918480bf002c382405782ea301402783db1d790116005872e80871d1403a800300e2010c005814b0c1a4a5c15c80151442184c02781010e4222d443d87ed00ae1354022405796be2c6c9fd8ad8808b4fdc5938ae527f62daa021cfb10e8a2da40018b2500be01d4306861300022fe45278c130b521c440c39026800b1b2c39c4001808605540218005000204a43d48003008a015c56f8b2102262d92002c0050432010a002c00b0002010c094863507c2005490984730d961ea4022814f00da003c0a58f0b0c261be41ed88c1209202dc00283e90e8a000402181290f52000c6658ade80db055402140578e8a010e8f4800b008604840004043a3d2000c5a480571772318457a829f008630e44f384d5008a12ba033c00b0db5015e00580010db63182029c00b28cd010e02191e91772015c30980550016000c02d800118f22bd45a48c61053e014c8a040578016000c5a489e70002311c02b805518f22bd4630829f02b1015e8f48061000227cc13380518d6e48bc349810d0409010e0058001197a3182000c04300062d240219395000201246308ab7008a184c3088051188e01c462a829f159e03cc57a8bb9007630e2028c043156e011400093950c26311c038814907850116001818a8003000402a804380ea4e5430980010e8a292a000c0710016016c9ca8043008a18b402881410002318402b806718723ecc5dc91450fe221fc3f3804880cf015c35d9395008a) (q (ReplayFast.packedGroup 6 0x149407e847d0012000c04e86b9008a3a8c0138399033a043c3008299071e03bc1a3809905e6154c0cb821680f7001416780490012259c23e82f30be24d648f5403f8f523ac4000819d00164dac0384027828a031a006c0230d7211c401a800d010e00fc00580271e8a06747a38471000214947a280030f52002414c807b072a10544e68ea310f2180485a809d208e10ea03dc4710d720e3c6b4834b020a01ea01fc035007e021e001800900e200d4238883d010e078c0054087800200d4025cef91d6100361c7800d0616025417984710d72012c0818eea801b0c2c00580090cd601c4179803508e21ae4000819d266e13540438893013221dc00640878cd6149499b84d509d900d61c784711dae1ae403c8fcd0076008c11584e3006a35a41a583470dc21224055807b07520ebc1db80f90e6e0b940b788c9022647e4186407b88d63a4c6e882e5022500d61c786b900120bcc185800b004b3e447654023871e009435c803500f6008c35c84450cc601146b084530136186a03dc02300f600941388445080101ee01280230d7200d420484791dae35843d4848f015e03740e440258916008c012807b07b500962388ed7023a1ae401240238d72008c004808702360fcc1398d23020e042c1078d610d7a002c000812105320d1458282f08243284c292819c8237002404387a90235021e35c8087006a008c6b08d25091e1b8400582731a461af40838121068a03bc17985190ad9048687982850695046e00486b9010e00d401180031ac235d424786e100161af436889b502360a641a28b0502a2117c5d3827082371ae408d818501e60cb208dcea3021e44e4758408780461ae42388ed7010e009678882731a460092025c00b0d72012a043c48d08e23b5c01186b900f609d48838025820e00941a58b2d05320bcc005804b8dc2012c004407b84ca11e476b86b91dd5008e01186b90dc20de408586d105ce13d2011c6b90142047408d86e11ac20de436887330cc607e44da8023008a114c079807126061f4c043807a823b198c039411b802600d624886d30dc1003601a834e8013003400440fd801a03f208bc00d0445045600681b0822700340d7407f801a01fa02ac00d00a901960068064807b003401e4049801a0122088c00d1595043e00685ee821b00347eb40f7801a36c2079c00d0f5d03a60068a0a81cf00344a740e3801a259206fc00d13d5036e00689b281b300344dc40d7801a2dea069c00d176d032e0068c56819300345a340c7801a2e6a060c00d182102fe0068c32817b003459b40bb801a30d205cc00d17c902d600689ce8153003455640a5801a2caa048c00d16dd02360068b74810b00345774075801a2bda037c00d15d101b6006892e80c700345d84051801a2b52021c00d16b501060068ad080530034579401f801a2ad200cc00d1515002e0068c1d0016361a00ac71b09160ebc9e1904f019607da005c0031d3e006400a800b09163ba400f865f00e5007e00680031d3e006400a800b0916012400493ad0d7a357c62e8aff01ca01c2005c00d00063a7c00c800b15862e1c00f8c51051a529c3f98855217a000200fcec1001a000c74f8b8700320054306862d000231742d4807300122bfc113944c803300340524015801a000c74f8bc300162b0c3a38c6b0002063c006800100063a7c0058ac3021e3142005cec1001a028457f80151786000c74f800900160a7c8a087f5003e09a400c401f801a007c62180151786000c74f800b01422bfc004829f22821fd434982c70031007e00680151786000c74f800b01422bfc004829f22821fc443f8daf00910066006800100063a7c5e18399141e3aec62e85a90966012200acec10c6201cc0068041001100360068fb100ea01bc00a80df00061adc00c86a7005211ea00ac01f00ea184c02180db116a1fb414c806f000600540068745164a2a842d68a4e803301bc00c807500de018c06f80510d720e3c00f862d0d4e184c0368eeb01360b9c088406380ea010c00b80850c3a018c7e6408580ea00343098fb080df010c037808b003d01be03a804300de18d4064808080df01d402180db0002014445a8863001a1d147258bdf182a1834732852507ea016a028c00d1955013635a83070d9e38aa00cc00d0e8a392c242801880671a4c309809a804748bc00186b7017a3fb4142847b0166081200fc00d1f6100560098042801f18e4022400d803e0034009813100460052006c00f001a00cc06f87a9003d00ce14c804d003e003c06b829900660ae406d88b510f61054340404d8006005406d88b510f61fb40264039888a06aa019c745001e003400f800316361ea401c8033171500e600f87a9005100ce00682b901be101406d400f803e003c00a814b0047038415c400f81b622d44278071011a0002006c01f001e008c1dd8085006611c41d78039012e03a400683a48073007c22b8033810a008c00780db116a218c40187ed11660f842a2801f000200cc01c806f00a216a4335866d0e8a2a940f590a324f6450c3158641049a0d74243852d106a203a037c075001e007c00b874500b500ce0198085001e007c03a802301b622d4037809107761d0c08e861302e21c6c06c4033803e003c06d88b51172021403a801700e2222c43d803309964e0c5da870f071e2efc76a866909f2038a019c07511e6) (ReplayFast.packedGroup 6 0x6743198eb080470044011801c806b04f406b82331eaa399c319808c8067004400e80270032000c0088ea3009219c407980110046510c4028033018211fc0c9800080670e7c33886590001008e2d48000803b016c3a380ca8033024409e401180e20004001801d00fa004406485a90076025c35b800b001236d4809801912a641cc142892b09be172c0754019800600440388019007600740048001001601f406485a91b6a404c309841f0c5e1adc1f28023012e3fb49db8109071603343aa8e850d250066001801d00fa004401a80c880230004011801d00fa00cc00c80290b5200ec35b862f0016002401a86dd00e200f426582ed270621e4440885910aa09fc04286130bae01540e182d700920f94008871309f208844b8403d80e2007401d88df211a055a01ac01d00760024005866b07c63b5444386bd00921c4c34584f900e100ce01d801d00fa002c0048003083e184c038810d1b6a111a00cc0090076002c019801907325072019c29f283e03c200cc03300120a7c00e80971fda1adc01d800b00060064030922f050a081405894e300fd0066019803b001600243098055028239cc00e804300a60062019c009053e007404b8fed007601f4005866b00020f84009871b1c02022c91780ed050a026408483e31daa221c35e867b26c6284ca15804911061b9c141839d0a520bd46fb87f50d1a01a401e83c7028e022200ec023001200ec005866b003a000400180b5017a5274019860d017600d403181150082004c096404180c60e642d4829f016a19ac7338717288651cc21887db100a1fac29383250fc641c4a75821301ea09140fa403580020074019860d017616a4011949d000602f4004803b001619ac05c944d1cce3804309816905b60a02019c01d01720024001801d017a008ca4e829f016a00ec00581a7006602a401a8063022a011c03d403580ce0022019c003017e02f400580e92271008e004803b001619ac00e80010006028401180bd034e02e405480330c9602ec01a8061017e053404f8063002a399a01ac0010046007405080a90172000c0d380bd0c5a01cc03187cd02820102019c0a10046007405480b90006069c05e8001006611f401a806303d61f3407d8141017e010630980548067008c00e80b9001200ec005866b00021cf49108ee900c202ec733862d0145008e01d8097094a0e8c011803300c21cf201dc6cb0082013476a803b07460e246f6404d8012010424280490cd2038400182b3003a000405e80bb02de02e40548e670b52018c1cb944303d611fc9aa40418566007400080090006010402680bd01760204a4e85a91cce0a7c02486132a2201543f59160809b1b2c358804d0df216f4354404d9e7648bc08c40419e76018491781190566043400e8009000602f405d8081293a399c14f8717072e44ac024401d803a010403080090002002c3358525009e043402687390c761894432887726f201c2026c0010016149400486bd1efe0134024404f8016002488880590d7a284a020c0010012010435e86cb0092002c2928f7f009b224c43b8dae8083000c02686b900121ac4005866b0e56183400080710c26015402780510dfa1c6c02487e710f242d4447933705e6017482881e708d60104088405d8dda16a4064941d00510146027800900e2135439c863b0e7615143588b3b245e000400585250d721cac0289025202a478c8ec901b00ba0dd410f804880bb01c4358800b0d7200040048003091602ac27c804880a3013c038800b00020024001805d015616a4481835b00910136026801d00150136306862d00a21c6c3708393009a1cfc33292ed0c2601e4136404d800218ec326804c80a31834000922f0e7218ec026c049001201c43f388790dc242d448180df1de100762a2801d009a1be4030832f1f99007636586b10a8a0074030800512ce05b40cd401d8d961ac42a286a7003a001439d8dfd0159007635886a70a8a020436586f911821aa43099061009e0f6c0388d6110720bb43e984b909ce05cc22c801c809b05bc24281d5245e0132020c66b013602ac2d4808f00a2010403783990e2e01da047c5a90cd60a7c04780c7289a010a055c0c901a600a414f808e814716a400180bd28865134402949d0f5201cc0548d5900c5026e04d802500e20acc888860d00fa000400586bd01ee2e746de80be81370094159802500b3002c14c80710006444430680010d7a016403e80f7173a02f414f949c80fb444436988bf02bd016603891110d7a183400586b908a6028c07b8ecb05e61b741a3402580e2000c751829700fa0a6414f81c500b23ac426c813700161ae422988bf14ae0d1c179802480fb3d9403e408790ee4b0a03ec087000201c4005866b00fa1ae435b81c50bca06747ae84d502b501f600580870002000c751871900e2012496188830fea01f439d86bd0242014c7ae804b0056026a03ec00b010e00040018ea300e2122c006807d1eba012c04dc0950282183c02a409580063a8c1e283c7072e0274048c7470121021e0438f650015021e01380870091020e0018ea3004e0e640c990711eba071401fc083007d021e0018ea30732000438c8071258621e444093631002223c42a809d024a1d1c8e481c500b2001a03dc433093205aa01fc1ff004e06740018ea30f5203cc0308eb10002169c03d800b007e))) (q (ReplayFast.packedGroup 5 0x6c00b8001001e000c00a80230022007437e871908da0344927804924ae0c4c08b802d113e00841f88018804301c4751801f8012019414f839700ea1964014401d842a004401d8650802f005c008801b8d621b2c167831d0ac1005e00a802303ee0edc017800f002241f401880b71aea1cc495980170d6e18cc43e4017802a008c0fb83b7003600b41c28093001e004439d92511aea493c18984650e5a03fa00ac017003a033c00a800f0e36000c23d848b075e3c0c00f82db088a109c2fb80c2803f1c6c00a8750803b0054007871b002600449d6848b0006002c01e8008802f00ec038872d002a003c38d80130022185400b861d0c661af4222800121a2007200bd3ad0916000c01d8071002a003c38d80110092002c0048027002e3ac47aa93850052032409a801e802f18cc01b8016803b002c004813b004900560078e010e36004435886cb1e760f240028bc90b0e03b401d92b2801f2f7435c8011001e1bf438d8d750046003400584711bfe34d417980090d7200441c780711f2200dc765400f8d720044007802308e20e3c00680490016002408b80710e761af4a3288870136047c00e868a801f002c0048049022e000c00a80130d72004400080410532003c01086d10dba015c04c80b3008600e415d855f1712132c0228ee927ee03cc31d80271d4621e4440839903d620043d881010106083424d805a8073003c0018011002a004c004800b00820a6401086dd00ae02cc35c897f1dd500866a7800f80220054004800b0092005c265800e802f00049fb80271eba067443c81eb0a4a2e7485a937a801f004435c800f00420dec01c400f802e114c007403980e2004c01c87d280432cec009848900220bbc01040258006527403180250179010e0018453107a07c2020c02716063a8a01ec027038a0094751403b8136002201ac72b0d6e478c9f283aa805701240048011000219c400186791d460714025888301ca00ac3fa805b203e035a018c1f7209e04cc01840338092002c004806d01ce036482c80e28063427c02f40238066008c00586cb0d6200d405380ad0df22304354803b0062526c37092ed233100ee00883112132493c8cc40358066008c00586cb1e761ac40628535053900ce0118bdd0015009614f91410fe21fac44a880107320492011c011003200940198023009200440e28009006a036c004829f0002021c01a829f05f20e643ed880511261f8c9058f3320e250b450380f503da120444d40359cf6278a019c00300223a8a012c011004d008e0388009002200940198022803b13e400e4023823e002402486b90022011401a8027073e008c3f783f909b2) (q (ReplayFast.packedGroup 4 0x5c00287370022012400a8001001e000c00480190cd201c47518f5d0136071400f92c31102220c42087f5012a0524758801b033a13542aa809d001219a433e88830fea2204420819d1d463d740e290b90aaa04f200dc6b70c661b8477883931a59006600a800f00063cec01940058036132c00880150046000400780030012001400588c91d463d7404d81c5053e0c2475880190d7a1ce45b6819d0c661bf400a8023001e00d403540058036005c00a80230022001437c8d751182116406a401b8022012400b80150046000c00d87390df61be438c8d750012007435882911182147c28384591a6a06740388f07013a055c6b0401d8092003c0048669000600440008015001600740108e2d11061fd404a8139032210540ce401da7ee3a8c7ae81c51102220c14f88410fea025409c81910246067200dc003002a008c36588c90d7a1b2c36c80090036002c0088001009601c200dc00b002200044c08009033a10545ce40178002003c00180150046004400b91990e7a232439f93231aea012400586bd0db219c400480190996260401081208033003c0048015004600445ce819d005601c200bc03b002e006431d80010852003c0018015002201240058009022e01740388ea3003e38b49b18879072e216486280d6803300442f440178022) (ReplayFast.packedGroup 3 0x1c00880030092000401180050012004c75181c50e8e0a7c8858152800b00040028011007d0006002801100a6098c030800f001a066400480010e7a002c31d8eb10ec20672007c0050022098c0298049000e000c00a80090cd2003c00b8eb0801f003c05e401789b617c4440809b0e8e21546294007800a004400180a5002e014c13180b9000e00640378009053e4f7c0004019800a004400b8263000e018402980b9001a0664000800b0b4e03f200bc005002200fc0118013018e000c052804900de0024334815c802b00140088e24801f52740b38e66800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41829 : (runProg 6 (evenMask 217) (s41829,get4 s41829 0) p41829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h104 h108 h109 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7705,(R u1 Z4 1)⟩,⟨Z653,(R (R Z4687 u114 114) u124 124),Z653,Z653⟩,⟨Z1369,(R (R Z5625 u96 96) u109 109),Z1369,Z1369⟩,⟨Z2228,Z6895,Z2228,Z2228⟩⟩,⟨⟨(R Z166 u20 20),Z3782,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u1 Z827 1),(R Z4939 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1564,Z5986,Z1564,Z1564⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7056,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,(R Z5314 u96 96),Z1046,Z1046⟩,⟨Z1788,Z6570,Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z7221,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,(R (R Z4423 u96 96) u100 100),Z497,Z497⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5495 u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),Z6784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,Z7462,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7753,(R u65 Z25 65)⟩,⟨Z689,Z4784,Z689,Z689⟩,⟨Z1390,(R (R Z5670 u100 100) u124 124),Z1390,Z1390⟩,⟨Z2310,Z6922,Z2310,Z2310⟩⟩,⟨⟨Z268,Z3825,Z268,Z268⟩,⟨Z883,(R (R Z4985 u96 96) u114 114),Z883,Z883⟩,⟨(R u64 Z1625 64),Z6138,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2757,Z7097,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z402 1),Z4218,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1082,(R (R Z5344 u96 96) u109 109),Z1082,Z1082⟩,⟨Z1873,Z6716,Z1873,Z1873⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z7265,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4446 u96 96) u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u57 Z1250 57),(R (R Z5524 u100 100) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2055 u56 56),Z6809,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3443,Z7523,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z714 7),(R Z4824 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1422 84),(R (R Z5745 u115 115) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2412,(R Z6954 u104 104),Z2412,Z2412⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨(R Z942 u20 20),(R (R Z5049 u115 115) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1700 65),Z6314,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2838,(R Z7140 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z452,Z4276,Z452,Z452⟩,⟨Z1119,(R Z5380 u124 124),Z1119,Z1119⟩,⟨(R Z1922 u109 109),Z6738,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7325,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z572 u44 44),(R (R Z4506 u100 100) u124 124),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5579 u115 115) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2145,Z6840,Z2145,Z2145⟩,⟨Z3489,Z7589,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z783,(R Z4853 u114 114),Z783,Z783⟩,⟨Z1485,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1485,Z1485⟩,⟨(R u108 Z2487 108),Z7016,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1008 84),(R Z5240 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1756,(R Z6430 u104 104),Z1756,Z1756⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7193,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z479,Z4344,Z479,Z479⟩,⟨(R u7 Z1146 7),(R Z5433 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,Z6756,Z1969,Z1969⟩,⟨Z3341,Z7416,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z591 108),(R Z4590 u109 109),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1341,(R (R Z5603 u96 96) u115 115),Z1341,Z1341⟩,⟨Z2207,Z6866,Z2207,Z2207⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7715,(R u1 Z12 1)⟩,⟨(R Z673 u30 30),(R (R Z4704 u115 115) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1374,(R (R (R Z5630 u96 96) u109 109) u124 124),Z1374,Z1374⟩,⟨Z2235,Z6901,Z2235,Z2235⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z845 65),(R Z4953 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),Z6002,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2633,Z7068,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z363 71),Z4078,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1056,(R Z5319 u109 109),Z1056,Z1056⟩,⟨(R (R Z1814 u100 100) u115 115),Z6606,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7232,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z514,(R Z4430 u96 96),Z514,Z514⟩,⟨(R u120 Z1212 120),(R (R Z5509 u96 96) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2019 71),(R Z6788 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3413,(R Z7482 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7762 u104 104),(R u65 Z29 65)⟩,⟨Z693,Z4788,Z693,Z693⟩,⟨Z1394,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),Z6932,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z284,Z3837,Z284,Z284⟩,⟨(R u84 Z892 84),(R (R Z5000 u100 100) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),Z6178,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2766 u125 125),Z7107,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4240,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5348 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1888,Z6720,Z1888,Z1888⟩,⟨(R u126 Z3207 126),(R Z7273 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,(R (R Z4451 u96 96) u115 115),Z548,Z548⟩,⟨(R u121 Z1268 121),(R Z5528 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6815,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3449,Z7528,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z722 7),(R Z4829 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5768 u114 114),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2427 u63 63),Z6972,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z3907,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z969 u115 115),Z5199,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1706,(R Z6330 u104 104),Z1706,Z1706⟩,⟨(R Z2851 u63 63),Z7152,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z459,(R Z4292 u114 114),Z459,Z459⟩,⟨Z1125,(R (R Z5395 u109 109) u124 124),Z1125,Z1125⟩,⟨Z1928,Z6742,Z1928,Z1928⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩,⟨⟨Z577,Z4518,Z577,Z577⟩,⟨Z1315,(R (R Z5589 u96 96) u100 100),Z1315,Z1315⟩,⟨(R (R Z2161 u46 46) u58 58),Z6845,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3501,Z7594,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,(R Z4866 u124 124),Z799,Z799⟩,⟨(R Z1497 u125 125),(R (R Z5845 u115 115) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7030 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4006,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1013 84),(R (R Z5245 u96 96) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6474 u104 104),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2945 57),(R Z7197 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,(R Z4371 u96 96),Z483,Z483⟩,⟨(R u71 Z1161 71),(R (R Z5437 u96 96) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u104 104),Z6764,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨Z605,(R Z4615 u124 124),Z605,Z605⟩,⟨Z1347,(R (R Z5609 u96 96) u109 109),Z1347,Z1347⟩,⟨(R Z2212 u44 44),(R Z6877 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3550,(R Z7647 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,Z7740,(R u1 Z16 1)⟩,⟨(R (R Z678 u30 30) u46 46),Z4735,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1379,(R (R Z5636 u96 96) u124 124),Z1379,Z1379⟩,⟨(R u108 Z2275 108),Z6907,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z853 65),Z4969,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6026,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2719,Z7072,Z2719,Z2719⟩⟩,⟨⟨(R Z386 u104 104),Z4094,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1070,(R Z5325 u124 124),Z1070,Z1070⟩,⟨Z1819,(R Z6634 u104 104),Z1819,Z1819⟩,⟨(R u57 Z3022 57),Z7249,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R (R Z4438 u96 96) u109 109),Z519,Z519⟩,⟨(R u120 Z1224 120),(R (R Z5513 u96 96) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2024 u104 104),Z6796,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,Z7800,(R u65 Z33 65)⟩,⟨Z700,Z4792,Z700,Z700⟩,⟨Z1400,(R Z5711 u114 114),Z1400,Z1400⟩,⟨(R u126 Z2390 126),Z6936,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,⟨(R Z915 u114 114),(R Z5015 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1672 1),Z6198,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7123 u104 104),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4254,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,(R (R Z5357 u100 100) u114 114),Z1105,Z1105⟩,⟨Z1897,Z6725,Z1897,Z1897⟩,⟨(R u127 Z3254 127),Z7293,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z554,(R Z4456 u96 96),Z554,Z554⟩,⟨(R u121 Z1276 121),(R Z5540 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6822,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3456,Z7543,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z770,(R (R Z4833 u96 96) u115 115),Z770,Z770⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5784 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6992,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩⟩,⟨⟨(R u7 Z312 7),Z3931,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5220 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1718,Z6366,Z1718,Z1718⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7162,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z464,(R Z4317 u96 96),Z464,Z464⟩,⟨Z1129,(R (R Z5410 u115 115) u124 124),Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),Z6748,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3322,(R Z7357 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z581 108),(R Z4546 u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1326,(R (R (R Z5593 u96 96) u100 100) u115 115),Z1326,Z1326⟩,⟨Z2171,(R Z6851 u104 104),Z2171,Z2171⟩,⟨Z3517,Z7599,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z807 u79 79) u96 96),Z4885,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u126 Z1535 126),(R (R Z5864 u115 115) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),Z7042,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4018 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1017 84),(R Z5279 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1767,Z6506,Z1767,Z1767⟩,⟨(R u121 Z2949 121),Z7205,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z487,(R Z4390 u109 109),Z487,Z487⟩,⟨(R u71 Z1169 71),(R (R Z5452 u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z6772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,Z7445,Z3373,Z3373⟩⟩,⟨⟨Z621,(R (R Z4643 u109 109) u124 124),Z621,Z621⟩,⟨Z1358,(R Z5613 u96 96),Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z6887,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3568,Z7661,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7747,(R u65 Z20 65)⟩,⟨Z682,Z4747,Z682,Z682⟩,⟨Z1386,(R (R Z5643 u96 96) u115 115),Z1386,Z1386⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6912 u104 104),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩⟩,⟨⟨Z247,Z3809,Z247,Z247⟩,⟨Z864,(R Z4981 u96 96),Z864,Z864⟩,⟨(R u64 Z1615 64),Z6074,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7077 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4202 u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1075,(R (R Z5340 u96 96) u100 100),Z1075,Z1075⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6686 u104 104),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7256,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z535,(R Z4442 u96 96),Z535,Z535⟩,⟨(R u57 Z1242 57),(R Z5517 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2043,Z6803,Z2043,Z2043⟩,⟨Z3433,(R Z7507 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7820,(R u1 Z37 1)⟩,⟨Z704,(R Z4800 u96 96),Z704,Z704⟩,⟨Z1407,(R (R Z5730 u109 109) u124 124),Z1407,Z1407⟩,⟨(R Z2396 u109 109),(R Z6941 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨Z935,(R Z5036 u114 114),Z935,Z935⟩,⟨(R u65 Z1692 65),Z6266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7130,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z440,(R Z4266 u100 100),Z440,Z440⟩,⟨Z1112,Z5373,Z1112,Z1112⟩,⟨Z1909,Z6733,Z1909,Z1909⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7297,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z563,(R (R Z4464 u96 96) u124 124),Z563,Z563⟩,⟨Z1282,(R (R Z5564 u109 109) u124 124),Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z6832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3471,Z7572,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z779,(R Z4842 u100 100),Z779,Z779⟩,⟨Z1475,(R (R Z5805 u114 114) u124 124),Z1475,Z1475⟩,⟨(R u64 Z2464 64),(R Z6996 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3976,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1004 84),(R Z5236 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1726,Z6410,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7181,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z472,Z4326,Z472,Z472⟩,⟨(R u7 Z1139 7),Z5424,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z6752,Z1957,Z1957⟩,⟨Z3327,(R Z7378 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z585 108),(R Z4566 u114 114),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1337,(R Z5599 u96 96),Z1337,Z1337⟩,⟨Z2187,Z6860,Z2187,Z2187⟩,⟨Z3527,(R Z7613 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3775,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z814 1),(R (R Z4896 u115 115) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1546 126),Z5970,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7046,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4041 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1032,(R (R Z5298 u114 114) u115 115),Z1032,Z1032⟩,⟨Z1773,Z6538,Z1773,Z1773⟩,⟨(R u121 Z2955 121),(R Z7210 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R Z4415 u124 124),Z491,Z491⟩,⟨(R u71 Z1175 71),(R Z5476 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z6779,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,Z7452,Z3380,Z3380⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4666 u124 124),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1364,(R (R Z5619 u96 96) u114 114),Z1364,Z1364⟩,⟨(R u108 Z2223 108),Z6891,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3574,Z7691,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7707 u104 104),(R u1 Z5 1)⟩,⟨Z654,(R (R Z4688 u114 114) u124 124),Z654,Z654⟩,⟨Z1370,(R (R (R Z5626 u96 96) u109 109) u114 114),Z1370,Z1370⟩,⟨Z2232,(R Z6896 u104 104),Z2232,Z2232⟩⟩,⟨⟨(R u84 Z181 84),Z3783,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z828 1),(R Z4944 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1574,Z5990,Z1574,Z1574⟩,⟨Z2626,Z7058,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1049,Z5316,Z1049,Z1049⟩,⟨Z1790,Z6574,Z1790,Z1790⟩,⟨(R u121 Z2963 121),(R Z7222 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R (R Z4424 u96 96) u100 100),Z499,Z499⟩,⟨(R Z1206 u56 56),(R (R Z5497 u114 114) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1997 7),Z6785,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,(R Z7463 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7754 u104 104),(R u65 Z26 65)⟩,⟨Z690,Z4785,Z690,Z690⟩,⟨Z1391,(R (R Z5678 u100 100) u124 124),Z1391,Z1391⟩,⟨Z2313,Z6923,Z2313,Z2313⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z884,(R (R Z4986 u96 96) u115 115),Z884,Z884⟩,⟨(R u64 Z1626 64),Z6142,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2758,Z7100,Z2758,Z2758⟩⟩,⟨⟨Z410,Z4220,Z410,Z410⟩,⟨Z1088,(R Z5345 u96 96),Z1088,Z1088⟩,⟨Z1876,Z6717,Z1876,Z1876⟩,⟨(R u126 Z3204 126),Z7266,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4447 u96 96) u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u57 Z1251 57),(R Z5525 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,Z6810,Z2083,Z2083⟩,⟨Z3445,Z7524,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z716 7),(R (R Z4826 u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1423,(R Z5748 u124 124),Z1423,Z1423⟩,⟨Z2423,Z6961,Z2423,Z2423⟩⟩,⟨⟨Z297,Z3875,Z297,Z297⟩,⟨Z943,(R Z5052 u124 124),Z943,Z943⟩,⟨(R u65 Z1701 65),Z6318,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),Z7145,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z453,Z4278,Z453,Z453⟩,⟨Z1121,(R Z5384 u114 114),Z1121,Z1121⟩,⟨(R Z1923 u109 109),Z6739,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7333,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z573,(R (R Z4507 u100 100) u124 124),Z573,Z573⟩,⟨(R Z1312 u58 58),(R Z5582 u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6841,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3491,Z7590,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z784,(R Z4857 u124 124),Z784,Z784⟩,⟨Z1487,(R (R (R Z5830 u109 109) u115 115) u124 124),Z1487,Z1487⟩,⟨(R u108 Z2493 108),(R Z7017 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3998 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5241 u96 96) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6454,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2939 57),Z7194,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z480,(R Z4362 u124 124),Z480,Z480⟩,⟨(R u7 Z1148 7),(R Z5434 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u104 104),Z6757,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3351,(R Z7418 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z592 108),Z4594,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1343,(R Z5604 u96 96),Z1343,Z1343⟩,⟨Z2208,Z6868,Z2208,Z2208⟩,⟨Z3546,Z7644,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7718 u104 104),(R u1 Z13 1)⟩,⟨(R (R Z675 u30 30) u46 46),(R Z4714 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1375,(R (R Z5632 u96 96) u114 114),Z1375,Z1375⟩,⟨Z2241,Z6903,Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z847 65),(R Z4964 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1592 127),Z6006,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2634 u52 52),Z7069,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4082,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,Z5320,Z1058,Z1058⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6610 u104 104),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨Z515,(R Z4431 u96 96),Z515,Z515⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5510 u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2021 71),Z6793,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3415,Z7491,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7777 u104 104),(R u65 Z30 65)⟩,⟨Z695,Z4789,Z695,Z695⟩,⟨Z1395,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1395,Z1395⟩,⟨(R (R Z2320 u46 46) u61 61),Z6933,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z285,Z3839,Z285,Z285⟩,⟨(R u84 Z901 84),(R Z5006 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1666 1),Z6182,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2767 u125 125),Z7118,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4246 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5350 u96 96) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z6721,Z1893,Z1893⟩,⟨(R u126 Z3208 126),Z7275,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z549,(R (R Z4452 u96 96) u115 115),Z549,Z549⟩,⟨(R u121 Z1270 121),(R (R Z5530 u100 100) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z6818,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3451,Z7530,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z723 7),(R (R Z4830 u96 96) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1447,(R Z5772 u124 124),Z1447,Z1447⟩,⟨(R u127 Z2433 127),Z6976,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3915,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),(R Z5206 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7153 u104 104),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z460,(R Z4306 u124 124),Z460,Z460⟩,⟨Z1126,(R Z5401 u124 124),Z1126,Z1126⟩,⟨Z1931,(R Z6743 u104 104),Z1931,Z1931⟩,⟨Z3318,Z7354,Z3318,Z3318⟩⟩,⟨⟨Z578,Z4526,Z578,Z578⟩,⟨Z1317,(R (R (R Z5590 u96 96) u100 100) u109 109),Z1317,Z1317⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6847,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3503,Z7596,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z802,(R Z4874 u124 124),Z802,Z802⟩,⟨(R Z1498 u125 125),(R Z5848 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2512 57),Z7037,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5256 u100 100) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1763 u114 114),Z6494,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R Z4372 u96 96),Z484,Z484⟩,⟨(R u71 Z1163 71),(R (R Z5438 u96 96) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,Z6766,Z1975,Z1975⟩,⟨Z3357,Z7438,Z3357,Z3357⟩⟩,⟨⟨Z609,(R Z4616 u124 124),Z609,Z609⟩,⟨Z1349,(R Z5610 u96 96),Z1349,Z1349⟩,⟨(R Z2213 u44 44),Z6884,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3563,Z7651,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7741,(R u1 Z17 1)⟩,⟨Z679,Z4736,Z679,Z679⟩,⟨Z1381,(R (R (R Z5638 u96 96) u114 114) u115 115),Z1381,Z1381⟩,⟨(R u108 Z2281 108),Z6909,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z854 65),(R Z4977 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1611,Z6030,Z1611,Z1611⟩,⟨Z2735,Z7073,Z2735,Z2735⟩⟩,⟨⟨Z387,(R Z4114 u124 124),Z387,Z387⟩,⟨Z1072,(R Z5327 u96 96),Z1072,Z1072⟩,⟨Z1822,Z6642,Z1822,Z1822⟩,⟨(R u57 Z3032 57),Z7250,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z522,(R (R Z4439 u96 96) u109 109),Z522,Z522⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5514 u96 96),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2031,Z6798,Z2031,Z2031⟩,⟨Z3427,Z7502,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7802,(R u65 Z34 65)⟩,⟨Z701,(R Z4793 u114 114),Z701,Z701⟩,⟨Z1401,(R Z5715 u124 124),Z1401,Z1401⟩,⟨(R u126 Z2391 126),Z6937,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z289,Z3858,Z289,Z289⟩,⟨Z917,(R Z5019 u124 124),Z917,Z917⟩,⟨(R u1 Z1674 1),Z6202,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2806 126),Z7127,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4262 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1106,(R (R Z5361 u100 100) u124 124),Z1106,Z1106⟩,⟨Z1898,(R Z6726 u104 104),Z1898,Z1898⟩,⟨(R u127 Z3255 127),Z7294,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z557,(R (R Z4461 u96 96) u124 124),Z557,Z557⟩,⟨(R u121 Z1277 121),(R Z5549 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),(R Z6824 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3458,Z7545,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z771,(R Z4834 u96 96),Z771,Z771⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5789 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6993,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z314 7),Z3939,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1001 84),(R Z5222 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7164 u104 104),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z467,(R Z4318 u96 96),Z467,Z467⟩,⟨(R u7 Z1132 7),(R Z5413 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6749,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3323,Z7370,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z582 108),(R Z4547 u124 124),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1328,(R (R Z5594 u96 96) u100 100),Z1328,Z1328⟩,⟨(R u108 Z2173 108),Z6856,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3519,Z7605,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨(R (R Z808 u79 79) u96 96),(R Z4887 u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u126 Z1536 126),Z5954,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2550 121),Z7043,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4022,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,(R Z5283 u124 124),Z1023,Z1023⟩,⟨Z1768,(R Z6514 u104 104),Z1768,Z1768⟩,⟨(R u121 Z2951 121),Z7206,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z488,Z4396,Z488,Z488⟩,⟨(R u71 Z1171 71),(R Z5462 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z6773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z7446,Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R Z4644 u109 109) u124 124),Z625,Z625⟩,⟨Z1359,(R (R Z5615 u96 96) u124 124),Z1359,Z1359⟩,⟨(R u108 Z2219 108),Z6888,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3569,(R Z7662 u104 104),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7748,(R u65 Z21 65)⟩,⟨Z683,(R Z4749 u124 124),Z683,Z683⟩,⟨Z1387,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1387,Z1387⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z6918,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩⟩,⟨⟨Z262,Z3821,Z262,Z262⟩,⟨Z869,(R Z4982 u96 96),Z869,Z869⟩,⟨(R u64 Z1616 64),(R Z6082 u104 104),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7085,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4203 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1076,(R Z5341 u96 96),Z1076,Z1076⟩,⟨(R (R Z1842 u44 44) u52 52),Z6713,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7257,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4443 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u57 Z1244 57),(R (R Z5519 u96 96) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,Z6806,Z2052,Z2052⟩,⟨Z3437,Z7512,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R Z7824 u104 104),(R u1 Z38 1)⟩,⟨(R u7 Z707 7),(R Z4801 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1410,(R Z5732 u114 114),Z1410,Z1410⟩,⟨Z2401,Z6949,Z2401,Z2401⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨(R Z938 u20 20),Z5038,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),Z6294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R Z7132 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z441,Z4270,Z441,Z441⟩,⟨Z1114,(R Z5374 u109 109),Z1114,Z1114⟩,⟨(R Z1919 u109 109),Z6735,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7298,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z569 u44 44),(R Z4470 u100 100),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1288,(R Z5570 u124 124),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z6834 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3472,Z7578,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z780,(R (R Z4847 u100 100) u124 124),Z780,Z780⟩,⟨Z1476,(R (R Z5809 u115 115) u124 124),Z1476,Z1476⟩,⟨(R u64 Z2474 64),Z7000,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3982,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5237 u96 96),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1729,Z6414,Z1729,Z1729⟩,⟨(R u120 Z2908 120),(R Z7183 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨(R u7 Z1141 7),(R Z5429 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,Z6753,Z1959,Z1959⟩,⟨Z3331,(R Z7383 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u108 Z587 108),(R Z4582 u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1338,(R (R Z5600 u96 96) u109 109),Z1338,Z1338⟩,⟨Z2189,Z6862,Z2189,Z2189⟩,⟨Z3530,Z7615,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3776,Z163,Z163⟩,⟨(R u1 Z817 1),(R Z4899 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1547 u96 96),Z5974,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7048 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4042 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1038,(R (R Z5301 u114 114) u124 124),Z1038,Z1038⟩,⟨Z1779,Z6542,Z1779,Z1779⟩,⟨(R u121 Z2956 121),Z7215,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z492,(R Z4416 u124 124),Z492,Z492⟩,⟨Z1182,(R Z5479 u124 124),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,Z7454,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u109 109),(R Z4667 u124 124),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1365,(R (R Z5620 u96 96) u115 115),Z1365,Z1365⟩,⟨(R u108 Z2224 108),Z6892,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3575,(R Z7692 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7712,(R u1 Z6 1)⟩,⟨Z657,(R (R Z4702 u115 115) u124 124),Z657,Z657⟩,⟨Z1372,(R (R (R Z5627 u96 96) u109 109) u115 115),Z1372,Z1372⟩,⟨Z2233,Z6898,Z2233,Z2233⟩⟩,⟨⟨(R u84 Z184 84),Z3784,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z840 65),(R Z4946 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1577 u63 63),Z5994,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2629,Z7059,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z361 71),(R Z4071 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,Z5317,Z1051,Z1051⟩,⟨Z1791,(R Z6582 u104 104),Z1791,Z1791⟩,⟨(R (R u121 Z2964 121) u125 125),Z7227,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z500,(R Z4427 u96 96),Z500,Z500⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5501 u115 115) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3390,(R Z7469 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7758,(R u65 Z27 65)⟩,⟨Z691,(R Z4786 u96 96),Z691,Z691⟩,⟨Z1392,(R (R (R Z5685 u100 100) u109 109) u124 124),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z6925,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨(R Z885 u20 20),(R Z4987 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1627 u30 30),(R Z6150 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2761,Z7101,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),Z4226,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5346 u96 96) u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z6718,Z1879,Z1879⟩,⟨(R u126 Z3205 126),(R Z7267 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,(R (R Z4448 u96 96) u114 114),Z546,Z546⟩,⟨(R u57 Z1254 57),(R (R Z5526 u100 100) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z6811,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,Z7525,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z719 7),(R Z4827 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1428 84),(R Z5759 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2425 u63 63),Z6964,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨(R u84 Z945 84),Z5193,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7146,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z456,Z4280,Z456,Z456⟩,⟨Z1123,(R Z5385 u115 115),Z1123,Z1123⟩,⟨Z1924,Z6740,Z1924,Z1924⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7338 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z575,(R (R Z4508 u100 100) u124 124),Z575,Z575⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5587 u96 96) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6842,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3498,Z7591,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z795,(R Z4860 u109 109),Z795,Z795⟩,⟨(R Z1495 u125 125),(R (R Z5833 u109 109) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7026,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4000 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5242 u96 96) u115 115),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1760 u100 100),Z6462,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R Z4364 u124 124),Z481,Z481⟩,⟨(R u7 Z1149 7),(R (R Z5435 u96 96) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u104 104),Z6758,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3352,Z7427,Z3352,Z3352⟩⟩,⟨⟨Z593,(R Z4602 u115 115),Z593,Z593⟩,⟨Z1344,(R (R Z5606 u96 96) u124 124),Z1344,Z1344⟩,⟨Z2209,(R Z6869 u104 104),Z2209,Z2209⟩,⟨Z3547,Z7645,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3606,Z7734,(R u1 Z14 1)⟩,⟨(R (R Z676 u30 30) u46 46),(R Z4715 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1376,(R (R Z5633 u96 96) u115 115),Z1376,Z1376⟩,⟨(R u108 Z2269 108),Z6905,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3791,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z849 65),(R Z4966 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1594 127),(R Z6010 u104 104),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2635 u52 52),Z7070,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4084,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,(R Z5321 u114 114),Z1060,Z1060⟩,⟨(R (R Z1816 u100 100) u115 115),Z6618,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u57 Z3020 57),(R Z7243 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z517,(R Z4432 u96 96),Z517,Z517⟩,⟨(R u84 Z1220 84),(R Z5511 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),Z6794,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,Z7797,(R u65 Z31 65)⟩,⟨Z696,Z4790,Z696,Z696⟩,⟨Z1397,(R (R Z5703 u100 100) u124 124),Z1397,Z1397⟩,⟨(R u126 Z2386 126),Z6934,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z286,Z3840,Z286,Z286⟩,⟨(R u84 Z902 84),(R Z5010 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1668 1),Z6190,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2769 u125 125),Z7121,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4247 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1103,(R Z5354 u100 100),Z1103,Z1103⟩,⟨Z1894,Z6723,Z1894,Z1894⟩,⟨(R u126 Z3209 126),(R Z7278 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z551,(R Z4454 u96 96),Z551,Z551⟩,⟨(R u121 Z1271 121),Z5532,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z6819,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3452,Z7539,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z725 7),(R Z4831 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,(R (R Z5777 u114 114) u124 124),Z1461,Z1461⟩,⟨(R u127 Z2435 127),Z6983,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3923 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z998 84),(R Z5209 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1714,Z6358,Z1714,Z1714⟩,⟨(R u120 Z2854 120),Z7155,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z461,(R Z4307 u124 124),Z461,Z461⟩,⟨Z1127,(R (R Z5403 u114 114) u115 115),Z1127,Z1127⟩,⟨Z1937,Z6745,Z1937,Z1937⟩,⟨Z3319,Z7355,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z579 108),(R Z4530 u114 114),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1320,(R (R Z5591 u96 96) u100 100),Z1320,Z1320⟩,⟨(R u108 Z2164 108),Z6848,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z4881 u109 109) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1499 u125 125),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2515 57),Z7038,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4012,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5266 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6498,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2947 57),Z7203,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4378,Z485,Z485⟩,⟨(R u71 Z1165 71),(R Z5439 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u104 104),Z6769,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3359,(R Z7439 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z615,(R (R Z4626 u109 109) u114 114),Z615,Z615⟩,⟨Z1352,(R (R Z5611 u96 96) u114 114),Z1352,Z1352⟩,⟨(R Z2214 u44 44),Z6885,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3564,Z7654,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,Z7742,(R u1 Z18 1)⟩,⟨Z680,(R Z4738 u96 96),Z680,Z680⟩,⟨Z1384,(R (R Z5639 u96 96) u114 114),Z1384,Z1384⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6910,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z4979 u96 96) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1612,Z6054,Z1612,Z1612⟩,⟨(R (R Z2740 u54 54) u61 61),Z7074,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4115 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1073,Z5331,Z1073,Z1073⟩,⟨Z1825,(R Z6654 u104 104),Z1825,Z1825⟩,⟨(R u57 Z3033 57),Z7251,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z523,(R (R Z4440 u96 96) u109 109),Z523,Z523⟩,⟨Z1235,(R (R Z5515 u96 96) u114 114),Z1235,Z1235⟩,⟨Z2035,Z6799,Z2035,Z2035⟩,⟨Z3428,Z7504,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7809 u104 104),Z35⟩,⟨Z702,(R Z4794 u115 115),Z702,Z702⟩,⟨Z1404,(R Z5723 u124 124),Z1404,Z1404⟩,⟨(R u126 Z2393 126),Z6938,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z290,Z3859,Z290,Z290⟩,⟨Z928,(R Z5027 u124 124),Z928,Z928⟩,⟨(R u1 Z1675 1),Z6206,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2807 126),Z7128,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4263 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1108,(R Z5367 u114 114),Z1108,Z1108⟩,⟨Z1900,Z6731,Z1900,Z1900⟩,⟨(R u127 Z3256 127),Z7295,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z558,(R (R Z4462 u96 96) u124 124),Z558,Z558⟩,⟨(R u121 Z1279 121),Z5555,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6829,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3469,(R Z7547 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z774,(R (R Z4836 u96 96) u124 124),Z774,Z774⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5794 u109 109) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),Z6994,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3947,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),(R Z5233 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1724,Z6374,Z1724,Z1724⟩,⟨(R u127 Z2865 127),(R Z7166 u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z469,(R Z4319 u96 96),Z469,Z469⟩,⟨(R u7 Z1135 7),(R Z5418 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6750,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3325,(R Z7372 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z583,(R Z4548 u124 124),Z583,Z583⟩,⟨Z1331,(R (R (R Z5596 u96 96) u100 100) u124 124),Z1331,Z1331⟩,⟨(R u108 Z2175 108),Z6857,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3521,(R Z7607 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,⟨(R (R Z809 u79 79) u96 96),(R (R Z4892 u114 114) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u126 Z1544 126),Z5958,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),Z7044,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4026 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1027,(R (R Z5290 u109 109) u124 124),Z1027,Z1027⟩,⟨Z1770,Z6522,Z1770,Z1770⟩,⟨(R u121 Z2952 121),Z7207,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z489,Z4408,Z489,Z489⟩,⟨(R u71 Z1172 71),(R Z5471 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),(R Z6774 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3376,Z7447,Z3376,Z3376⟩⟩,⟨⟨Z631,(R Z4650 u114 114),Z631,Z631⟩,⟨Z1361,(R (R Z5617 u96 96) u109 109),Z1361,Z1361⟩,⟨(R u108 Z2220 108),Z6889,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3570,(R Z7668 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7749 u104 104),(R u65 Z22 65)⟩,⟨Z684,(R Z4771 u96 96),Z684,Z684⟩,⟨Z1388,(R (R Z5648 u96 96) u124 124),Z1388,Z1388⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z6919,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩⟩,⟨⟨Z265,Z3823,Z265,Z265⟩,⟨Z871,(R (R Z4983 u96 96) u109 109),Z871,Z871⟩,⟨Z1623,Z6130,Z1623,Z1623⟩,⟨Z2749,Z7087,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z398 1),(R Z4204 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1077,(R Z5342 u96 96),Z1077,Z1077⟩,⟨(R (R Z1844 u44 44) u52 52),Z6714,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4444 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u57 Z1245 57),(R Z5522 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2053 u56 56),Z6807,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3439,(R Z7517 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7826 u104 104),(R u1 Z39 1)⟩,⟨(R u7 Z710 7),(R Z4811 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1413,(R Z5736 u124 124),Z1413,Z1413⟩,⟨Z2402,Z6951,Z2402,Z2402⟩⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨(R Z940 u20 20),(R Z5040 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1695 65),Z6306,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z7134,Z2825,Z2825⟩⟩,⟨⟨Z446,Z4272,Z446,Z446⟩,⟨Z1116,(R Z5376 u114 114),Z1116,Z1116⟩,⟨Z1920,Z6736,Z1920,Z1920⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7300,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z4490 u100 100) u114 114),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1302,(R (R Z5575 u114 114) u124 124),Z1302,Z1302⟩,⟨(R Z2131 u109 109),Z6836,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3473,Z7581,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z781,Z4849,Z781,Z781⟩,⟨Z1481,(R Z5812 u124 124),Z1481,Z1481⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z7004 u104 104),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨(R u71 Z319 71),Z3986,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5238 u96 96),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1734,Z6418,Z1734,Z1734⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7191,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z477,(R Z4338 u109 109),Z477,Z477⟩,⟨(R u7 Z1143 7),(R (R Z5431 u96 96) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,Z6754,Z1960,Z1960⟩,⟨Z3337,(R Z7406 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u108 Z588 108),(R Z4583 u124 124),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1339,(R Z5601 u96 96),Z1339,Z1339⟩,⟨Z2202,Z6863,Z2202,Z2202⟩,⟨Z3531,(R Z7624 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3778,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z823 1),(R Z4924 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),Z7054,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4043 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,(R (R Z5305 u115 115) u124 124),Z1041,Z1041⟩,⟨Z1782,(R Z6550 u104 104),Z1782,Z1782⟩,⟨(R u121 Z2957 121),Z7217,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R (R Z4421 u96 96) u100 100),Z493,Z493⟩,⟨(R Z1203 u20 20),(R (R Z5486 u109 109) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,(R Z7456 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4668 u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1366,(R Z5621 u96 96),Z1366,Z1366⟩,⟨(R u108 Z2225 108),Z6893,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3579,Z7696,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R Z7713 u104 104),(R u1 Z7 1)⟩,⟨Z663,(R (R Z4703 u115 115) u124 124),Z663,Z663⟩,⟨Z1373,(R (R Z5628 u96 96) u109 109),Z1373,Z1373⟩,⟨Z2234,Z6900,Z2234,Z2234⟩⟩,⟨⟨(R Z189 u100 100),Z3786,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z843 65),(R Z4950 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1578 u63 63),Z5998,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z7061,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),(R Z4072 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,Z5318,Z1053,Z1053⟩,⟨(R Z1813 u100 100),Z6602,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7231,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,(R Z4428 u96 96),Z503,Z503⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5504 u124 124),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z6787,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3403,(R Z7474 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7760 u104 104),(R u65 Z28 65)⟩,⟨Z692,(R Z4787 u100 100),Z692,Z692⟩,⟨Z1393,(R (R Z5691 u100 100) u124 124),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z6926,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z272,Z3835,Z272,Z272⟩,⟨(R u84 Z891 84),(R (R Z4989 u96 96) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,Z6174,Z1659,Z1659⟩,⟨Z2764,(R Z7102 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),(R Z4232 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5347 u96 96) u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1885,Z6719,Z1885,Z1885⟩,⟨(R u126 Z3206 126),Z7272,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,(R (R Z4450 u96 96) u115 115),Z547,Z547⟩,⟨(R u121 Z1265 121),(R (R Z5527 u100 100) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6813 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,(R Z7526 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z720 7),(R Z4828 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1434 84),(R (R Z5766 u109 109) u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2426 u63 63),(R Z6966 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3895,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z948 84),(R Z5195 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),Z6326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7147 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z457,(R Z4282 u109 109),Z457,Z457⟩,⟨Z1124,(R Z5388 u124 124),Z1124,Z1124⟩,⟨Z1925,Z6741,Z1925,Z1925⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7346,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4514,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5588 u96 96) u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6843 u104 104),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3500,(R Z7592 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z797,(R Z4862 u114 114),Z797,Z797⟩,⟨(R Z1496 u125 125),(R (R Z5841 u114 114) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2507,(R Z7028 u104 104),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5243 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6466,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2941 57),Z7196,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z482,(R Z4370 u96 96),Z482,Z482⟩,⟨(R u71 Z1158 71),(R Z5436 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1973 u104 104),(R Z6759 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3353,Z7428,Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4614 u124 124),Z599,Z599⟩,⟨Z1346,(R Z5608 u96 96),Z1346,Z1346⟩,⟨(R Z2210 u44 44),(R Z6875 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3548,Z7646,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,Z7735,(R u1 Z15 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R Z4716 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1378,(R Z5634 u96 96),Z1378,Z1378⟩,⟨(R u108 Z2272 108),Z6906,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z851 65),Z4968,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1597 127),Z6018,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2637 u52 52),Z7071,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4086,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1067,(R Z5322 u115 115),Z1067,Z1067⟩,⟨(R Z1817 u115 115),Z6630,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z3021 57),Z7248,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,(R Z4434 u96 96),Z518,Z518⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5512 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2023 71),Z6795,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3424,Z7493,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7798 u104 104),(R u65 Z32 65)⟩,⟨Z699,(R Z4791 u109 109),Z699,Z699⟩,⟨Z1398,Z5710,Z1398,Z1398⟩,⟨(R u126 Z2388 126),Z6935,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z287,Z3841,Z287,Z287⟩,⟨(R u84 Z904 84),(R Z5013 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1669 1),Z6194,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2770 u125 125),Z7122,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4248 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1104,(R Z5356 u100 100),Z1104,Z1104⟩,⟨Z1895,Z6724,Z1895,Z1895⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7282,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z552,(R Z4455 u96 96),Z552,Z552⟩,⟨(R u121 Z1274 121),(R Z5536 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3454,(R Z7541 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z758,(R (R Z4832 u96 96) u114 114),Z758,Z758⟩,⟨Z1464,(R (R Z5781 u115 115) u124 124),Z1464,Z1464⟩,⟨(R u127 Z2444 127),(R Z6987 u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3927 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z999 84),(R Z5216 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1715,Z6362,Z1715,Z1715⟩,⟨(R u120 Z2855 120),(R Z7158 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z462,(R Z4308 u124 124),Z462,Z462⟩,⟨Z1128,(R (R Z5406 u114 114) u124 124),Z1128,Z1128⟩,⟨(R (R Z1945 u46 46) u54 54),Z6747,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3321,Z7356,Z3321,Z3321⟩⟩,⟨⟨Z580,(R Z4545 u124 124),Z580,Z580⟩,⟨Z1322,(R (R (R Z5592 u96 96) u100 100) u114 114),Z1322,Z1322⟩,⟨(R u108 Z2166 108),Z6849,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z806 u79 79),(R Z4883 u114 114),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u126 Z1533 126),(R (R Z5858 u114 114) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2516 57),Z7041,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5275 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,Z4386,Z486,Z486⟩,⟨(R u71 Z1167 71),(R (R Z5441 u96 96) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6771,Z1977,Z1977⟩,⟨Z3372,Z7444,Z3372,Z3372⟩⟩,⟨⟨Z620,(R (R Z4642 u109 109) u124 124),Z620,Z620⟩,⟨Z1355,(R (R Z5612 u96 96) u115 115),Z1355,Z1355⟩,⟨(R u108 Z2216 108),Z6886,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3566,Z7660,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7743 u104 104),(R u65 Z19 65)⟩,⟨Z681,(R Z4745 u114 114),Z681,Z681⟩,⟨Z1385,(R (R (R Z5641 u96 96) u114 114) u124 124),Z1385,Z1385⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6911,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3808,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z859,(R Z4980 u96 96),Z859,Z859⟩,⟨Z1614,Z6070,Z1614,Z1614⟩,⟨(R (R Z2741 u54 54) u61 61),Z7075,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4116 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1074,(R Z5338 u124 124),Z1074,Z1074⟩,⟨Z1831,(R Z6678 u104 104),Z1831,Z1831⟩,⟨(R u57 Z3034 57),(R Z7252 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z529,(R Z4441 u96 96),Z529,Z529⟩,⟨(R u57 Z1239 57),(R (R Z5516 u96 96) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R Z6801 u104 104),Z2041,Z2041⟩,⟨Z3430,Z7505,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7818 u104 104),(R u1 Z36 1)⟩,⟨Z703,(R Z4797 u124 124),Z703,Z703⟩,⟨Z1406,(R (R Z5726 u109 109) u114 114),Z1406,Z1406⟩,⟨(R u126 Z2394 126),Z6939,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z932,(R (R Z5034 u109 109) u124 124),Z932,Z932⟩,⟨(R u65 Z1689 65),(R Z6214 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7129,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z436,(R Z4264 u96 96),Z436,Z436⟩,⟨Z1110,(R Z5371 u124 124),Z1110,Z1110⟩,⟨Z1903,Z6732,Z1903,Z1903⟩,⟨(R u127 Z3257 127),Z7296,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z560,(R (R Z4463 u96 96) u124 124),Z560,Z560⟩,⟨(R u121 Z1280 121),(R Z5557 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6831,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3470,Z7568,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z777,(R (R Z4841 u100 100) u109 109),Z777,Z777⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5800 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z6995,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z316 7),Z3974,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5235 u96 96) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1725,(R Z6382 u104 104),Z1725,Z1725⟩,⟨(R u127 Z2866 127),Z7173,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z470,(R Z4320 u96 96),Z470,Z470⟩,⟨(R u7 Z1137 7),Z5420,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z6751,Z1956,Z1956⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩,⟨⟨Z584,Z4562,Z584,Z584⟩,⟨Z1336,(R Z5598 u96 96),Z1336,Z1336⟩,⟨(R u108 Z2177 108),(R Z6858 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3524,Z7612,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨Z811,(R Z4894 u115 115),Z811,Z811⟩,⟨(R u126 Z1545 126),Z5962,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7045,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4030 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1030,(R Z5296 u124 124),Z1030,Z1030⟩,⟨Z1771,Z6534,Z1771,Z1771⟩,⟨(R u121 Z2953 121),Z7208,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z490,(R Z4414 u124 124),Z490,Z490⟩,⟨(R u71 Z1174 71),Z5474,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z6776,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3378,(R Z7448 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4654 u115 115),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1362,(R Z5618 u96 96),Z1362,Z1362⟩,⟨(R u108 Z2222 108),Z6890,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3572,Z7690,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7751,(R u65 Z23 65)⟩,⟨Z686,(R Z4782 u124 124),Z686,Z686⟩,⟨Z1389,(R (R Z5661 u100 100) u124 124),Z1389,Z1389⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z6920,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩⟩,⟨⟨Z267,Z3824,Z267,Z267⟩,⟨Z882,(R Z4984 u96 96),Z882,Z882⟩,⟨(R u64 Z1624 64),Z6134,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2755,(R Z7090 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z401 1),Z4216,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1079,(R Z5343 u96 96),Z1079,Z1079⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,⟨(R u64 Z3078 64),Z7259,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z543,(R (R Z4445 u96 96) u114 114),Z543,Z543⟩,⟨(R u57 Z1248 57),(R Z5523 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2054 u56 56),Z6808,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3441,Z7522,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z7834 u104 104),(R u1 Z40 1)⟩,⟨(R u7 Z713 7),(R Z4813 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1415 u20 20),(R (R Z5741 u114 114) u124 124),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2405,Z6952,Z2405,Z2405⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨(R Z941 u20 20),(R (R Z5045 u114 114) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1698 65),Z6310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2837,Z7136,Z2837,Z2837⟩⟩,⟨⟨Z450,Z4274,Z450,Z450⟩,⟨Z1118,(R Z5377 u115 115),Z1118,Z1118⟩,⟨(R Z1921 u109 109),Z6737,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7322,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z571 u44 44),(R (R Z4505 u100 100) u124 124),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5577 u115 115),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6839,Z2136,Z2136⟩,⟨Z3475,Z7588,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z782,Z4850,Z782,Z782⟩,⟨Z1484,(R (R Z5821 u109 109) u124 124),Z1484,Z1484⟩,⟨(R u108 Z2481 108),Z7009,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1007 84),(R (R Z5239 u96 96) u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1743,Z6422,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7192,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z478,Z4342,Z478,Z478⟩,⟨(R u7 Z1145 7),(R Z5432 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,Z6755,Z1968,Z1968⟩,⟨Z3339,Z7413,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z590 108),(R Z4584 u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1340,(R (R Z5602 u96 96) u114 114),Z1340,Z1340⟩,⟨Z2204,(R Z6864 u104 104),Z2204,Z2204⟩,⟨Z3534,Z7633,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3780,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u1 Z825 1),(R Z4935 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1554,Z5982,Z1554,Z1554⟩,⟨(R (R Z2585 u54 54) u58 58),Z7055,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4044 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R Z5308 u124 124),Z1044,Z1044⟩,⟨Z1787,Z6558,Z1787,Z1787⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,(R (R Z4422 u96 96) u100 100),Z496,Z496⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5492 u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z6783,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,Z7461,Z3385,Z3385⟩⟩,⟨⟨Z652,(R (R Z4686 u114 114) u124 124),Z652,Z652⟩,⟨Z1368,(R (R Z5623 u96 96) u124 124),Z1368,Z1368⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,⟨Z3583,Z7698,Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41829 ok41829)
