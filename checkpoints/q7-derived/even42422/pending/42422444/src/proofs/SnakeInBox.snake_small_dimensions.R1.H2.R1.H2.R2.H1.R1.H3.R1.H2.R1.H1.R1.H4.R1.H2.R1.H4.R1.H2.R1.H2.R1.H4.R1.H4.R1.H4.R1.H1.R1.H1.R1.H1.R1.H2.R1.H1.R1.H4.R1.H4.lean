import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27007 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1144039658134208552) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11745452199) (lf 9371972922318135263308) (lf 11745452199) (lf 11745452199)) (node (lf 6241869901) (lf 7305703374689027883040) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 270345) (lf 1035922480349102124) (lf 270345) (lf 270345)) (node (lf 140200686117023) (lf 983136) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074085041038983332) (lf 1044946176573243466) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391851)) (node (node (lf 15944730714125) (lf 1053968763756265524) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893165251) (lf 5682263782215928414216) (lf 13893165251) (lf 13893165251)) (lf 7315693613) (lf 10469310492)) (node (node (lf 1026915284114751620) (lf 9371864829330008408128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 7305604284502109274124) (lf 13893198023) (lf 13893198023)) (lf 2023607) (lf 139648446742556))) (node (node (node (lf 1409392645) (lf 94566053478444) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 1144034160575987796) (lf 12282388643) (lf 12282388643)) (node (lf 17114587355) (lf 8560036937906308562980) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 100063611633716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 17046683768) (lf 106115691389105) (lf 106115691389105)) (lf 131407143526599) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 1053942375476953142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1486237360156401730) (lf 7231844327605877866504) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 140203773452495) (lf 85768349843484)) (node (node (lf 57727112241189) (lf 12885884992) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704933443) (lf 7453340366678639755276) (lf 5704933443) (lf 5704933443)) (lf 2007277) (lf 5637570600))) (node (node (node (lf 1368199) (lf 864785694508711980) (lf 1368199) (lf 1368199)) (node (lf 100617327796375) (lf 128650914381908) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778806307) (lf 891813892429758502) (lf 6778806307) (lf 6778806307)) (lf 3195211)) (node (node (lf 10805764245) (lf 139646433034292) (lf 10805764245) (lf 10805764245)) (node (lf 1597507) (lf 1044925281758674980) (lf 1597507) (lf 1597507)) (lf 57731139051561) (lf 9060483112)) (node (node (lf 106113677910173) (lf 1053942375477051446) (lf 106113677910173) (lf 106113677910173)) (node (lf 8634058124478159274122) (lf 8781397851398063046664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091) (lf 864776898415689756)) (node (node (lf 11611234467) (lf 8053850184) (lf 11611234467) (lf 11611234467)) (node (lf 12544308438262509764628) (lf 936849887495585812) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 140204310388959) (lf 105559559241768))) (node (node (node (lf 918820095354028164) (lf 981879283209945132) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103366039781530) (lf 128657491050586) (lf 103366039781530) (lf 103366039781530)) (node (lf 59930162274341) (lf 909828291610361904) (lf 59930162274341) (lf 59930162274341)) (lf 3473755)) (node (node (lf 1319049) (lf 139646433132596) (lf 1319049) (lf 1319049)) (node (lf 55531042021443) (lf 1103509465611436106) (lf 55531042021443) (lf 55531042021443)) (lf 109412288167125515646877738) (lf 1026932874555457612)) (node (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (node (lf 130305886871693) (lf 7674728314962298044424) (lf 130305886871693) (lf 130305886871693)) (lf 958565) (lf 1026906483659014172)) (node (node (lf 11068532857727317475340) (lf 112158239785036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584825608357357961290) (lf 7453223280784909303834) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3416479) (lf 126450682986536)))) (node (node (node (node (lf 1335429) (lf 128650914381864) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 128656551526476) (lf 16040452263) (lf 16040452263)) (node (lf 6510321693) (lf 891813892027105312) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 663585) (lf 11543707692) (lf 663585) (lf 663585)) (node (lf 17114325167) (lf 128658162139236) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1071984267011932264) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 128650914381876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453701) (lf 7305577260705321746440) (lf 44535120453701) (lf 44535120453701)) (lf 15906726061) (lf 7527046286976412385308)) (node (node (lf 1324087979945549858) (lf 12885590080) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16040845519) (lf 7305631306099873546252) (lf 16040845519) (lf 16040845519)) (lf 206716307144808) (lf 918828887084204072))) (node (node (node (lf 10000343173) (lf 819749695819005996) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461703204) (lf 786516) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17114587343) (lf 8560081973902582349860) (lf 17114587343) (lf 17114587343)) (lf 3522869)) (node (node (lf 46732801122309) (lf 981890277923356724) (lf 46732801122309) (lf 46732801122309)) (node (lf 141300197744801) (lf 134702523580428) (lf 141300197744801) (lf 141300197744801)) (lf 8781695141208057757862) (lf 3416479)) (node (node (lf 12819112095) (lf 918834385179476022) (lf 12819112095) (lf 12819112095)) (node (lf 120410416455883) (lf 6125057697579801018376) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782) (lf 7527091322972686172188)) (node (node (lf 26940786647049) (lf 13690830920) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 7453178241490100633620) (lf 1728707) (lf 1728707)) (lf 1941693) (lf 128649974415400))) (node (node (node (lf 1155211) (lf 918828888426643500) (lf 1155211) (lf 1155211)) (node (lf 9076653868811560468630) (lf 139646433427540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1071957877524906022) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 12416458903) (lf 1026932871938015284) (lf 12416458903) (lf 12416458903)) (node (lf 13356277955) (lf 1103509463866605616) (lf 13356277955) (lf 13356277955)) (lf 1908966) (lf 94567329103916)) (node (node (lf 1335331) (lf 981884780768084022) (lf 1335331) (lf 1335331)) (node (lf 59928551710789) (lf 7305703361494888349704) (lf 59928551710789) (lf 59928551710789)) (lf 2023669) (lf 10469572636)) (node (node (lf 129204361715875) (lf 1144040757645852744) (lf 129204361715875) (lf 129204361715875)) (node (lf 2023647) (lf 7453205264187376533526) (lf 2023647) (lf 2023647)) (lf 1153061708850118846) (lf 5637734440))) (node (node (node (lf 1433739) (lf 981879284820557868) (lf 1433739) (lf 1433739)) (node (lf 1548445) (lf 139652607492186) (lf 1548445) (lf 1548445)) (node (lf 107598678076771388835266596) (lf 7674728336952530599984) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375457)) (node (node (lf 1269787) (lf 1053962166686400564) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1044957167595880542) (lf 55531042086981) (lf 55531042086981)) (lf 131407411765419) (lf 15704612970)) (node (node (lf 55528894275619) (lf 128655075131446) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793800333) (lf 7674755336560062316552) (lf 121509793800333) (lf 121509793800333)) (lf 2023543) (lf 8634058096983858167836)) (node (node (lf 130303739125901) (lf 8634058123372137234508) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510733439131) (lf 936849887898239002) (lf 121510733439131) (lf 121510733439131)) (lf 3178761) (lf 139646433132584)))) (node (node (node (node (lf 1597575) (lf 864785690750517292) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 139651667968076) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853197) (lf 7453340377673756033056) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 5570207763) (lf 918834384642424884) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 139653278580836) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 7674755369545411149892) (lf 131407277777123) (lf 131407277777123)) (lf 3252619)) (node (node (lf 121506572230797) (lf 139646433427508) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453641) (lf 828744803935240200) (lf 44535120453641) (lf 44535120453641)) (lf 1067481769849749676) (lf 8633850931400998748188)) (node (node (lf 127005875364007) (lf 119859653066816) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 828753600296828940) (lf 6510223433) (lf 6510223433)) (lf 1007725) (lf 1026915279751708712))) (node (node (node (lf 11074117765) (lf 8633895976193365557292) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 15301640276) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 7453340379872779288612) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 85771907383428) (lf 105561169854516) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695665) (lf 1044916485665652756) (lf 141300197695665) (lf 141300197695665)) (lf 1908841) (lf 3539325)) (node (node (lf 14966579355) (lf 8633995060882726027318) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 8781388844198808289288) (lf 129207314784459) (lf 129207314784459)) (lf 958547) (lf 8412535038512355262492)) (node (node (lf 10920940892388331929636) (lf 688200) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132995625029) (lf 7453205263087864905748) (lf 51132995625029) (lf 51132995625029)) (lf 14093884496544902529118) (lf 100061195714600))) (node (node (node (lf 1155085) (lf 981879282807242796) (lf 1155085) (lf 1155085)) (node (lf 12684976283) (lf 119854821277786) (lf 12684976283) (lf 12684976283)) (node (lf 15772475619) (lf 8781695105466144456742) (lf 15772475619) (lf 15772475619)) (lf 3391829)) (node (node (lf 1515671) (lf 1144026463994478644) (lf 1515671) (lf 1515671)) (node (lf 13624729795) (lf 114361558327376) (lf 13624729795) (lf 13624729795)) (lf 61030211084331) (lf 128652189450292)) (node (node (lf 2886000675) (lf 981884782378696758) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947084) (lf 882806691161735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023651) (lf 918820092333621276)) (node (node (lf 1417261) (lf 17046683720) (lf 1417261) (lf 1417261)) (node (lf 14967005335) (lf 7453250300183650320406) (lf 14967005335) (lf 14967005335)) (lf 17249067201) (lf 112156629106728))) (node (node (node (lf 1433759) (lf 11543511084) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 125352379449440) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 891820490707484740) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 120407060603027) (lf 125351037239348) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 5682227753418909384712) (lf 125907840311429) (lf 125907840311429)) (lf 1071986469458493610) (lf 85765396955164)) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707800064226900869260) (lf 5903624713299868942348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523800679) (lf 85769960816668)) (node (node (lf 8707709976289488486564) (lf 1026932871938179148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410684874907) (lf 7674755346455666966554) (lf 120410684874907) (lf 120410684874907)) (lf 3227927) (lf 1144034160575987752)))) (node (node (node (node (lf 1597587) (lf 94564442865708) (lf 1597587) (lf 1597587)) (node (lf 12886352044) (lf 1035947767908483156) (lf 12886352044) (lf 12886352044)) (node (lf 1826911) (lf 7674737335355692335136) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 14161191059) (lf 1026920777309929524) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047604256) (lf 139653412798566) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 8560289163674697580624) (lf 131407277777095) (lf 131407277777095)) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 864791192066850870) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 5903651732698609958920) (lf 57729259970569) (lf 57729259970569)) (lf 131407411994831) (lf 85766739230748)) (node (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712334) (lf 891813890684928012) (lf 1712334) (lf 1712334)) (lf 2105589) (lf 1144008871808172072))) (node (node (node (lf 13221798021) (lf 864785692092792876) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091751) (lf 15435874388) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 828755801064947750) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 1237139) (lf 6443040820) (lf 1237139) (lf 1237139)) (node (lf 9445602264933595545760) (lf 1103492970118201376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66527500754985) (lf 3441023)) (node (node (lf 4362346525) (lf 981884780365381686) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 7305658325498614562824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974899) (lf 7527136358968959959068)) (node (node (lf 1342130966025822242) (lf 1053962166686400584) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12544308438262509879364) (lf 8781397857995132813332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304358953199) (lf 12214255656))) (node (node (node (lf 112710479093893) (lf 1053936877918912556) (lf 112710479093893) (lf 112710479093893)) (node (lf 12013887643) (lf 125358956118106) (lf 12013887643) (lf 12013887643)) (node (lf 15772442787) (lf 7453340383171314171946) (lf 15772442787) (lf 15772442787)) (lf 3539285)) (node (node (lf 12416360585) (lf 126450682986548) (lf 12416360585) (lf 12416360585)) (node (lf 15235375299) (lf 1103496271069052996) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 128651921014856)) (node (node (lf 15235063971) (lf 12214599734) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 999900281473581064) (lf 114912724082829) (lf 114912724082829)) (lf 1859763) (lf 918820093944234012)) (node (node (lf 59926672416805) (lf 1026932871938080844) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133398278219) (lf 7231844337501482516506) (lf 51133398278219) (lf 51133398278219)) (lf 3252619) (lf 1144026463994478632))) (node (node (node (lf 106505) (lf 125355869110316) (lf 106505) (lf 106505)) (node (lf 12953575583) (lf 126451891093600) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229124) (lf 936857586492899398) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506533)) (node (node (lf 8043492070650799079562) (lf 1053967664244621364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125358017388676) (lf 7231754255613330292744) (lf 125358017388676) (lf 125358017388676)) (lf 7315742821) (lf 981870486713860124)) (node (node (lf 94569074278532) (lf 8043699256020504772672) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 7453151215494289850380) (lf 14027448523) (lf 14027448523)) (lf 2089207) (lf 126454307012636)) (node (node (lf 11879702699) (lf 1144026463994642508) (lf 11879702699) (lf 11879702699)) (node (lf 990912328639266970) (lf 828753601639006240) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315) (lf 8053850152))))) (node (node (node (node (node (lf 1106053) (lf 1053968763756265512) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 6241869853) (lf 7453277327278972731424) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 401417) (lf 128654404042796) (lf 401417) (lf 401417)) (node (lf 12819292335) (lf 17046683744) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 999913478834339920) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 18143888187405) (lf 15435874356) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503777987) (lf 5903624711100845686792) (lf 15503777987) (lf 15503777987)) (lf 7315497005) (lf 85769960357916)) (node (node (lf 125355869642884) (lf 981890277923520576) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 1693419988264583272) (lf 94561490010152))) (node (node (node (lf 2483200005) (lf 1144008871808237612) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 125351037239380) (lf 12282388627) (lf 12282388627)) (node (lf 14967070879) (lf 8781397866791225835556) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 1220629) (lf 1144014369366392884) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 134705744666728) (lf 141300197744825) (lf 141300197744825)) (lf 135805726941383) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 12214403126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1486246156249423938) (lf 7305631303900850290696) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 140203773452463) (lf 10469408796)) (node (node (lf 26940786663433) (lf 139650862661696) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 7453160227091591118868) (lf 5704933395) (lf 5704933395)) (lf 2007261) (lf 119852807651368))) (node (node (node (lf 1630343) (lf 11543314476) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925158) (lf 1144042956669141076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 909828290939273254) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 10134659209) (lf 112155823800372) (lf 10134659209) (lf 10134659209)) (node (lf 5033730115) (lf 1103509463195516966) (lf 5033730115) (lf 5033730115)) (lf 66527500509225) (lf 1138728)) (node (node (lf 12953329823) (lf 12214501430) (lf 12953329823) (lf 12953329823)) (node (lf 1679437) (lf 7453250292487068925960) (lf 1679437) (lf 1679437)) (lf 811059) (lf 918820090991411228)) (node (node (lf 129204227498147) (lf 139646433230920) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728711) (lf 7453340371076686266388) (lf 1728711) (lf 1728711)) (lf 140204310388927) (lf 1026926274868150312))) (node (node (node (lf 918828891447050372) (lf 8412697176895033917484) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465551409306) (lf 1053962167626055770) (lf 104465551409306) (lf 104465551409306)) (node (lf 107598678076773038304280644) (lf 936849889374634032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490139)) (node (node (lf 1515681) (lf 119853210615860) (lf 1515681) (lf 1515681)) (node (lf 46734412161093) (lf 1103509466014089296) (lf 46734412161093) (lf 46734412161093)) (lf 109412288176132714901618730) (lf 1053954472319729740)) (node (node (lf 8338730055520019054755) (lf 9371972910223507357750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 8560172030501967134728) (lf 114912724033677) (lf 114912724033677)) (lf 958549) (lf 1053928081825890332)) (node (node (lf 97318390292645) (lf 1144026463994544204) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584825608357357961242) (lf 7453250302382673575962) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3449251) (lf 128649974677544)))) (node (node (node (node (lf 1597573) (lf 983080) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 1053954471044661324) (lf 16040583343) (lf 16040583343)) (node (lf 6241820749) (lf 909828290536620064) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 663601) (lf 139649520484396) (lf 663601) (lf 663601)) (node (lf 17114325151) (lf 1053967665184194660) (lf 17114325151) (lf 17114325151)) (node (lf 61029808136231) (lf 7674755366246876266558) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 10478164982626875768844) (lf 1144042956669141044) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729259987013) (lf 7453151213295266594824) (lf 57729259987013) (lf 57729259987013)) (lf 15906676941) (lf 774704903452196892)) (node (node (lf 1324114368224616482) (lf 105561170018368) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1712209) (lf 7453205258689818394636) (lf 1712209) (lf 1712209)) (lf 1040507) (lf 94563637493800))) (node (node (node (lf 11074084997) (lf 8043600165833586163756) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460461703188) (lf 8053850196) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 17114587295) (lf 8781442902787499622436) (lf 17114587295) (lf 17114587295)) (lf 3359031)) (node (node (lf 10182836931262867980292) (lf 105559559241780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557171377) (lf 1103509461450686476) (lf 106115557171377) (lf 106115557171377)) (lf 9076843046387410583718) (lf 3441021)) (node (node (lf 14966595743) (lf 8043699250522946633782) (lf 14966595743) (lf 14966595743)) (node (lf 129206509478091) (lf 6493992579054663139336) (lf 129206509478091) (lf 129206509478091)) (lf 1144045712696787118) (lf 819740899725983772)) (node (node (lf 57727649128485) (lf 6443139144) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728659) (lf 7674539170375017906196) (lf 1728659) (lf 1728659)) (lf 1810621) (lf 426024))) (node (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 1026940568519573594) (lf 12953526455) (lf 12953526455)) (node (lf 15772459235) (lf 7305793449980110340134) (lf 15772459235) (lf 15772459235)) (lf 3490125)) (node (node (lf 1319063) (lf 1053954470104891444) (lf 1319063) (lf 1319063)) (node (lf 13624713411) (lf 134702926594110) (lf 13624713411) (lf 13624713411)) (lf 1908964) (lf 9060286516)) (node (node (lf 2617548835) (lf 8412697182392592056374) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162629) (lf 7674638242969750470664) (lf 59928820162629) (lf 59928820162629)) (lf 2007267) (lf 85769960620060)) (node (node (lf 15772016811) (lf 15704342600) (lf 15772016811) (lf 15772016811)) (node (lf 2023623) (lf 7674566193072293806102) (lf 2023623) (lf 2023623)) (lf 1153061708849987774) (lf 589864))) (node (node (node (lf 1695883) (lf 9371927868729675431980) (lf 1695883) (lf 1695883)) (node (lf 12953559213) (lf 1144034160576233562) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304034852) (lf 7674737344151785357360) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408225)) (node (node (lf 155033018785810) (lf 14630469684) (lf 155033018785810) (lf 155033018785810)) (node (lf 46734412128261) (lf 1103512766159634536) (lf 46734412128261) (lf 46734412128261)) (lf 129207851638955) (lf 1144042957541720170)) (node (node (lf 29140078370853) (lf 1053942376416755766) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 8560226073697495678984) (lf 130305886822541) (lf 130305886822541)) (lf 8523817079) (lf 119857237147676)) (node (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245066955) (lf 7453340374375221149722) (lf 122610245066955) (lf 122610245066955)) (lf 3227913) (lf 119853210615848)))) (node (node (node (node (lf 1335435) (lf 918828887084269612) (lf 1335435) (lf 1335435)) (node (lf 105564995961004) (lf 1144026463994839116) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853149) (lf 7305793446681575456800) (lf 14832853149) (lf 14832853149)) (lf 3260715)) (node (node (lf 1812127763) (lf 100061195714612) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 1144039658134372452) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 8560226106682844512324) (lf 128108608643271) (lf 128108608643271)) (lf 3375481)) (node (node (lf 88521223348365) (lf 7527136373262611120182) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259986953) (lf 7231799291609604079624) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 94568469331996)) (node (node (lf 819750800901554310) (lf 12885688384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027440332) (lf 7453250294686092181516) (lf 14027440332) (lf 14027440332)) (lf 1007709) (lf 1053936877918584872))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 125352379449428) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457348688) (lf 8560145024297365651492) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440961)) (node (node (lf 152835740327954) (lf 112155286896692) (lf 152835740327954) (lf 152835740327954)) (node (lf 141300197630113) (lf 1103492969715548186) (lf 141300197630113) (lf 141300197630113)) (lf 66527500755045) (lf 3359103)) (node (node (lf 14966841503) (lf 112162400469046) (lf 14966841503) (lf 14966841503)) (node (lf 129206509461699) (lf 6494001586253917896712) (lf 129206509461699) (lf 129206509461699)) (lf 1007735) (lf 100066027552796)) (node (node (lf 10920940892388331913224) (lf 8053751880) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51132995624981) (lf 7674566191972782178324) (lf 51132995624981) (lf 51132995624981)) (lf 14093884496544902529086) (lf 1026920777309929512))) (node (node (node (lf 5167751181) (lf 94564443127852) (lf 5167751181) (lf 5167751181)) (node (lf 12819259563) (lf 1144034160576036954) (lf 12819259563) (lf 12819259563)) (node (lf 15504007363) (lf 7453277332776530870314) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 10805747849) (lf 119852807913524) (lf 10805747849) (lf 10805747849)) (node (lf 14161600707) (lf 134705745166440) (lf 14161600707) (lf 14161600707)) (lf 59930565173323) (lf 1138740)) (node (node (lf 11208532131) (lf 9371927874227233570870) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 891813890416492552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023635) (lf 8412634117704157593628)) (node (node (lf 26941055131685) (lf 139646433427528) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966907031) (lf 7453277321781414592534) (lf 14966907031) (lf 14966907031)) (lf 17249059008) (lf 1026932871938015272))) (node (node (node (lf 1695903) (lf 94566053838892) (lf 1695903) (lf 1695903)) (node (lf 69823350956087) (lf 1144039658134208608) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307766132901) (lf 936856486981271620) (lf 130307766132901) (lf 130307766132901)) (lf 3391845)) (node (node (lf 14698127515) (lf 786484) (lf 14698127515) (lf 14698127515)) (node (lf 125358017388738) (lf 5903588682303826657288) (lf 125358017388738) (lf 125358017388738)) (lf 1062978719843958954) (lf 819740897712603164)) (node (node (lf 55528894275589) (lf 1144014369366933558) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854109071898132620) (lf 6493920523659648335884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800631) (lf 1144000075715575836)) (node (node (lf 8707709976289488486540) (lf 1053954470105055308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999920078253867210) (lf 7305649331493499338784) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079) (lf 125351037239336)))) (node (node (node (node (lf 1597603) (lf 1026915279751774252) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 1053962166686400596) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 7674755349754201849888) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 10403111059) (lf 1035927976698888244) (lf 10403111059) (lf 10403111059)) (node (lf 175926222913568) (lf 15704457322) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 8781695128555888640080) (lf 131407277777063) (lf 131407277777063)) (lf 3473785)) (node (node (lf 8117288054694580748428) (lf 918834384642572342) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874249) (lf 7453178234893030866952) (lf 57729796874249) (lf 57729796874249)) (lf 131407411994799) (lf 918820090991247388)) (node (node (lf 8486322024707295297670) (lf 9371972915721065496640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712332) (lf 909828289194442764) (lf 1712332) (lf 1712332)) (lf 2105581) (lf 100059182432296))) (node (node (node (lf 7231862348606289805445) (lf 864785692898099244) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015777091735) (lf 126451891093588) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 12282224791) (lf 125351037042740) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933595480224) (lf 1103509462792863776) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 57731273269289) (lf 3506559)) (node (node (lf 53330676293661) (lf 100062001266742) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634004080183119200394) (lf 7453232278088559411208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007715) (lf 864776895999770652)) (node (node (lf 163834346430498) (lf 14630469704) (lf 163834346430498) (lf 163834346430498)) (node (lf 12544308438262509879316) (lf 7453277320681902964756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304358887647) (lf 100063611633704))) (node (node (node (lf 112711552835717) (lf 11543412780) (lf 112711552835717) (lf 112711552835717)) (node (lf 104466222563498) (lf 9371972930014716657754) (lf 104466222563498) (lf 104466222563498)) (node (lf 1876069) (lf 7674755355251759988778) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 1220745) (lf 128649974677556) (lf 1220745) (lf 1220745)) (node (lf 8338874188302428700867) (lf 1103509465208782916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 58830516477995) (lf 1105992)) (node (node (lf 11476983971) (lf 100063611977782) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 1044936277747367944) (lf 121509793849541) (lf 121509793849541)) (lf 1728691) (lf 9371864809538799108124)) (node (node (lf 59926672416781) (lf 1035940071327039564) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133398212635) (lf 7305631313796454940698) (lf 51133398212635) (lf 51133398212635)) (lf 3260675) (lf 119852807913512))) (node (node (node (lf 270349) (lf 1026915281094344748) (lf 270349) (lf 270349)) (node (lf 17114341567) (lf 15704342624) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 1044943977549987910) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539301)) (node (node (lf 1286173) (lf 15301640244) (lf 1286173) (lf 1286173)) (node (lf 56629748359235) (lf 7305541231908302716936) (lf 56629748359235) (lf 56629748359235)) (lf 7315742797) (lf 85768349745180)) (node (node (lf 125355869642914) (lf 918839883542921280) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (lf 17114783927) (lf 128653330300956)) (node (node (lf 11879702695) (lf 8634103159368411021388) (lf 11879702695) (lf 11879702695)) (node (lf 1810525) (lf 7305658338692754096160) (lf 1810525) (lf 1810525)) (lf 3277083) (lf 1053967664244621352))))) (node (node (node (node (node (lf 1138821) (lf 15435874344) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1035940072535146572) (lf 16040452267) (lf 16040452267)) (node (lf 6510321749) (lf 7674638256163890004000) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 663561) (lf 1053936878858616876) (lf 663561) (lf 663561)) (node (lf 12819292319) (lf 139646433427552) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616135) (lf 1044949475108126800) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 10478164982626875818004) (lf 126451891093556) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15503843527) (lf 6272559592575707807752) (lf 15503843527) (lf 15503843527)) (lf 15906726117) (lf 774704901304713244)) (node (node (lf 1368103) (lf 1035933474257272896) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 7674539165976971395084) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583272) (lf 819749693805658152))) (node (node (node (lf 4630814725) (lf 819749695013699628) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 126450683084884) (lf 1466531) (lf 1466531)) (node (lf 140202699612367) (lf 7453250307880231714852) (lf 140202699612367) (lf 140202699612367)) (lf 3473717)) (node (node (lf 46732801122323) (lf 918839882200645684) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691323553) (lf 134702523547656) (lf 106115691323553) (lf 106115691323553)) (lf 9076870068535266394310) (lf 3375485)) (node (node (lf 10805829787) (lf 100063611781174) (lf 10805829787) (lf 10805829787)) (node (lf 1486246157188948034) (lf 7453205256490795139080) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 1144045712696983758) (lf 1144000075715215388)) (node (node (lf 57727649128487) (lf 112155823800392) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470404363979179180050) (lf 7231817312605183361044) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2007229) (lf 6442876968))) (node (node (node (lf 1188989886728839172) (lf 94566053642284) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076653869361651925142) (lf 983124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181459523) (lf 936849888703545382) (lf 7181459523) (lf 7181459523)) (lf 3375437)) (node (node (lf 12416376981) (lf 981896874993221684) (lf 12416376981) (lf 12416376981)) (node (lf 5570601027) (lf 1103492970789290026) (lf 5570601027) (lf 5570601027)) (lf 15638249700) (lf 1053936879865249836)) (node (node (lf 12953329821) (lf 100063611879478) (lf 12953329821) (lf 12953329821)) (node (lf 44535388921925) (lf 828759097586614280) (lf 44535388921925) (lf 44535388921925)) (lf 679987) (lf 85768350007324)) (node (node (lf 15772000427) (lf 15301640264) (lf 15772000427) (lf 15772000427)) (node (lf 1728663) (lf 7674737328758622568468) (lf 1728663) (lf 1728663)) (lf 140203773386943) (lf 12885426216))) (node (node (node (lf 7527046286980775231620) (lf 8634058105779951190060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1581245) (lf 9371999951612480929882) (lf 1581245) (lf 1581245)) (node (lf 107598678076773038304280612) (lf 1044936280431722544) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244383)) (node (node (lf 1515657) (lf 1026940568519524404) (lf 1515657) (lf 1515657)) (node (lf 55530505183301) (lf 1044949471014486096) (lf 55530505183301) (lf 55530505183301)) (lf 131407546245347) (lf 128652189450324)) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 7674737322161552801800) (lf 121510062301325) (lf 121510062301325)) (lf 958517) (lf 10469670940)) (node (node (lf 97318390292621) (lf 981896875395989580) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584825608357357895706) (lf 7453277323980437848090) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795) (lf 688168)))) (node (node (node (node (lf 1138823) (lf 17046683688) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 9371999943915899535436) (lf 1450033) (lf 1450033)) (node (lf 6241820701) (lf 936849888300892192) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 1543675923) (lf 1144008871808794668) (lf 1543675923) (lf 1543675923)) (node (lf 140200551833775) (lf 9371999957110039068772) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798918) (lf 7674737355146901635140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391859)) (node (node (lf 86322065875085) (lf 983092) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 7674512142180183867400) (lf 40136939708425) (lf 40136939708425)) (lf 15906676909) (lf 8043555121041219354652)) (node (node (lf 100617059360931) (lf 1144019866924777536) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750395977) (lf 7674566187574735667212) (lf 53331750395977) (lf 53331750395977)) (lf 1007723) (lf 981879282806915112))) (node (node (node (lf 13221568645) (lf 819749696624312364) (lf 13221568645) (lf 13221568645)) (node (lf 11363716796102272647188) (lf 139646433230932) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1144036915530023070) (lf 909828290805055524) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3350935)) (node (node (lf 10537312403) (lf 1026926274868150324) (lf 10537312403) (lf 10537312403)) (node (lf 106115557105825) (lf 101165002874900) (lf 106115557105825) (lf 106115557105825)) (lf 9076870068535266164902) (lf 3473789)) (node (node (lf 10671579287) (lf 918834385984782390) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 828752500516749320) (lf 120410282221763) (lf 120410282221763)) (lf 1144045712428351662) (lf 8043600157037493141532)) (node (node (lf 57727112224777) (lf 126450682986568) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569923) (lf 7231844334202947633172) (lf 14698569923) (lf 14698569923)) (lf 1153055660864929980) (lf 8053489704))) (node (node (node (lf 1400971) (lf 918828890037256236) (lf 1400971) (lf 1400971)) (node (lf 12886417590) (lf 1053962166686449754) (lf 12886417590) (lf 12886417590)) (node (lf 15369789635) (lf 7674728331454972461094) (lf 15369789635) (lf 15369789635)) (lf 3277139)) (node (node (lf 12416376969) (lf 13690830900) (lf 12416376969) (lf 12416376969)) (node (lf 14161584323) (lf 134703731900490) (lf 14161584323) (lf 14161584323)) (lf 1925227) (lf 119855827861556)) (node (node (lf 2885984291) (lf 8634058111277509328950) (lf 2885984291) (lf 2885984291)) (node (lf 59928551661581) (lf 8560081958509419560968) (lf 59928551661581) (lf 59928551661581)) (lf 2007251) (lf 918820091528314908)) (node (node (lf 15771984035) (lf 128650914381896) (lf 15771984035) (lf 15771984035)) (node (lf 1630359) (lf 7453223278585886048278) (lf 1630359) (lf 1630359)) (lf 1153061708313116862) (lf 112155823800360))) (node (node (node (lf 1433735) (lf 1026915279752134700) (lf 1433735) (lf 1433735)) (node (lf 12953559197) (lf 1053967664244621408) (lf 12953559197) (lf 12953559197)) (node (lf 128108474425541) (lf 8781695110963702595632) (lf 128108474425541) (lf 128108474425541)) (lf 3440993)) (node (node (lf 10671595675) (lf 119854821228596) (lf 10671595675) (lf 10671595675)) (node (lf 55531042021381) (lf 5460866824533992112136) (lf 55531042021381) (lf 55531042021381)) (lf 1071986469458690250) (lf 1106040)) (node (node (lf 55528357437477) (lf 9371999931821271629878) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898132676) (lf 8560289124092278980616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147495) (lf 1026906483659112476)) (node (node (lf 103915728511117) (lf 981896877006602316) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610245066907) (lf 7453367395972985421850) (lf 122610245066907) (lf 122610245066907)) (lf 3195157) (lf 14630469672)))) (node (node (node (node (lf 1597579) (lf 94563637559340) (lf 1597579) (lf 1597579)) (node (lf 11879694508) (lf 119853210615892) (lf 11879694508) (lf 11879694508)) (node (lf 14832738461) (lf 7674728328156437577760) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 10403094675) (lf 981884780365135924) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 128658296356966) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 8560289157077627813956) (lf 128108608643239) (lf 128108608643239)) (lf 3408249)) (node (node (lf 121506840682637) (lf 8412580088802280210486) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874309) (lf 7453160220494521352200) (lf 57729796874309) (lf 57729796874309)) (lf 69826438324327) (lf 9371720694350722990108)) (node (node (lf 1035923583015338118) (lf 105561170116672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027440332) (lf 7674638245168773726220) (lf 14027440332) (lf 14027440332)) (lf 893021) (lf 11543085096))) (node (node (node (lf 11074183301) (lf 819749698234925100) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578662) (lf 1144039658134208596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457348640) (lf 8560226089090658467876) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506497)) (node (node (lf 18656452626) (lf 5637734452) (lf 18656452626) (lf 18656452626)) (node (lf 7121298999747529801888) (lf 134702523744288) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 57731273498665) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 918834387595395126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129207314800843) (lf 828753600028393480) (lf 129207314800843) (lf 129207314800843)) (lf 974947) (lf 819740902141902876)) (node (node (lf 1400875) (lf 139646433132616) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 7453223277486374420500) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902398014) (lf 1035927976698888232))) (node (node (node (lf 42334217805837) (lf 1026915279752036396) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819259547) (lf 8486529214475047567450) (lf 12819259547) (lf 12819259547)) (node (lf 15504007331) (lf 909828291207708714) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 12416458901) (lf 6443139124) (lf 12416458901) (lf 12416458901)) (node (lf 15235342531) (lf 127555697860712) (lf 15235342531) (lf 15235342531)) (lf 61030076801099) (lf 100064618512438)) (node (node (lf 11476967587) (lf 1026920777310273590) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114897932) (lf 909828288926007304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023603) (lf 8633995046589074866204)) (node (node (lf 24741897609229) (lf 981896874993287244) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568218308758) (lf 909828289865531414) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195139) (lf 1053954470104891432))) (node (node (node (lf 1695919) (lf 1144008871808598060) (lf 1695919) (lf 1695919)) (node (lf 12953575607) (lf 1053968763756265568) (lf 12953575607) (lf 12953575607)) (node (lf 128108474179749) (lf 1044942878038360132) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 14698143899) (lf 8053850164) (lf 14698143899) (lf 14698143899)) (node (lf 112163408068740) (lf 6493884492663606050824) (lf 112163408068740) (lf 112163408068740)) (lf 1071985919098699946) (lf 918820090991149084)) (node (node (lf 125905692565667) (lf 12885491776) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 828743704692031500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798647) (lf 125354795368476)) (node (node (lf 8707709974640019669132) (lf 13690994764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999920078253867162) (lf 7453223284083444187168) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293463) (lf 128649974775848)))) (node (node (node (node (lf 7158066364012550996100) (lf 1053936877918650412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 14630469716) (lf 3691421747) (lf 3691421747)) (node (lf 192422991355994) (lf 6494001601647080685604) (lf 192422991355994) (lf 192422991355994)) (lf 3522861)) (node (node (lf 12013756563) (lf 1053942375476805684) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 139653681234026) (lf 106115691421881) (lf 106115691421881)) (lf 135805324288199) (lf 3506553)) (node (node (lf 8117414157133615939732) (lf 981884780365283382) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 6493974564656153624584) (lf 1663051) (lf 1663051)) (lf 140203773485263) (lf 85767544537116)) (node (node (lf 26940786663461) (lf 128655746220096) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 936849886958714892) (lf 1728595) (lf 1728595)) (lf 2105565) (lf 105557411659816))) (node (node (node (lf 1122439) (lf 8412580083304722071596) (lf 1122439) (lf 1122439)) (node (lf 135802505339063) (lf 1144040757645852756) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181475939) (lf 7453277330577507614758) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 1302679) (lf 589876) (lf 1302679) (lf 1302679)) (node (lf 9445602264933327044768) (lf 134702523777060) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66527500738633) (lf 10470121500)) (node (node (lf 6510092321) (lf 1026920777310175286) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456714) (lf 7674593206973476683784) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007699) (lf 8043645193033766928412)) (node (node (lf 11745468587) (lf 119854821228616) (lf 11745468587) (lf 11745468587)) (node (lf 12544308434414017740820) (lf 891813891221798932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304358887615) (lf 918839882200645672))) (node (node (node (lf 112711552966797) (lf 94566053740588) (lf 112711552966797) (lf 112711552966797)) (node (lf 104466222563482) (lf 126458467762266) (lf 104466222563482) (lf 104466222563482)) (node (lf 59930430971973) (lf 882806693846089776) (lf 59930430971973) (lf 59930430971973)) (lf 3391835)) (node (node (lf 1515669) (lf 688180) (lf 1515669) (lf 1515669)) (node (lf 1613893) (lf 1044942873944719428) (lf 1613893) (lf 1613893)) (lf 109412288176133265261609034) (lf 1138760)) (node (node (lf 12013854883) (lf 1144014369366736950) (lf 12013854883) (lf 12013854883)) (node (lf 130305886871749) (lf 7453340364479616499720) (lf 130305886871749) (lf 130305886871749)) (lf 1108019663920054450) (lf 981870486714220572)) (node (node (lf 59926403915789) (lf 1053954470104957004) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232909840411) (lf 7453205266386399789082) (lf 52232909840411) (lf 52232909840411)) (lf 3293443) (lf 6443139112))) (node (node (node (lf 401421) (lf 9371972904725949218860) (lf 401421) (lf 401421)) (node (lf 140200686117047) (lf 128650914381920) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003056068993060733092) (lf 1071965575314260038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457383)) (node (node (lf 18143888236565) (lf 125352379449396) (lf 18143888236565) (lf 18143888236565)) (node (lf 179225227747394) (lf 7453115184498247565320) (lf 179225227747394) (lf 179225227747394)) (lf 7315742765) (lf 1026906483658653724)) (node (node (lf 1026915284114751620) (lf 8412634137495366893632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 7453160222693544607756) (lf 14966989007) (lf 14966989007)) (lf 2023655) (lf 9371999917527620468764)) (node (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 6510321755) (lf 7453232291282698944544) (lf 6510321755) (lf 6510321755)) (lf 3391773) (lf 15301640232))))) (node (node (node (node (node (lf 1204357) (lf 15704342568) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 9371981929517390020684) (lf 12819226791) (lf 12819226791)) (node (lf 6510321741) (lf 882806692772347936) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 401441) (lf 9371999926323713490988) (lf 401441) (lf 401441)) (node (lf 17114325175) (lf 126459138850916) (lf 17114325175) (lf 17114325175)) (node (lf 61029942616103) (lf 1044957171689521246) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 10478164982626875817996) (lf 15704342580) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035941177349128326) (lf 828743704423596040) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726093) (lf 6715389547731715719196)) (node (node (lf 56628540153895) (lf 1053947873035190336) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 7231844329804901122060) (lf 16040714439) (lf 16040714439)) (lf 206716307161204) (lf 864785690750451752))) (node (node (node (lf 9463472261) (lf 7527091331768779194412) (lf 9463472261) (lf 9463472261)) (node (lf 1466515) (lf 128649974775892) (lf 1466515) (lf 1466515)) (node (lf 140202699612319) (lf 828759099465662500) (lf 140202699612319) (lf 140202699612319)) (lf 3506485)) (node (node (lf 46732801187861) (lf 105558753935412) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744817) (lf 1103509461182251016) (lf 141300197744817) (lf 141300197744817)) (lf 9076870068535266394278) (lf 3391869)) (node (node (lf 10805829783) (lf 1144014369366540342) (lf 10805829783) (lf 10805829783)) (node (lf 113813212455107) (lf 7674566185375712411656) (lf 113813212455107) (lf 113813212455107)) (lf 1144045712696983726) (lf 819740898920677404)) (node (node (lf 57727112241161) (lf 112156629106760) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794259) (lf 7305604288900155785236) (lf 1794259) (lf 1794259)) (lf 1941725) (lf 125351036878888))) (node (node (node (lf 9195012228) (lf 918828887621337132) (lf 9195012228) (lf 9195012228)) (node (lf 9076626847213796245654) (lf 17046683732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181459491) (lf 1044936279760633894) (lf 7181459491) (lf 7181459491)) (lf 3391821)) (node (node (lf 10805764233) (lf 112156629106740) (lf 10805764233) (lf 10805764233)) (node (lf 5033746499) (lf 1103509463463952426) (lf 5033746499) (lf 5033746499)) (lf 15638249700) (lf 11543863340)) (node (node (lf 105563922088092) (lf 1144014369366638646) (lf 105563922088092) (lf 105563922088092)) (node (lf 59928820162635) (lf 7231916385199915925512) (lf 59928820162635) (lf 59928820162635)) (lf 111830139851395718072385586) (lf 1053928081825792028)) (node (node (lf 11745452195) (lf 15435874376) (lf 11745452195) (lf 11745452195)) (node (lf 1827015) (lf 7453178242589612261398) (lf 1827015) (lf 1827015)) (lf 1153061708850118878) (lf 105561169854504))) (node (node (node (lf 1302667) (lf 119858310889516) (lf 1302667) (lf 1302667)) (node (lf 1548461) (lf 14630715482) (lf 1548461) (lf 1548461)) (node (lf 107598678058756990325784612) (lf 7305793455477668479024) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3318163)) (node (node (lf 828750302433935496) (lf 1035947767908483124) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 55531042054213) (lf 1103509466953613406) (lf 55531042054213) (lf 55531042054213)) (lf 131407411962027) (lf 1053967666459263076)) (node (node (lf 29140078338083) (lf 9371981917422762115126) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306155323533) (lf 8560181037701221892104) (lf 130306155323533) (lf 130306155323533)) (lf 2007269) (lf 981870487116922908)) (node (node (lf 95119232770189) (lf 8412697194487219961932) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584816600607743361050) (lf 909828290133966874) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3383707) (lf 8053751848)))) (node (node (node (node (lf 1335431) (lf 819749693805723692) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 13691191372) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241755165) (lf 1044936279357980704) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 1812111379) (lf 100060390408244) (lf 1812111379) (lf 1812111379)) (node (lf 9371810785588483047582) (lf 15301804132) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 108203214782563847118798886) (lf 8560181070686570725444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 103914386186381) (lf 17046683700) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729796874311) (lf 5903633718300100444168) (lf 57729796874311) (lf 57729796874311)) (lf 15906480301) (lf 774704904257503260)) (node (node (lf 127005875298467) (lf 981890278326222912) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223437) (lf 828752500785184780) (lf 6510223437) (lf 6510223437)) (lf 1007707) (lf 94564442800168))) (node (node (node (lf 10000375941) (lf 8412535047308448284716) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461588500) (lf 1053967664244621396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690051105) (lf 1044936279626416164) (lf 53332690051105) (lf 53332690051105)) (lf 3375425)) (node (node (lf 10537312389) (lf 12885426228) (lf 10537312389) (lf 10537312389)) (node (lf 106115288670369) (lf 1103492969312894996) (lf 106115288670369) (lf 106115288670369)) (lf 9076870067985174806694) (lf 3506557)) (node (node (lf 12819095707) (lf 8412634131997808754742) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 8560027915313891016712) (lf 129206375243971) (lf 129206375243971)) (lf 958563) (lf 819740900531290140)) (node (node (lf 57727649128457) (lf 128649974677576) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569875) (lf 7305631310497920057364) (lf 14698569875) (lf 14698569875)) (lf 2089087) (lf 139646432870440))) (node (node (node (lf 1663115) (lf 9371864818334892130348) (lf 1663115) (lf 1663115)) (node (lf 12685041819) (lf 14630518874) (lf 12685041819) (lf 12685041819)) (node (lf 15369789603) (lf 7674737338654227218470) (lf 15369789603) (lf 15369789603)) (lf 3375445)) (node (node (lf 1237129) (lf 112158239719476) (lf 1237129) (lf 1237129)) (node (lf 15235326147) (lf 134704134553680) (lf 15235326147) (lf 15235326147)) (lf 61030211084363) (lf 128651921014836)) (node (node (lf 6644080675) (lf 119858981978166) (lf 6644080675) (lf 6644080675)) (node (lf 100344827939109294114947140) (lf 8781442887394336833544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007219) (lf 8043699236229295472668)) (node (node (lf 8633859947400709554314) (lf 983112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 2023575) (lf 828753600967917590) (lf 2023575) (lf 2023575)) (lf 1148553160883421374) (lf 981896874993221672))) (node (node (node (lf 1695879) (lf 1053936877919010860) (lf 1695879) (lf 1695879)) (node (lf 12684992669) (lf 15301640288) (lf 12684992669) (lf 12684992669)) (node (lf 128108474425509) (lf 909831590682116158) (lf 128108474425509) (lf 128108474425509)) (lf 3490145)) (node (node (lf 10537361555) (lf 1144034160575987764) (lf 10537361555) (lf 10537361555)) (node (lf 125907840311491) (lf 5534653800828964536328) (lf 125907840311491) (lf 125907840311491)) (lf 1071986469458690218) (lf 1138808)) (node (node (lf 55528894308389) (lf 12214796342) (lf 55528894308389) (lf 55528894308389)) (node (lf 8117504253868195217548) (lf 8781695088973470040072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147447) (lf 10469769244)) (node (node (lf 130304007577741) (lf 9371927886321861476428) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610245001371) (lf 7453376403172240179226) (lf 122610245001371) (lf 122610245001371)) (lf 3211543) (lf 119854821228584)))) (node (node (node (node (lf 1335443) (lf 981879282806980652) (lf 1335443) (lf 1335443)) (node (lf 12886352046) (lf 1026940568519524436) (lf 12886352046) (lf 12886352046)) (node (lf 121510666272924) (lf 7453376406470775062560) (lf 121510666272924) (lf 121510666272924)) (lf 3391789)) (node (node (lf 12013707411) (lf 100062001020980) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 15436021862) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726957799) (lf 8560226107782356140102) (lf 135805726957799) (lf 135805726957799)) (lf 3424633)) (node (node (lf 121506572181645) (lf 105565330604086) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 7674521149379438624776) (lf 44535120437257) (lf 44535120437257)) (lf 140203773485287) (lf 819740897712701468)) (node (node (lf 1035927981061849222) (lf 8634103152771341254720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027440332) (lf 882806691430170636) (lf 14027440332) (lf 14027440332)) (lf 1711434936395595868) (lf 94566053412904))) (node (node (node (lf 13221666949) (lf 9371765739143089799212) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 1053968763756265556) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401323032608) (lf 8781695104366632828964) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522881)) (node (node (lf 12282159251) (lf 119852807815220) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595545776) (lf 1103490771094913056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66527500755017) (lf 3408255)) (node (node (lf 1318945) (lf 9371864823832450269238) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 7231871349203642138632) (lf 129207314768067) (lf 129207314768067)) (lf 974931) (lf 9371765730346996776988)) (node (node (lf 163830185680930) (lf 119853210615880) (lf 163830185680930) (lf 163830185680930)) (node (lf 51132995510293) (lf 828753600833699860) (lf 51132995510293) (lf 51132995510293)) (lf 14093884496544365527102) (lf 1053942375476805672))) (node (node (node (lf 95118293049477) (lf 1035922479140995116) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819194011) (lf 8634103167064992415834) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 1044936280029069354) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 1319061) (lf 125351037141044) (lf 1319061) (lf 1319061)) (node (lf 14161633475) (lf 1103492972131467326) (lf 14161633475) (lf 14161633475)) (lf 61030076801067) (lf 9060384840)) (node (node (lf 12013838499) (lf 1053942375477149750) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 936849886690279432) (lf 114912724082885) (lf 114912724082885)) (lf 1859795) (lf 112160655638556)) (node (node (lf 26941055082509) (lf 112156629172300) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 7674755344256643710998) (lf 1794139) (lf 1794139)) (lf 3227907) (lf 13690830888))) (node (node (node (lf 927837191354269830) (lf 8634103141776224976940) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12953575599) (lf 15435874400) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 909835988728627270) (lf 130307497435301) (lf 130307497435301)) (lf 3457381)) (node (node (lf 14698111123) (lf 139646433230900) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 828739306377019400) (lf 125357547602052) (lf 125357547602052)) (lf 1941613) (lf 85767544438812)) (node (node (lf 125905692565637) (lf 918839882737614912) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898083468) (lf 7305577262904345001996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783975) (lf 9371972895929856196636)) (node (node (lf 8707709976289488437388) (lf 112158239883340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999920078253801626) (lf 8560027928508030550048) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231) (lf 786472)))) (node (node (node (node (lf 1409359877) (lf 11543150636) (lf 1409359877) (lf 1409359877)) (node (lf 1499315) (lf 119854821228628) (lf 1499315) (lf 1499315)) (node (lf 14967070927) (lf 828753601907441700) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 14161240211) (lf 12214255668) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421873) (lf 1144042956669255786) (lf 106115691421873) (lf 106115691421873)) (lf 128108608413863) (lf 3539321)) (node (node (lf 8117414157133615939724) (lf 100062001168438) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58829979623499) (lf 828750301493461000) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485231) (lf 981870486713958428)) (node (node (lf 22542605918217) (lf 1053947873974894656) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 1044936278015803404) (lf 6107603027) (lf 6107603027)) (lf 2105533) (lf 112155286732840))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 15704342612) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806339) (lf 8560081975002093977638) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 1499287) (lf 8053653556) (lf 1499287) (lf 1499287)) (node (lf 9445602263833815416992) (lf 1103509463061299236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 66527500738601) (lf 112159246352424)) (node (node (lf 10805829789) (lf 1035927976699134006) (lf 10805829789) (lf 10805829789)) (node (lf 8634058123378647646346) (lf 8560036922513145774088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1007667) (lf 105563585773596)) (node (node (lf 129204361732267) (lf 786504) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726246480931749908) (lf 909828289731313684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141304358756543) (lf 105558753935400))) (node (node (node (lf 774704907278172292) (lf 1144008871808499756) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 104466222497946) (lf 1035947769116541018) (lf 104466222497946) (lf 104466222497946)) (node (lf 57731139018789) (lf 891813893100847152) (lf 57731139018789) (lf 57731139018789)) (lf 3440987)) (node (node (lf 12416458889) (lf 8053751860) (lf 12416458889) (lf 12416458889)) (node (lf 46734412128323) (lf 1103509465343000646) (lf 46734412128323) (lf 46734412128323)) (lf 109412288176133265261609002) (lf 139647037456456)) (node (node (lf 15235080355) (lf 8634103147273783115830) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 7305793433487435923464) (lf 112713566560397) (lf 112713566560397)) (lf 991349) (lf 85768350105628)) (node (node (lf 11068532859376786292772) (lf 13690896460) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 50033349713947) (lf 7674566195271317061658) (lf 50033349713947) (lf 50033349713947)) (lf 3318163) (lf 125351037141032))) (node (node (node (lf 663565) (lf 126455380754476) (lf 663565) (lf 663565)) (node (lf 140200686117039) (lf 1144042956669141088) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003074083391570215076) (lf 936859785516154954) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359083)) (node (node (lf 18143888236557) (lf 1144039658134208564) (lf 18143888236557) (lf 18143888236557)) (node (lf 179227241013314) (lf 7674476113383164837896) (lf 179227241013314) (lf 179227241013314)) (lf 7315693645) (lf 1053928081825529884)) (node (node (lf 125355399856260) (lf 918839885153534016) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 7231817308207136849932) (lf 16040730831) (lf 16040730831)) (lf 16577781943) (lf 10469965852)) (node (node (lf 16040468655) (lf 1026932873280389196) (lf 16040468655) (lf 16040468655)) (node (lf 6241869909) (lf 7453250305681208459296) (lf 6241869909) (lf 6241869909)) (lf 3440925) (lf 125352379449384))))))
set_option maxRecDepth 524288 in
private def p27007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9e1b380629b23023c05a4d8f8a1207c26c6cd2f17e9362e0718b549ad3141c2d64d1d8b8a082c1474d0b8d5e021c5fe4cad85920bda35ac50903e517662ec81b88d63165c31b8296859f0b3c166855c8d5f038c62146ad841616f414746ab82021a62303c64b0d4d02ce3038ce101651aa606a8d868d4716041244699811e0af22dac58b0b691276021849c8d23010c6b4468f806a05e2345c58b1a391a262c58d0a89c7163427144e18b1a138226fc58d09bd13762c684dc87cb163c1f243e18b1e0f82233c56108cd11a62b08468845b1594116422b8aca08aa117c565045d0ef62b183bc8783158c1e043bf8ac60efa1ddc563077508a62b282288b63162c2d843e78b1e0f9a1f1c58f07c51a1e2c78cac8b13157c2c443b98ac60ee22d9c58b0b6516de2c585b688d7158423544638ac2118a232c56108c919d634c868e8ce31a6433a46478d521a2a31cc6a90c8d185e35486168bfb1aa42fe45d78d22175a31bc6390c6d18a631c86288c3b18e430e46038c72180a337c6710cdd198e33886628caf19c432b464b8ce2192a300c6710c011a1634486848cfb1a2433e46498d12192233bc6890ced151e35a85468cff1ad433f43a58d0e0e922eac6a30ba9165e35885968d4f1abc2cb468b8d4e165a326c6ad0b2d177635585968a8f1a2c2a343a58c9a0e92000c5dd0001176e2ed80008baf175c00045d58baa00026a0c0411a8133ee0268cfa99f3013467c4339809e0ce2032c04900c9018e024806288f7159c23d41938082064a19dc04f06750cfe027833e833701040cd41978082065a0cac041032906660208198839f01340e7430780860c1a030c04900c1017e024805e88f3159c23c44818ace120223ec56708f911fe2b3847e994b012c65240f9809603e26c4c50b0b59361e585810115f9361604780fd01d5360e22b801c9b030d8c1ca461b819231522d5c5d30b59046e344861a8233046c2d581189aff143c0f84b799afe03fc07e8b789aff2e2c0808bb09afb03345f34d7b981603f45df42bd857a03aa6bcc0df18dd17c634885f11a9135de06f8be69a9308cc6a44d7581062d0a15ec2bd037535ce133825e9a8b10b42fdc3a707f10af66a285fa856b0af42cf82b49ae3310c1198bd49adf02340594d6d809604c41be4d6b82de32e21efc1fb04290f6e1ef83db0bcd35a61bd807686fb0df403b4d6783fe085a6b2c63b0c831a8c3204d63809a07e403b433d809e0cf21a0c04f0681358640288070a2a20326afc075042935761c482090a55356e26a85e69ab30e142954d57841614aa6aac2050a55354e03882148d1b1aa434685469aa30b2417a466780e2085a31fc093046603ac6a48d290bf1185633386148c5b18b431f4d4f8062079c6a6c15502f1352e6a1829a9a93024c0594d1f8082347a69ec55f1a79351e107829a9a8b1a1c3094d33809207ac6994d438d2e18ca6a0c1fb032516162c28d3f8b2e1a5435486a68c171a2430545e58bca195a68fc1fb1a3d34f62b585848bb31764308465d8d52197269dcd290c211a5e34c86968ca31aa432845e18bc2165a69cc4b3197134de1bf852a8d671ad43598d109a6b0dfc03b46a1871210b2306c6a10c19181634886048bd71a442f54cbb8aca08a468785848bcf151c2cb8cbb0d1516d62f385b49a6700c402f460f8d46183a698c049004e017a014c027005204820c5c151031534be01580469a5b013c695c37900ed34a634885f09a4701240898d229a4f05bc40f46098d0e17ea2ecc5d90be202d22f9c5f30d0e181a2f6c6a30bd9177e2ef86088d031adc0c1c6a90d0105ee0bd8009030534960a881889a4700bc02f4d218082081c68fc153032534762b585b31a3732a42c14d198016006c0bc4d17805a011a352c5710b66179e35985e702bf1a942cb415d82ba057c2ae45e58bca1a7268ac0bf048d344e2b684b70b0534462b58d069a1f1a54310c6a90c41178e34b85e30c660a52686c20d0529342e2b985b48c571ad43154d0982760a5a683c58b0b69188e31182970bc618ca682c22b19b7165c66d86228b0f157c2c3468f8d1e151a329c6990ca5193e327865b8d6a196a681c5470cbe1a643474d0184ba097c11281ce99ff17fc67ec6990c4533ee0b08205039d33e610081ce99ef141c208833106d933d6219866d8d2e1a643364cf38ae609cc11a4cf1800e006417a4cef82ae05541304ced84ba098402681550406073a675c27b04b9332e1688cca99d3013c1c082d10681339e133826099cb174413585ac99c7010c2be83068c7b18f4670c6870be512761838493892612742ae4cdf80d601bc00e4cdd8b2e19d466dc6990d5533660ab81590ab9335e1c4807699ab0df41cc4cd3842e33460388146999f0abc10b4ccd83fe14b2665c04f07020ce2664c04305920c1a663c37b0731011e01e8046993b165c14a86a70d5218c22f0c6ab0bc6188c35385e10d2a3272662c41504de16b2661c4150b593306200858f063e13ec65fc3e1197b165c32d8cbb8d6a1a9265cc55f0b0a119465bc6950ce71aa43394cb58b1e10042818cb383be32c62cb861b0d121ab2657c58f08020c7c1f34cad87fa0f8a655c55f0ad6162c25584af0962144c2c285b319531a4c653c6b50d65329604f80f89947157c26185889943157c2b78586993f157c64ec5870a7208a22c1c55f0b05) (q (ReplayFast.packedGroup 6 0x161a30dc6950b0d184e20885671b11183634b83bb0a6e161a302c44f089a00722fac38b086517ce1dd83b901460b740918377026e0e2c21b45f181e617ae1d383f48bd3099c2d641ed87fe07b22efcd43052d1766053810889471a1432644a184e20a5a1bec1c509dd0dee06e811c86cf165c299858685f710842e542d5838a096a169c6490cc10b062e585c904b608141c48528857b34fc2c342a58276041a119c65f0d2e161a109c43d09c107b61cf83e683a715e42e741bb800e05e20dcc41504da01dc024811e831710441fc4189810a01e40418b9482a304ac1be41278ace05fa08bc45109d9045601380608227107c06ac3a707e5034e2878374818f0fb465240c18a0a300a059c4591b0502ae25084a30ab9024e16a82d30ab901160e986af008a024c5a18081010a01e45ff8c5b17262f8c56280ab184a34cc0188213018d02ae152819f02963164055861b17a102ae1198d490be60622049cc55008b1abc0e9815101260204042807901562acc5ee8bf1170603040228ba9005e348c0898213022e074406c81b9028e1844094812701aa18146d38bea808b0304024801f016607f409486910c1a2fbc2f48045061a2fb41b1839a81832acc0cf8be119ae2f9a059cbeb178e08cc04680b31a4902ae049807901021abc0e980ab1716364406082a5174103060a881bb0c2234a46a486aa8157024c04086af03a602ac08a80c101ae034a08ac19f0316348c08981eb185a0abc66940c18156024c04086af02a2030460881bb0c2234a46a48db3179103060a88d2303a206e430886051a4a030406a8d7118dd02ae04981d3022a02aa0c5cab917ea335c605411581020a94069cd951815033616782f48157024c04280810d5e05440e980ab1762306c047801f03760af430880fb0bd618142eb8d3305822fd40cf804503160bec24180c3182d02ae04986af02a2074c055819f019a2efc616808f1b1634ca066c0cd011e034c56b8cd71861034e0a881bb0c2234a46a482bd01f634cc0648bcc819b2abc66b8bb48157024c04286af03a602ac0668bbf011e007c06940c7822a031c06cc2b3055a16b2069c151037618442f586050bae01140c582c105f6120c0618c76819b021405582af1b49031e10b821900ea01741cb40c386f60c1a055c151191606ec3088d291a922f5c0648c7e81271abc0e98093163602ac5f58d93170601ec6ce40ab9b5a02ac5c1807b1aee2f72055cba91aee36bc07d869917c235f411980aa81271abc0e980cd018e024c0618afd00f62c945aa80c50d522c52061c0d901a61762049c0c701862d540628b15012607f4150815103d9030e06182a501b2302c0448c7f01b200bc08b821306ce07f40a88bd5012607b21b3c29f054e2b342d6421383de0d9a063c1510426031c6c385df1add031e6ca80c70bb32e6c03d8c0a818f36540638b9b0bea177c5ea42139b262c2c5aa808f02a207f41508613162a07b62ec821281bf19d432f83e0819b037c06686af03da2d540628b5c83db0364637863f17a5037e06680a30d5e037c5bc81ed15fa03645cd41ed83a61abc06680a303da037e6bc80df16a903363578151019a17c40728bfc8d33009c69981eb00c6105408e826d043117c634c8b0a819b05442f88bc3037618446948d49174636840668d7a8be303ec6d480df0be2031c5aa45f182a217c45ae40df8192037c5aec15116ba2c546a48d3b037517c65cd8d3103a206e43088c6f0be22f526d0cb0b01fa2c925d1cbc901fa2e8a5e1cbc301fa30426c6c39f07c131560728c54978f2f1c0648be696fb00d4347801701610aae15585ac8d571aac0648da117351aae5be86ab1745335e69981eb0062018c20a8db519ae36326dac2b1043136ce0628c0a9b63141c2794da18d562efa6cec2a517b935be58a8b550c27031458581bb0c2618246c280c916491aa635485de8c1f112c23c45f58202034c5df45ed851e09a46d045df82a23672055c1511ade008c04685ef0bea17b430785df015606e40b58d249b5f054469881d1037218446948daf1afb35f45e34daf846635bc5d48dad81b22f9a6d5c3fd0bb92de6028815101fe2de45928c11037618446948d4901862f226d4c05102a204046bc8b5d1b0e06ec3088d291a92030458a4d799af205440dd86111a52352406380d31745369e6b88d2499af0aac10c4bfd82a20af40478bbe83db07b407d8d3100be2c9401780fd16152cee2e885c88d5f1abc5fe8cd701022cea152c1fd054a085a0f6c1ed04bd369610b80750731368e1478da1843e09826cac2a11aeb07f410b4cd781ca310a630c27900ed30f60998c3c98a714b42958bbb88a213ca0e9cbbb18c22eec0e98c5497cb0e245f24c3d8416335a601c44b09e5074e5dd8be7010e074a5f2c5c51b312f4e0618bd4977735d461e8be518a605440718c031b422f4c0628d951775368604980dd177603f415e4d9b8452188431882948bb307442ec4ce1816a33842ed4d7581ca366c6ba4117822e0d940304d9f854616b26cdc0871b35367604982bc9b37074c0718bdc9b33082c2964d9799de05e26cac0fd0d31364e01380469b2303545cd460d82a218326c6c5ad0a1605ea6c5c0fb0579074e04181d29a170e1c664460d8c1a06ea0e9cd0b1b162c946c6815103a606e43088c0b1a5203640668bb11b222f226c5c0e11b15) (ReplayFast.packedGroup 6 0x1bc6c041ef81060d9418881ef1bf2318a0f7c06f0732010c1b283111c4201e45ce8081181a2b3c0f742ad8022000c1b482f483df01b40018217042a051415982ad03de01841b485ac96470d5c1c94ab7811a02d21b2cb2306ca010c6fc808518f11b06008800305e90d9607183648d7f1afc18b8319192d1afe646831b191d0d9659180430082391c6048bfb1c9230045c48e3106ca07ac5f9819f008601bc35f83930d820e3460c43659c6207bc0218ab705620d941b48c129713010c03c8b889827304c18b8c189c93020c5914e4781022c8a722c41106e52c8e01e804316a6038c5918df901122d92721c043007a2c865908b2706122c8a720c043007a39045af8b65062a2d9a720c30b16c60c245b54e0595fe0c2457c4bc5968e0c245a54bc1807e00f45898309162d0c2e187830a961b1a6c2c44b03978203745814b099c460ac2581cb0317822c246fc8b0c85633814155c2b105552c36071808117652c2601e8b0c96072c245e08311007a02240718b029613010c6fc8e41178a010c01e80851611390606e8bc08bcb17942c44e3f808600fc2ab855107a938f613480f89bf718a41174bc19bf200f471e8bc116ae035c6fd4e3d9c7a00f41888b0701ae022458f4e3d80862ef406b803d00862d4c0408c089c7717941dc4e398b06343e687822a8d671acc69e4e3798aa361a71ac5170b9138ce00880030ace0bda718c06d042938be079821f04b938b61ff8d789c57004400182f70a160bd2606cc0d0622302260acc1306223052714c53904552d8634a86211b0d2c366fc8b0c86170c2c5b04e27887a13e42324b4d889211ea59fcb4d167d389626584c9089211fa711c06d0996143410a44ad8c4208ba254c4ad0aa212a2710cc791c3f0c346394dfb810230325edc4751bf505f623a81eb02f92e065c08bdb02022e225c0c10301fa2e0270ec56b0b61386e19884ec9c33143c02e83769c2f0b1c1904e118d3a19bc7084b198d2a2c06310822895e32bc45818aed01fe2c02578caf115e6040458c4af1820603f45784e1598e22d4a709c043007a2d4c1878b5a9c23101421a4e0984d238226d4c5011b51383e1fe85b498e30c4418b8c709c1b14342d64d9b843a366a705c62504512d360ce8b4c979309bc5e44e09882603cc08e4e078c4208aa702c06d042d380e20985ac9c03068c0cf8c269bff010c0208dfd889212aa6fdc003001e05fa6fcc06f073137de2ab855b02c537d610f8df384ce09726f8c41302450c1e66f83069bdf114427a4ded8a3211442524deb86be37a616583389bcf15ec2e44de582ba064a661c2691985378e1d48de185b215726efc4110652044a6eec5df0b1119863428660979b09945e64ddb8d2a19cc2314dd984ca16b26ebc5770b8d37562b685829ba7140c1a74dd18b0215726e1c4ff1b85373e2a1822c9b9b0b9c6e5c43d08c5372605f85811b8d35de29b85391aed34ee2bd827d1a75371e1d383f31b8b2ec41ea4dc385ca12f42314dc18a72160a5f6c12917d911a61738b82876b15041da84689b7f047c08e802f00c536f61988374974711ec23c8039174536ee326864906a936e61fe841b07c136de137850f00ba07ca6dac273052d019601980649777013c0268bba987330e462184d9189136ce0c38c469b5f177467e82289b5b142c17b4da982da11aa6d3c0a3077536965f784349b43195c1dc4d9d882a0dca6cac52d09e9364628985b29b17362c115460d814618326c5c6290d3e161a312c6770c49361e10e822a9b07028c0904d7d887a1192306c4050abe1a9c2ee86570c1935ee18f84dc9af30e7c1dd4d77877635c61158d6f8c5219626a4c005002605e269dc5d10b951246248855c824f09ac0248005009a004c672812703e934ce326867708c534c634284de9a5307cc03482169a4b11242ae46e9800a004c0bf44a38946137a363c6e909fa1b1a62ac62918a9348e34e8ca099e70e641b94cd788360f8a660c04f009617ea645c5e507752e1608180fd170931de34885dc98df2e6c1dc4c5b8b1e191a62cc55f0b061a5433986470a76119262ac69f0b0530c6100815b032930b60fd8c2483bb1594310864703ba08ba352c58b09fa14543524c2582a6065260dc5710b65305e0948076825704ac03b4c1183f20852359c6b30d25302e65b8582980710f42344bff97da01dc025826097fb157c5facd3f19412fc61cf8cc097df19bc3534bed809a080c03b4beb8a0e13ba5f3c20703252f8e01c801c97c3114c2bf855c97bb11fc285850d00c92ec61c08bb097af137c5eac271036a096a5e9c5350b61095612a85ec97a333f43194bcd84ea087c12d4bc9882a01740914bc7921a2f0e3d584bf11f52efe21d8464976b080c1474bb185a20c1a17cc5650c990bce179800b05f12ea6019835f17470b2c17a4ba1843a18a41144b9b8cae1a9a5cac21d04e60a54679819d04512e4e20d83fd08692e2e34a863e9707194433984630a820ee25bcc41100ba2d760798120963710442b5844b06620fcc58d84ec968702fc592c58107a92c6e28984190b612c56326868509c12c2e2ab847b08f200e416682f495fb160405f824495af07146734acd889613b2562c27104b92ae6208833107e52ace20986ae955f180435346af81e60fd2355c44f00391aa620d83e48d33195c34e85868d23194c1dd463f8ad6))) (q (q (ReplayFast.packedGroup 6 0x9cc3584e8d9aee3a4a152c2731d190a6630186370276099c673825b01d209c4152829900a208340f94eeb89f613e44f849ff89f613e44ff4ee982ca08a25dfc16f177d3b9e2aa8cea9dcb12cc2c14ee38c4e18a432b85970a7a0efa770c2870af6172a715ce2b077d3b7e2b282bc9cef13ec73b4edd843e2f823d4c8f9097e1ea276dc2d107020cea6d1c0f91b452fee5fd85ca9db313e43234ed7843e0a1412d4ed599ce3b4e12d812f01f13b462c6843d09f23b3e66e84649d9b087458c4ecb80b607ca764c4490afa1572763c37907313b1673a85869d87086c7474ec1897a22f275fc34106f20dda75ec073051d37861c285b91bc20d0275dc5790ab91b7e00186de9d7309cc2ef46d980061b6275bce2509013ad62f985889d6708741164eb1994225a2751c0111d453abe09b82969d5b083414d4d4b9a96161a109c4f904252a4e2b28e2315253aae2a282289d5315cc13985b29d4f04fc03b4ea581da047a751c06f06813a761438e9c8be7105434a869d0ca219bc2f94ea18ba2171a74fc57d095d3a762bd85ce8a6315dc22484ae8a5f3a74297853109c219841f34e9d82be2c5432d8c569d3732f40f64e998aee12ba74bc16102aa11ea74ac56b046639ca096c12d013603e2749c5871c631a5431086511c613a460b282dd08fd3a3e58c85889d1b188c6c34e4984f63922741c58b1d053a2e34a85889c53191c2ee869519fa38a42c14e89814e3a1e09d810a9d0b029c1174b9b97360efa741ccbd1ce519d607482710cea086c6f94e81850a091273fc77b014e28fa73ec515138d39ee28a8a769cf3145451c4e7788862c5273ac4ad0d2939ce1cf8db89ad7029c6b54e71803a089c737c3ab0ab9193e1cf864f03d939b66dc864f8c9e0ee23b4c0a70ed139ae5c186949ad704ec6c38bd10535350e25f8d6a94eb0a6c6a1858292af29d44ab8a7d1b661fd2480c7a9120222746d989088cd3196c3344e6999fa197a733c00b02fd39962a485ac9c9317447244e6382aa11fa5b0cb611941343e6878ca08bbf177c6504e6185e205dc23f4e5f8efe029c5224e5d99fa08aa72dc55f0ac6237a72cc12500ed395e1788376962b163458a4e558b16191c34a8d3c8d97000c3654e538ad632e2728c1f9042d393e34a85829c9b029c1e08d6f045d1b5e00186d69c9704ec0824e498b9a172c2bb8b549c8f04ec4d04e438ef6390627c877495cf2aec573843115c538ce27c8a309c47163427c8e229c630eec715c5450455388e21e8b149c43162c70cc56b0579384e69f85889c0b34f46fccca1114537362c5858d121536f647d84f9120d2c6e2838b1a9b6712e46d94b1389f22c4a581c38b16050da6284836886170c4c1854d8189f2373268ec4111b79305e0fe8c168d530ff43544b7984d22de2609c413182517de09885f686d704c41b54d1b882a3862601c4f9180533ee139868899f304cc68e45f1882617c2675c26519d52f2e2e88bca959b141456640c78262031a647c4e719f5323664680628d5f0cf419d82d70d5d3236004800b039e01d419d4c818b4e166c2e385cd0aa6095c1fa4c578a820f9a609c0f307ed16a62d485a7181b03cc602c3f50ab60982600c20500ed2fee2aa825a97e705c40f04bef843e090a5edc27b0b912f2e13e8de6978b07ec0cc4bc1802e001c0bf4b3b8af22cea5cec153032d2e2619c80c096d3112c282847a96ab0e1410284e90a512c9e21085ea963b00d4058474f87fe1d3a58bcc811912136462b4b1385d2300a588cb0f151213fc5044b0f89f613e44fe4b0993aa140c428474f881a102c3a74b0386221afa57ac57f08921292579c55d059e2bbe22a801c95b315ac68d85b08c5b056c67c45f787060fbc21645278afa1292292c52500ea149a1b4c1c503e10d960a2826d0ba20ae21aec03300bd0d6e27f846285ff08742f3414b882a048a001c00306ca01bc0a582dd061a0e645e0414b8296038c01f803d00060d9417f8b0f1626022458b836900f62bba17fc0e3007e0c446fc8081179507be0f78588855b0ffc1cf83b883df1a541ff839f03dd07ae2d8817d9952161a001cb0302960d940be81eb00060bfc03f83651606052c0be81eb00060bfc071808905590ac62f18588855b38ac719803d15e60ab41588af485ff038c01e82ff1bf201ec593435797de10da17fcdf91c66038c0468041007a2da459e8b2715fe0b1c1568087169602d42fb862d05fe12245848b6a800707ac008800305ea07ac719814b06b60d7415881eb06ae05f40a580e3007a2b645938af581162c7256cc1eb06be05f401e807b010e2bd21b5c3ef01f10d5e1ab836a8d8315342a483d483d737e41b2817d007a07ac5e2814b01c6021c72141eb82fa052c0718365007a37e47218e411c4638c471281eb00f638121b5c06f072505f66fc83650296038c5888081061a0c440be8043182a2b64360836b0562020c6024b1186ca052c188830d01c6010c0408c15055a2b6603c8b8c8bab0e7c71d41ef8ca20ee20bece3315b1052e1b28b03007a000c00781ef1bf22d5c1848e1316a2022c5a2814b0042008c57b817d1659052e5ce803d03de2c0c01f8b11011a37e45ab836506122d445c485ef1c26010459a8bdb165a052c2ea82c716aa0d7c03f8af6973b00f40f78df916ae0d9418486c116a12e260f7803d160600fc55b8b1086d3) (ReplayFast.packedGroup 6 0x13f44454f259e4a13ec27e884a98370e344dd4bd7888614545eb8c1a9f8f298427e88669f8b2a6c27e8888909b3f1427d84fd10993f16442850314153cae0da8f2a9f873c9427d89ea9f8313f44194fbf8b022fba7dec16519da3eee10d82289f7303a412e4fb782d608a27dac37f07313ece07481b50a5d3ebe113855c9edf01c40998d00868317c442d8a47068228a427e82690aca0c747588a1c9def159c2858cc29d630ff42c6815f0cb61934342841b0d5236e407485410a6e13842da8de1836a3dba6c1cee908fd299607483e686830d046f048838aca3eba2d4c58b0b1e29921a0c3410b5229ec51f85f11105046e2b285dd0c9a33f408d822d03c201446c14883863a09a420288829d07028c09b811c91073e8c2b28a89110629840b8858f0bba057c67e865b1e0607b44b480e91cdb087c143825c97db087c143825a8b530c741a08fa314f617c474143419bc216a41658e6d14f60d0477b435f82d63c0a1a0c2690596142c1af8bed06823eac1c28e9d147e298454d8eb1073e17ca7d8c56f1dbd39b62d482cb05ba0c7477b850b17da29ec7d58a3f153a29841cf8e6c9e6f163c79b4faf8c8e3ea6318829a9def17c419f45a98b5237866f08a7a821704ec7cb810a9bc328fc202877b1de62a6a2d4c2691f52378420980f307ea155c2ad8ced08fe142c2d44de194f637847928fae9bc309a42b3850b082a16b47d88a3f0ace2a6c5308ef706820b5c16c847908fe12c40b28e8f043608746f08e9d12d13bde724899d110601d41c28e9d12d23ac434a8ef70c4207647814fb194f63ebe7d58565153629842c782bd0bba14e42b68cfd0d2e08a454a858902ca11247d6c4b108f93ea62f88fa915353a0e2b28fab147e29847418a9c9f533ea453d4fab880a0ff450d4fa9863a28fc5308e9515392bce00e822515e53e9e0eb822e9e4b282428188829c93099472485d11e493e962b5856f12d93e8e54485011105397672e85330a7e362a7d0cd3d1f3f32e434a854316013e7629c8e0a9f37198c27f86a69f33221c2808a8c9f2f15942ff860319fa165c29f822a9c9710247254f958a023e227c9c40707fa279a7c8c17102de1e3a7c7c8691e0a25427c6cf8d08020ff44fb4f8d94a2101c4f64f8b88363ce27c4c1711eb53dfe2b98f7e9f0f05c47c2c16f0f2d3e0e316825a9f03157c47288ff115a23c444c841b0ad63dfe13985b49efb098412e8203039d1c7e38f87210806238a38fc3fd08121c7a72ec55f1cb93dde2af8bf512c527be7bb83fd080e27ba7bdc21d1b153de62af82bc9eef27e42008a529eeb0e34219497992f225ec200898e92f30ff420389789ee727c42008a4a9ee305c43c64b15836a2c522c2c55f0b093dbe138825e94eb04ec53a4f6d8ab2096a7b5cd430f093da60518d869cbb3b7c2ee85391cb9281e2b5856d140d3d9e0b587f29ecb087c141825a9ec708747474eb984e6328475c8693085e329c3444f5f9ebe101c20487529ec3103c37d4f5f93e2103c3b647739ebe27e420787729ebf101c204875a9ebb3d74463840f0e413d7620384090e351ae620d865f0d721aa4562cd1101d22b127adc565174128661398c9c93b7286420089da9eb3145477f868118353d5e510840113c53d5627d84f913b1398e73181ce9ea724e41fe893a9ea321441fe88529e7f13e479f4f4f8aca191a7a6c565127a3c9c414475f9e9a0ff4201875e9e9b2854204875c8bc7178c2c14f3b8b1a288451689e3147a0ff427d8f3a9e97087c1314d9b84e6366a605c4f91816372a783c20d1e0d3d2677f86811e713d1e1078d9a9b43140432346799b4219e23c3c17102de1e1a3b3c40d0ecd3d161ff840b1189398e2278e629def013c18e86950d3e197431b81ed052a03a477b45e19e86158c532890b110e2a7c2c7850102e217827a1c3ff080a29327a0c2e707711d9e1ff84050ecd3cfe21e816f08c93cf627e86a69e7715b476f4f398a2a15c42d84f37873e31ba30dc21d0d1a186a79ac2e917053cce0b68cb8876b0ed42f34f3187fe101447149e587fe102c20289e49e5f12fc3d14f2d87fe101452942a582760a92795c0e904bd3ca600b81ce9e4f05c47684da3881a3bca640c0f91b46097a357c16b0fbd16a62d385a90d5e0e146404f2584f62fea6b8cd7107813c8e2a2822c9e4305bc3cc4f1f8012350278ec16b0fc53c6e07a828b07ea154c2e54f19880a1cba250c137094134e621d856d1a713c5e10e85750a8d3c5627c84fd1035226e2b6889a8d57120423d82f10d5534361388d0c9e27162c788c56b1dbd3c3e25f87e897db09a4208832901e630341fa85570ab633b412e847f04060d7c0e7811f001e2fb2786c3f10ab934962c08d2498df158c6374f0b92b63c144394f0982e23b367668ca0963305c410e8b190b0d0ede2c386950ce6188460183b7045d3bee13480f31df53c1e09b829a920b244428a89049b0312f46c04ee58ada3b92782c1711e0708741144f0185d213ec2b186a70bba388c325867106a607545894c0d882609a46064dfb9bf6165a77fc4430a2a137277ec4fd09f6204a77dc3f51df315342d64ef784e234025d0cba10b2d3bd6132821f04ea0972658ccb103c13bce0538e8c807f00fc1ea4ef18ea23bc43a684070ebd3bc6204840f13ad1d462058405081a1d42777c03100c13bb609d86b09d27)) (q (ReplayFast.packedGroup 6 0x1a7464f42a98086142c20a8cf301e63fb403782ef01de15e42b384b109920c1c79882dd0d960aa2183c269082a010c26484b10a1633cc0798fed00de0bbc08682dd01de15e42b383070b1a1b5c36cc4b10ac60b742c486950d2e188432882ad1f8e1b6420285dc8db31fac7db88608daf151429c821d0b061a5432885f7855a0ee42028948860f0b7436c8f4305532bcc2c4839d1c750a8e7f68ef7008617442bc82690a16159c18384b108f605940bc8a6b02a6336413885bd073a129c1518f4711bd0a8e18383410abe0a8c7fd82a90452187c2a38a3f088614c64d684c30fc10c1e5228341060e23721a0c58f0b1a286a183c2a90abe3a3c2c4901f0d2a37dc32342a9843a250a086c0bf1fad01be079850b082a010c037810c854715bc2b6893e821b03cc7f6850b021a11e4240844f02f104360798fed01da09a477b850b099238940bc8a6b044a054c14485bd0a620c145ff4043947604341348a25082a142c77b8043074e377c1fc8399065a05f46cb901108fe0aa45d4811e82fb105428580591cad010e2858415147633cc0868269144a3bdc7f68d9708fe11ec16e82ef099240442be82a9023a028c021839d02fa3f147f38a450ac60c1a0bec4150a1609a40868a2519e63fb46cb847f05de11ec264857d00860e7425882dd0bee142c134810d144a3fb46cb847f14760bbc23d817d0991010e2b38faf008505f677b8fed20220aa413c827704e215f4285841519e609a451286d703723fac18282610c5a32aa086ca3b0a1603cc7f6810d009638fc23c82ef20162f3416e817d121a3fec6ac88dc82fb142c51d80f31fda38fc086804b08f20bbc8058bcd08f609a45358d2104ee255c13882dd02fa3f147f38a45131a1a941cf8f1c82fb142c51d80f31fda38fc086804b08f20bbc8058bcd08f609a45358d2104ee255c77b82a304e20b741a0817c92af15f425584a719d228f21a0c56512ce0d0420285870d2a194415683b91f8e14f415e434192ae0d046d9c7f7098626fa1a0c525191217dc73d839f14a505f61a0817d0afa12ac2538a3d860a314a0bec967147a05f48044a3d928e1fa46d98a3ca01328fc73c85b29fdb1054285800b00b20bc475f4d599c0a1a543288b8f855a23aa086c10d009638fc5c782ef05ba12c407780f3099215f4021839d1ab2237479883b90cae1a742c4890c9ab303cc71f804b05de15f40778043073a0b746ac8fc51fce291478ec98d18dd356671f826900960bbc804857d01de010c1ce82dd01e617dc0798d590b121a543108a470aca250c10e8229203e38846fbcf1d10b535662ad83c5049132ae6558a46971f142c134847f14d735340bc822504b51a962b28a6b14c621a43528a5e821b356417782dd147609d471f84b101de03cc02584c90afa010c1ce810d11ba3cc41dc86570d3a3814486410d9ab20bbc02584c90afa38fc0778043096204341ce82dd01e617dc7f3898d1f8a31ba2fbc5890d2a19441dc83bd880a0d8e1ff8a4e860f26345cd42358bca0ef2086cd591dee28ec15382a9054609d412b827106820bbc02584c90afa38fc077804308ea12c436b8fed1bee0614285810d06c60c1c11a87e702d6217211ac5890d2618ac4a1821d0ade08d2183cc2700fa2e3a086c41506e604346c98306868317dc1a04d599ab238fe07780ed01e6012c227844d19be38fc7f64d59947609d413b80ed00961054285847f02f2348400780771ab2132480bc3051d3d35662858fb51ab20db251dc5d31ded28962ac844f1ef9263e80b8a2d144a1454513498d880a0ffc52849878d2a1a7c3288637077210141ff8297131d26162b28a3b0b12406c34f8637052e261c4c2851513193c7627e8f1ca03f3d440b5901d8fb60ff43ee501184d2097412f800d044a3ff251dca2b143e2924520885d202228ea80dd01b0ad615b451e501b8b0e1a4c34f8ca70c6e16cc4c687e910be40661078294a02f28b451289ab096e1a2a7a3c94513161f9c7a3885ca02b29441cf8a2aa027294451583ff077d40461fe86a4860f0f14073403f81de012c7e68307007e3fb2807c0671edd33ce024804f00d633ca327c2dd063a193c475400d809600347f9500d880a0f02805ce971ff94026020862d200f3fac12d5005801e058c0e380768087159c7e68af319be0104021806d0a5612ba801c3fd143d3ff67fe8fec9d47012c0098f7c92cf15ac2b7856d12cd01be0378ea307320db2800c55f0c8d19a618f838d0cd13fc60748ff09fff163c2c688e88cd30ff4219866907c938fe2168e3e9ffb01b40e74ffb8f56130c45e4ff98abe384a7fbc50311953fd620383fd11893fce12e825f009a3faa7f8c4191dcd3fbe025804d04bd374e3258dd29fdb09a47f5801d01de3df27f5c225044e00727f4c44f02c53f6e12f825d009a15547ed4d058aca3412773cee71fa53f7e2b2822b1fd218a467e85330d3e17747c68ca11fbd3fa62b2822b1b1633f47c685dd1fcf163c2c68a629fcb163c2c6894c86cf1a7c1b34fe38a7e14e476f4fe18b121a5c747853f0bb93f7e20383fd12553afe75f83749fbb07e40e74fdb8ba209ec680825f1fb308142e44fd7843e0a1c2bd8f8304913f5612d8c8f0ab93f4e2e8827b0b953f462ad8553050e09127e7c31f1d613f362b38225089e15727e5cfcb09f613f44274fcb910e140c5064fc9953a) (ReplayFast.packedGroup 6 0x1a6649b891b1caa106c18a8432804309a40e780fb0cb200821a9c699055900864f285a90aca1a9c32586570cc622dc4ad89f713822a1480a8a5114fa1a9410e82e30ae6179c18f83532026111c2228021130f029448fc0eb0c12176a45bc5a90db327942b286a70cae3ec4496891f129219a617182ac839f16a42b282a9039e0c1c3348a211c32287a334c3070cd11b3667a85868cd315943348a4113c23f3c52446698b5215943348fb112823f3c4a346698aca38844f14307860e140c27d8858860f277427e8846839f0aa42d48565145624ec3668bf4838f00fc0e3898f1ffe396c10f8269116e39b45f680e9039e10643348f45060e261c4768d3f0db1261e7a2898f1ffe239e65e86d68cd3230c45a88d311b619a446a48b7838e00fc46e83071cb622da462c31f1ce522de7a2898f1ffe087c35386470cae198c34a88b70db223b245bc98f04d20e7c4c38f37077603a416e80a3144a33b47be847f0012169c35c46d99e8a231445b82e31a2631bc36c88e6931f3bf47fb881c930f1b2c0f688d1063e242a183cf45118e22e44718659046b0b8c79b41c7807e08d41838fe71f1a21342b28269038e39b45f680e90d4e198c33786a5039e106436b89ed1eea26f236bc39f0d0d073e7708e9d0b3608140e746a593ee40545288caf14f917561258986838f0c1c7f38f8d109a159410f82690d4e195c54085d50c5a1a947be80090036071c17a8e630b4e299c1cf8da70d73018c09046a5843e095c351c0bf0d45175642685651fce1a9c331821f04c2096c07482710a6227b44de86a505c61f241ce8c6e8a631b2c0f68a13063e2a7a183cfe71f1a21342b28269143e28ac52089e1063e3ac45248e6d1f662fb211ac03f046a14c44f282691dea175418386d70d71261e5e6862d04ea3efa4c2c39f195d073e73181cf12af002400d82f48daf03a47e58fc30ad61b5a35cc2690baa1ae2183c5650cb2279413485d51c420c1a298c269046a14c42eacbcd043e3f5c69d8bcb08520f4410287c90a5114c611a8ef5007e03a45e681b5077a0aa42b28e210682278c51085d5148508d601f8269046a0a1c5f68f250a6227942b283670c520a8c34a85890b0e12c429985370a7231bc4ab822885471944323858f0a7a163415183b892af0b740b2848108fa166c6478de69093163c2c68a4c8a6309a47eb8bed1e4a0a1c2bd862d06820aa442484b10a62166c7708de707a6323c1c48205095614a2424c5651c2514c610f84b116161f2429845d5863e14ba11ac21f007e09a411a84f70d72175236cc39d0f911ae62d4856513ca165c314884909621ae415e85370a7215b4637822905ba059423e8449140e0b8c4e446b993ca38822eaca470d720aa6154840707fa2752154c9d70802285211ac03f05520b7411a89e50b52159410f82690baa12c44ab80e90db23f2c15e89798a6e31ba4abca2519da11ea3e4c5671a4917564f285a90f92279472a8d3d0baa3f0a11ac2a905ba16a42b2821f007e09a411a86b913c63f2c51089b5145a217c52186a7071a0c7c6e946b98aca255c7108b09083615ac2c386930d3a1a5c653866f0d7216c421984cf068e27724abc6cd1e251f267e58e12846b0aa410f803f0ace08d42588b0b0c9e12dc69289da8c9f269420389aa846b00fc134823505ea00cc01b864e846b00fc10f8567059e15fc11a42a9807e0aa44f285a90aca3c942cb88490c5212c424081650f9208a2480c31f1d2921264f28e130b5316342d4430793ca294c1838f368fdf0d9c31482290a7e1f2629c82bc8db327942b58f130cb23f0c36bc2330d970e7c66b46598cb213ec27e88488cb327cc281886e85531594134856706823c942e985ad07f6165c32386290d2a0aa422486591caa14c636585308d9b275c27d8a26846b276c11a86cb896e12e43e442358cb234f434a86210c2e3d442ca8269203e08d411782710146096c32781b500a2078232ccf3b1485193e1fd8f571ea225e40918d3d026e1a7c31b8d47203910be2b28fe0860f27e417189c2855311fc23c81650962370411442a393d20b8c4dc4235931e0d042b28589130a1a543498647194e3d5c2178d10808710842f8403f860e24341838ffb060e0a8c20a8043007e2c9c7f68269144a142c6798ef70ba2159c15482dd05de4044327827104690aa620a8043007e2c9c7f68269144a142c154430785461054021803f164e1b2c25886591f8a3f9c36682dd060d1b3613484151f8a158c5938fe7131a177467e8a250a163ef423f46cb882a010c01f8b271fda09a4512850b1b2e11ea32cc2a3082a010c01f8b271fda09a47368a250a163bdc2e8865905ba0bbc80882711b2e11ec36b82350a7a1b6211ac589046a3a0c4c34659944a0aa66cb847e85471054021803f164e09a47368a25054501be177847e807f142c20a804319e63bdc0798fed00de0bbc01f82a88c9f0e741cf8ebb0d9a3faa1deca3f09fa216a01fc57904d2155c2ac844f089200fc7fe85bf04b50aa6134804301e601bc08682dd05460aa47e28fe7131a0c1c79b88ec860f26342b185dd19fa31bc79b85450fde3edc43442a981e609a40218ef70ba2142c20a8cf31fda01bc177810d0546093416e80e90af2159c154847b201605940bc8a6b02a633642de839d094e0c1c4808f311ff6193c58b4307877a0ee432c86570c52)))) (q (q (q (ReplayFast.packedGroup 6 0x15844768cdb1f1d348e4678f051269279628084050ac2163448d8bf502be198c33f89e50a26074c20c86d7021a253a586c6771619335e79a8694846708cc36b48938852171a154c043004209a41548a4486f709a408642a99a4a216c1bd834119ae15844498e6d17da03a40da815f0cfe0aa428989e511b6344e0b887ee85531584353866303a610641548a1c9127335c68988931a462502692c34119ae0a1c692894110b23eac6894d259a4a3d4440a8fb1105134961bd8d131126348e7a684bf0f61344e2b085dd19fa3c1446e42a985521a1a655ccab0b1133d620c85130b9d186e2b7861a99bb0ff46d74cd78a0213e442c4cbd836a077a65bc583195732dc6be4ca985d20b9c4d44c9f836a1382647c2e905ce269a5e9c21d0bba33f47db87f2947b163451e4bb5843e3e0c5f74a2d9e5a28b2593c05902950d8620980f304d20cb41b08fea950739ec5414a418c8e1adc2b986890bce09c4520468182e21a02589c16f1ee12c260b8821d0235288620283fd14412bce074811c8d033c8441145b793ca1a042db4a6b97a6137a529c171041e077a520c21b04b928f618f8f009477106c1fe825b04c209c407485b5144b14dc3434a1f8836158c3238a1f0d6e2f4a50fc41b07fa191c0af86b70cb619fc2db86cb09be09c47954a1b9f4613f427c8878942f05c408d4a07880a3d4a4fcc4051ea1279621e84de86c302bc02c8120827f104c07982691d46192c09f8f6f07ee0d8408f49db880a0dea4ebc40507fa285a4e9c40507fa234a4e4c2e70559189678186251af9270e2c7858d10c927060b88e0b1af926e62c7858d14ad26d6326843d1a6126b62c7858d14c1123e0c3848e934b07b433084dc92a705c46d747fb82d61fea498c31f069d24ae02189e8924b158476849218b1a158c66e8b12923b11e401c81789237163479e46db8b0e32a42d9400380061b6a471c55f1c4123161d4855c917f0c740f648b98cb60f8a32fc65f0ca60ab245bc38d1361227635c885d80660482426c3bb1d06369234cc21b1dd1192e1308bb504b90dee1fe8a1c83ab038c1bd403f8d3228a2010c1d5121a00840798413164e00fa306c407080a230a01fc64b04d20084079803f03aa396c20985f10832373479288dd0c1a213215fc59b057d21366e688dd080a3692325c8f303ab00fc01080f304d2192c77a86a50be210640ea8a810db21594792826901e628942098a45080a191c35b8a9b154225bc3448f390ae609c454b85b104be0974289862d0ab615542578edb07f1211632386b70b61183609b860d02391a9613d8fda8d33102c4fa464b8aca0084079841303aa192c593803f004217c44d08a45080a106442686990d4920961478d008db3162c2c68a9e8d4b2a847bf896e8d3309a4079821f1efa0e9c2c08fcc8cb3191c35b85b68c970754540436787060cea0eac02101e6104c59380210be2106413480f3144a104c01f864b0cb23c9420285651fc63a341b380a30c521ae4090811d006604dc70881d48ccb163432346598c9619644fa840b1e262a0a32ac4191825192e1838a290c223c4c5234611880e277a2fbce2111dd14c65fa889e883b0e2c20c843287b7388448543a18412064a1a8c21d1a090bae442821f04ba09c46838539045205ac404414d829a175c30881b6855314dc15e42a382aa3f720eac589054608a20e3c44908f9059e2b28fb11c42257208cc9e50551008601f8021131e071c0b38ff503aa233c45f88df11da046448441d5804200fc0e38167131e3ffc72d81d505d60d4444a43578af23f4a1a8cff517e90bae7fa898f1ffe396c175835117ea223a1a8c39f05c6014c156831f0cae348c44e42eb931e2fd4448423587c23fc41f341d5804200fc0e381671fea263c7ff8e5b1a7e32844494167918e22e444b88f511aa07544714021838e00fc0104119873e0c7c029c2e3071a0ee41a786490ca9008607d802100a604644f285af0aca08d44268fe70c8e1a9c2cb866b0cae18a417589bd12a221a44f682e3071a31bc1e0843307420e8c054841d02ce1992175c84d0aca165c31486a70cc6195c07d8a0f073e0eec79b80a501520b8c16f8925108a273465780eb0bf2059e2eb81671e050a8e0b28fac846b27942b2823505d63f0c1518695194215947f2891d0d4e0b8c32b85f70a6e3b7a175c2350b1e0d441cf858f0aca0a8c79b86a70b2e3ec434a82eb05c60b7c32b86630c52248441283bb195e029407585f9193e059c2eb4235846a3f0c4f4892b06a716347d842358b1e08d41a8c4f70d4a15bc45b42358b1e3ec449941d585c6073e2b7835282332a0442486590db1014e0298307039e26cc42e89e1071a287c154856506821a9c4f08a41063e192c1a88051128a08742cb862906ae04dc7818fdf03aa028c29780e90231073e18382a906823ec44a14053860e0aa41a0856514562fd449d402184d2073c4f280210b5215941348699109a08d44de886913da0b8c1c680531b7508d62b2815f194e1a9c331853107b608d44e988c513990f6e2b28a0b142624d47588573083608741ed84d50b611a662d4869909ee3f2c7e1856b116e1a96352850309f620c245bc39f0aca08742c386950c4219443468229055a10e474846a5926213f441346998b5215947d886991c42254a34cc5650d4e19bc7d88f370d320b8c49389011241) (ReplayFast.packedGroup 6 0x8fe27c8cb684670ff45038eb91305080e25f880c827b09a4751813c82c312fc799413f8236043409f85a9144205842f084f90406117c487420390d6270c47741df8abe13e432386951bf23ec44e1883682c328842af885f148623847878f26827f046c2af810d0042291c202813f110e3e64689890a827f046c0868a47080a09a40798261036a104c2af858d09f217747118653063a0fe4609839d0832213208dc2ff1502046c444413d81e609846768f7d0c5a09a4079826102c2097413c85f1083e401208dca45021a046c10d8405027a158436c89531219046e09f8a45080a04f42b0810d0db209a408d820303be298c20d864702be1adc32d86cb01d23bd412e896b04e21a220efc13d0db208cc5e681b503be2432119c43d027a080c20285610db209a448681710b2e057c32686290cb619dc0ef81b51476254410e8573076a08b20efc1710ac210142cb861d17e601f40ef4203880a158436c891102e2165c30e8629028a3c0c4b98bcd04ea092c0da82b5041a077a08dc405027a158436c826901e6104c77a825d04c209c40da8203046624244b58171023508ce13480f304c206d412e82710826101409e8561121a191c50b8e230d6e14e418e86551a0d080e4888b0912e504fe5228405027a158408686d904d204fc101888d110a1b2442088690836191c0af8a1f0d6e196c289851519f61b2c440857d106a03a410f825d04c233b47be82850c5a058425783052009080e09f810d148a101409e85610db2165c31482030436087c11f8d3f080a34942b0815f0cb61b2c074839f0b2e18a4134843d0466179c20a8eb1143e15cc26c8a17114108fe4888f0512e5080e09e8561021a1b64522840502be196c2cb86290c8e1adc09f826904062a7c4848a631e0a106c365896b01d20baa101c561021a1b6409e8a45080a057c33f865b0b2e18a432386b7027e09a45508bd7047e080c11989ed119e281450f86cb14763c9c2bf851301d218b425884a702c23df2101ca45027a043409f8aa10ac21b64202815f0c9a19dc32d820301d21b2c476817118060b9c4de4203821a291409f8aa104d23a8c09e86d904c233b47be862d040508fe20285611f9e24840b888ec8467349451e8d22840710f42b0840502be19fc1348261036a137c28986470d6e0974138816117ae10541018285200a08fc20d85b50ad214e450b8233120908fe80b8a5e84670c14257420384d209840da825d0ac210142cb861d0c963494094839f0836047c520805117e6228209fca45080a158413480f30826018c130813f036a2214711831d0bf5018e20980f3021a09a42ad821f15660fe4660841f0846209403683610676002c35c806301ae047a09fc10d0db2158409e8a45080a165c30e80f304d209840da813f1212267c5298808827f03cc13482611efa0584004862d036a097410182711d4604f42b0810d0db2291420285dd0ca6104c0108233027e17c435c8419201e028c2db88250a26145411f82e90b6a14dc1df423f8ac2233c5028f270b0212c4253413f821a09a475180f304ba09847be81610c5a33b409f82851bbe401209fc2691d46104c079864b027e3dbc2e98efa846703cc48881711526248418e8a13074e062a09ec50109f2221208dc41301e615cc10e8269023616d40da8419180904361548021027a0d8c51188f104d2010c5258233021a2552119c02114da16342af886d09fa0ffc5e9413d86c60aa40108269027a1a9407480f3137208fc1bd8a1b13ae157c2bc8fd3083208cc2b788e7129508ce4eb82331dbe239211fc021055209a409e86a501e6275c4dc83630abe28bc42a84fd11ae177467e837b0a6224f209ec363055200841348849080a04f440d8a1b10ee16347d8810d105d04f61b18021055221241348873008626e411f88f9027a04344af413d880a157c6508bf50d2a1a7c31086371e06076409e829a847f26e4202855f09fa191c0af86950cfe265c143857b1cda3f5c5f68bb501d208fc0da82bd0b1214d429b856d0962137c48d851314aa074c1e984a8932f157c20284fd17ea22643f7816b0f6521ce2028269115a265c2c684fd1f62043448a48499092010c4eb484984d2235c424810d127921262af8a2f0b1a215427e85dd19fa14c63578f0286c70aa417fc021151d0aa6439853100860aa4424856104d20d8c437881910c213e421e83ff073e0434416856f05fd0d8e15488730a62010c1b188f3138715842808d1290e70aa4514453180860aa442485791456294480a898d0a6229f413488f510e610f427c85610bba33f47858e6d17da03a40da891b9236057c331867f07c633d426f4531855229f427c8a2b008626344248561050e23d466d8f0a8553010c0108269055234c429889c3080a207c6be8a1b08bd35f60868d7c88bf10142b087ef0c8e3cdc22f8e8a9afb270c432882b09f23ec24f2c39f0c3514c61548d31080a158428085311a26010c1348fff1afa39b45f680e9036a27944834d7d8a0210146be45318a020aa46988405008615841438d591a2615842c78501080a14c26bec5610a61356628085611a263ffc5fa88949a630aa420280430ac209a47f38d311042221427c85dd19fa04346ac88349a63010c7f382a9080a158413485010bba33f40868d309ab33e147814d3f92123c144b54d31921a3c144b74d258a02)) (q (ReplayFast.packedGroup 6 0x714225850909e613bc1c2826f009e0ce400882cb09b611e412f80ed00ee146c26445698ace0714225850909e613bc1c284d50aaa013c137805d082a39846db832f03ea33947f58ccd1bfe11d41cc837689bb144c137856701e6104c602825f19ca106461e8be51bfe12c456c86de89b709dc63044d5809e09bc673825b01da03cc13b807700220ce477b82a71b6d12a66a187e487b712fc3ca408f873e0ffc04743bb8afa129a1dac56b0ade25c21b1c4b312050d4e0b88fa083bf06d40ef423381e60fe20efc31d09c1059e25e84bf0f9505860fe828e827f162c2c68a42827b09cc14a411b897e1f12086c61703c1023e45c815e80db09a414580ed04b9018e1448fd904b500860478063004229ba031c08f0042018c0368405145d01b6010808f00c62a2c134810d145e2a342b5806d12be087c08d8a57073e059a08dc21f06c501b6010808f00c62a2c43b88f90ff63b32031c063080a023c0108a3080c700840318a1b043e086c08d808f021a04fc036858d02c20d4c20d839f027901b6010808f02360434031821f027e17c420c8413198215ac2c3855b082603cc1fc82690d261a74653866f1a0e10d4138813704be340408f806d046504f62b5855f0b1a161c74a86950d26060c3468ca709b61354535406380c6023c01081df027a275a0efc06304d2077c13a858104962ed20efc063027a043408d808f004204fc2af858d02c20ed427e8f1510aa077c41743b5883615ac2c6826906a60e7c2b4435391ae3ec449e41618b1a218c27e894b1f62239209fc58d10fa13f47bb40638236023c010810d02c2087c031855f0b1a275c09f84fd1e2a2154417887d10c6077e1cf8e9509a6186a0b0c10d02c2023c01083db13ad0586086811b011e008413483db02c213f442a887d10c60e7c2b58167883615a20b0c58d0abe38642af88ff10fa1fbc0b58800827f3e042af8fb11c42258a047c08f14f6046c086808f027e087c0b081df087a16342b0835302e2059c766893b07fe25221a9c853105a279443041df82c2046c086808f027e087c2ad80f308262acc1fc8419063a09a40ef81711d9a25620efc82d06a621d20b3c4f90b1a059a0b0c8f3011f04fc10f811b02c204347d2856101f6023c25481df0b520ed4432888710b220c41cf861b0b0e10fc22086950ca2197415683bb0d960bb44c343b58b5214047c4896d076a25320efc13f043e058408d810d1f4a023c25480210826330450d81de895310144a08b1910b1077e2ad8ab3083203cc20983f9043e3e9413481df110e1b142c386930d3a329c3378d11086a09c409b825f023e08ce1b08c8c83bf15840b88ecd1c4225b2047c13f043e046c0b0810d1f4a086c2b0802101f6242c40e88db1b9a140420281df11d20e7c3d48e050d2a194432e868d17060eec365843f08820bb4047891e83bf04fc0b088db080a046c086821f103a140436786d10ab60084079841307f20d843d488cb19ae38120b0c10d02c2077c08d813f043e086c25489f9046616d2254c4f90b1a15840b88ecd140e36ba0b0c10d03be046c09f821f0436207c21e858d0ac212a42b581610f461e841cf868d171512a6451856f02c21eba0efc413027e330402181df023612a4079841309f2163410f821b04d2051408e80a309ba343c2dac43d09f220dc2b58f6a89bb03cc209855b07f2087c10d856102e23b3411686290b2e101420386d506c224a2254c0f3082604fc2ad83f9063a17c420c80430236087c13484a91046203c1a9c353194112a609f80430236087c25488a30ad605843cd44a9823600842b784a886a71a543498183194e084c6f08d10846713e41a941df827e018c08d84f90b1a087c08681df09ba08cc1fe8f1108be217a119c23310d513760ef810d027e018c08d84f90b1a087c10d856102e233741198a211ab1077e09f806313a6043408d821f09f216342b08e190b1a077a26cc4dd0cc20f921dbcf9d08c90bae2be855d08a62bba15ec2711f720f8a09fc2eb027e0af443781710a02046c0868a7f0ad63e8425f87f4857b136421e84f902360bac09f85b50ad6350c3ee84f90b1a158415e83ff076d16d626c811b021a0bac09f85b489b304f426c45b590ea28b44e144d9827e0bac08d810d09f213642db85b4876f28544308171076d16de27c843d0ad6350c7c887dd076e3c4a2dac56110ea28b468944d9821a0f6e1b182a887a715bc0b042eb91e604fe1ed82eb0236008413483d3027e286c1da841b0ad60ff42c384d90a82350c3c943b587fa15841da456989b2161a298c39f09b31a54349865d194e2b141f14161887a13e40b044a9887a13e43d58bc71e650f6e17583fd023615841e9881d0a0204341ed43d389f20bac08d8561027e0ff4710437b961a1192175c11b05d604fc09e856106f63eac43283b58a0238821bdc11b05d604fc1bd856b027a158427c843d1a861f6c2028e2086f704f4474843d102e14042b58f2f1e661e8a17fc4050fb50bae175811b021a04fc1b1837b05fe14042b585611c423eac202843d1a861f6a1bdc561102e274c28085f686c709a407985f104ba3df4211841f0506003c5ff42eb823604fc2d782eb055208ce11982ff90ca214427c84051e2508ce6ac840504650bae09f85af02360aa445488951d720baa154c26901e60aa42f842eb9ab2205a154c4230c95) (ReplayFast.packedGroup 6 0x339a51ecb8114793406026804b050e3d2a67fc06b00d2013c0268d9499eb01340258cdc99db01340258d7299bb099412f46ab8a161aaa66bc4bf02de39d469e4cc18a1611e258cc449163132de2c684fb081e191a656c26703ca07f4130812f00ed324e2ca8a9f897e2a7a3b0c409080a1d82646c267191a07048034c8d803a03dc7f94c8b889600640e2822706fa0304673838501ee0ce2635c04d009e0302634c1c504ce01840fa4c6184b2157262cc4090c8d30fe17488e897eb2a9c5fa8ae29827082c2774c05870a366256dc311062e2b6a601c32b09d92b6e56d8ade97eb0c4456f4b018ce62c042a1846691e313fc1db48198f4a23c40b6881890db3e447b3886c97e7150c1144bd98ace132a5e9c0f31de92f2e1ac839586f20e52584c50116112e2e0e28bcc95b72b6c01c8b8a935726ac0538744976b10ec699474b814e1d2a5d3c54f0b4a218a3b8c771014e28aa5c5c56719592e1e2b38a2c96ff15fc12444d989f60c7c20084d896ef132c1dd4b538a1215d622884ee891f15d42474b4b88a22cfe28b84ee965f10346824b19840212ba586c2071bc92c260b883b695df2e0c727433f899a0c7c19f8c90958b07046734a9f82de0eda549c51717952a36286847a8bdb17b400e48b9871222e2545c331182529e62bc842b0b9521260988848894f15dc28b84a694d729ac59f8b2e94d729ac0d1819f185129ae61081a9187d003e00d8013001e0024134900686a715ac280835294c7106c70e4a5f9e1a09821b5c509038a097c12d8559013a0dac2794a558a161202529c5250a520e242e5419d94a630bc632819d188d294e52981ab034230ea529cc27034a307a512c41b194e196c51285b094a3174445485ca9487158c20686468207040c08080fd170d040e5bf810317b128f651e8b7694832e9407f8bac947b2ebc07f8ba6945b28ec516880a8f2f1ffc3d681710f2d23f60b5816d11f928ee51d8a3d0ff9203e407889902d620ba407c16f02da203a51ec4b3100928ee25c84bf150d28b654784b5152d13062608a8e8393146c0e484ee944309b408f4a1f870637a250bc3d701f1060623a8180942b0c741f94a138732364c1cd837906e908060ad820103252526282894883170cc40c54a0b84120662503c26507ea0fe41c182cb09b63fca1dbca070a6a0eda503cf9f0b05186e2b2861a830300e40c04a0588a60c0c25549ed8ac2316429a85331d9d27962b685150b61274e2ab83f507f20b641b349bd8af2171c21089b587060ce24cfc33707e5265e01c87a8930f15844da49738916121c63d496b900e254e27d87d692a313fc505494d839606f40104125824a012c69542fd858e0bf24a5c4e91aa9252622584ee924311441be491f81e6156c12e491d880a3a32082cd8719fe041248dc4070c8d2446079890b84d20972484c31d09d924160538d8691f30c3464943c1881a0f02477cc8b0b050b5613382d48ecf0df40e28f6c86fb14241be456980ba15a2119c41304651d7e3b3875e91db143c73048e989f2372a1b4c26706d121de2838d1c8223104c08843718a1a21da1b7c3710b4e0dba0eec8e903b716440ed81dd1f5123a632385dd0c6233f47d3829a91cf15846d048e5842201da46dc4010bb9233e2bb85230b91232e01b82f4918b1724102806304be027407c48b983fe04aa454c28104fe01da451c13b081210d244ac4c3100d223654d84fb141d221620d868890d7012c02783f88bdb17ec33b400d84d2012c026806700d217b400643ab9fd6007405680ef075621aa440c48108f6113417a464f8c9e101420589a690ef113c0ba847a81e303c4056812090e70c7c73b486f803a03bc7f9486b81720282434c5811189192e094864a8cbf197c73948658afa39ba431c04b009a0982426c59f0245181e3038a2b080e2782303c405081627da029c38d080a014c1a7853d0c0d1ea602787a8909304cc12e4841880a10da41ac5fb104904460788110904b0e9c6e8481d9a8a0fda40dc1f903fe13ba330c44b08f61984404c03908f11fee2ac8157123906ee00b81ba8f530b2c00e47a18abe39523c9c2d70671188e31182288ddb159472d46df8486034412446db840e065236cc32d06d91b565a58c69061a31aa368c57f0bf6157204cc099165a380460f46cf944228b2364c7e9055a1fc2362c30f06362d4a33bc5811cdd198622584f31a9a11ea2fdc2210cc10f3e1e783c50ab902662fd80988cc3088c00e46558412065230ec56b0db507ae2b581ea8c23101c1c684368bf706a40ce8b348bef16041d582230ab9179e20c8ad88bc302f409a45c38b0234522dbc05d1b39026661d8e011689025e04b80990ab916d606b81208ad3105406942db87520b6a01fc03f080a184226ac7f9030e29e2088c3af07e90046137844b0a12071427784d5002203cc2098c0504be082c2e281330bd900462258509038a13bc27983850b6e0ce416584790ad2112c28481c509de13cc1c285b706720b5c16584790022332c02785c30bc2146c24b826f022201dc12f80bd0b6917861378d990222097a2e1c4d50ace142413785aa8b6f13542258509038a13bc6b38db68b6b30f41ea45698a2e132226ec5c30ab9044613780ed022201dc0ff81f289ab112c28481c509de13cc1c2804f04de13542aa856901e6104c602825f187a137437645698ad2))) (q (q (ReplayFast.packedGroup 6 0x1ed62b6856f0f690c3e581830f16cd2ece6188bee97373864115853f0a8a2e6a5c6c5671f9a39c2436c44f02a611ea40cc86d103104065c6810101fe2eca5c6caed01fa2e3272cc04b1cb13b2e2608ad29d773aec5cf4ebf973e038475dc07b181d13062608e0b82ce271426187fc8983273c260880a87830f040538e0a87d70fac1c187929347222c10789a29d73099c12d4eb1841e22222f6c8690bd93a8e2ae8e95875e0eb400e4e3b8ef613ec3ab411b9332046c4d04b1d9c7637da058cb1d016211fa749cd7d070a0df2748c03102fd3a0e2038f609d032a844878da3148d39ee4ba8749027626fa73bc50908b2070c2774dfb84ce071435a4d9d8aca10340538dfa99ef36741314a83950629ea050c0f7075e028220eccf7083a2ae2623c26504b5208e21185ea8d031a043d7816d02de208a4b9cc8912e6311a73ac06b066a0fdc1fc8c3d0aae13d2631c21918c5385e6ff8aa09acb385c6b282fc9cdf174413d8cce955f07144a4436d9c961024557435d86e60d741b64e6b80ba143c75f4e638a0213fc4254163838611640b14d6f9ade38b2730c56f1c7138a62af8e289c0f14e470348a38b9619bc20c88a29cb7145c08b4671897a13fc3384e57814e250a2f2ca3f09f6277a2ecc4bd0bca176272ac4c916d139362248d989c8f110c2474e45870a0ce271fc4fb119938f60b28b4c9c77146c08b4e2399e202c2710c4091ff11c86202872082bb15640ae4a1394260dda4f1c75b1b46278a70ec449099138365408e470efd382e6b7822c9b4f1dd447d8a311de62a3a5b1c4ff1c1528166f28e0c8447088c6d345d9880a3d02187c30f16c50dae133836a868b10342ec42c3868a0b0a229c57d08a5129e22884a6839311540e4494b8afa281200ac3851295003600a800c8c1f14143074e1b8b163a4a462c2891189014e2b180528a5f163c297486f84d221ba1b0c04f06c11fbe2b287ee88bf163c22f4e198ac63b8a4e0c4fd1381189627c86248553010c154400d800a003236cc4110db11a9613286a48d970ffc3654e15884e3c6a600c4ed09e60e1c6004e1382860ad214fc29f054e16b26e1ce1518f10666103819895df101c1748aee8ce3157c2ee85850ce214d46e1438b88660f841c5831d183938467358588821f043c7224e0d998a00821f6c55b0aa63f4c1f68cea9bb7143c12c8ecb1fd535e62c285830a76376a6aecc3104b512962248dfd1aba1292579c18f02c50f8e1cf8d7907c6028c5794e0b88163cd2702c50f0bd138062b38e0c851b0a346f343c1814e0f026ffca970a2a2a6a6fcc50318b137de27984ed040a14b26f7c1cd02c505761228247040e05720cdc207033537ae21d8da498ef158c63b4de58a0e330a57ec275043e2bf26f0c56f0b090ae615c8fd297c714145f14dd3884237461d38ab897e714040b886730c422fcc2324d91887214d46c884ee995332a44d882e513bd32ee2258d730a162f8c43b803103ce017a45dc49b141522e629085c6916b12cc2b68cba8573174415c82b71172172217bc0170036255c35582f6916722ec45982e91169373e2068e4c9b9715dc2e5402f823e00bc08e4dc1806a00c409044638bba14ec2314dbb84ce071464580111da9306e60d89ea9b5f13cc0fa83851bd536b62838e1a98a311646b94c238a12071413381f4968319cc3108dcf08c9261e27c898696572cac6288c37033e2dba595cb2b168206b46114da79dea2f3413a809b1862092205dc0bb043e3a026d2c2e906b5368629d8cb888a7114c18184a48cef08dc0c78677059d2dfe2998ff88c5b18b45bf4d9d9c7a096a095c04f070604aa5b8c9eb09fe296232ac65509dd01060208b709963140c02a840f19613666286847e99b7336c1af4d95815a2f226bec509038a13ca6b9c3311b6133a6283850f004126364c690031455023e2c78563011d16de28785b6848715642a88242999f09b415d484d8b3a2132608c5250a5a0e142794b75809209a45ba4b7b83ca30425bac05910dd2dce1958507022d2dc60a982ce96470de45914aed9afa2dcc5bd839900ea33a45768b75199e02045b8415d82ba06525f1c44b08fd07e60fc8be29a6b07fc69a4b7b96f602140448d729afb021c0418d739ae62dc25f1c1e304290b0e1618322807b00f403b42cf859e2f8a6b9c0e115d9356678f804699d303945ba43ef87de33a2248c49709212f4680c8bd11f6d34fe28084ff109d30b61e583c30ab9307e65089629667099c59948b193161d0405388b0983b10541b640b1806e02c2596cc31185a07d20d3c24d15a506860d08c2f188e067c5ad41a1983a069c0d08b2c983b307c0d68b349667339c097825a965706840d38b309653157412984f294d7101420486f68f8710b440e8076834b29ac5948c1d034a29ac5948c1d16551e763ce87870f852ca653581ab035a068459941a5834a2ca25b1c31106122d8a695c6dd1a561bba698c4ff09f61b9a375c58b0b1a1baa66ac40b1dbd0dbe025804f08220fdc0248015000a33547228dad06dd2cbe0538b2e9a57130c3614d258092013435a481d80d6019c027804b1039348e024804d0b36167c0fa4d1d8a122eea662c50f19893456027804d1bdd344e02a83549a2310247764c5398a613c235fc4b106261afa60ec1a7035e06b460e4cf38a1633ca687c21f10c52e06026804b043e) (ReplayFast.packedGroup 6 0x1bd620586f4894b129425b4d9f88e217b26abc19503f607c257ac56d153112e63fb84050fc912de25b87cb0972271a25bc4c3096e2012252c4b1098211242528a8d0a1a11e410f8f36853b0a746cf47d1896211e466084f70fde193e32784c30a571f443f244a5894a3d0c26084490982142c7fd856702ca13dc10f882502321fba252c4c11e86142c25881c70a560b7428285a709ee15fc1828af5094a0e145a18113073a04642d48c6f11c6291a295c4c11e8614147a28d570a56064410f86a29e8b130425884490ace2bd410f8c2c9e8713042588b4d089211e47a18d1900720bd27a1c4c109622d340dd8d2b0982159c258844908f22d3401c82ef0bf615fc00e886d185a37f27a0c5d31c093cf62b3844b0bed3cee099842c8cab30c432a4eef827618423fdceef03e5091e2ac82468db7156436d42478aa2091a240cd2b0962120417786aa8db71fec23d4247848e091443686da9e7301cc0a34f37889215fc2b38d2b096217dc61680411bf931de0538c76894312847174d5d843e35743514df18816288a589c26d1be11f46202840b0fa118b658987a2825b087c13a8ef5179a04b43164f35841a32da799c0e30196091a4f1c9e311a13cbe141828500ed32de0f88e9103e51d7665b88db0eb93cb62b583fd08361b32390c40d0e4112862508e0886cb092c1b24f2b850e38ba2f8c41b0be22962793c38900ed0ae6291852100ed09f613e82b89e43101c20289d88c3b144c30e4f1f9462369c493c761081a1db23b3c2670ecd0ea6260892685d70ea41754f1d84e23642493c9230be6249c34a8621138a22f410e822902de1f2a78dc9cb087a3c566a187ca824b10540924f13830a06c2788c33709d93c2e1378f0780ba105408f4e0f8836383a1ddc20107753c060538e3894cb105453249278b0634f42b789269bdb146428d8076822f14646f68381022d127609682488127024c24e4ef78812161215cc57b04960ae23a2ca530b911d0e3a1840f0812269a3a1c745080e1d0a753c59f0b913a8e2bb85170b9d3a5607688e49d1710a403b48b98af210a445c4e7b82ca39c273acf031b0e05940518e7095630cc45584e7197923c1c70c4cab9956241a556c26f1559397610b81f087db0fb477b4b67818e03e41138fd48007000c5b34e5980063962727c0031d45376e0018e948bdb000c2f64b8d80062e326ebc0031ce930060018c008573000c15c4dc78006376a095c00302550bde00182f68cef000c33b42eb80060baa5bac00316e934b60018d2c859f000c16749978006265a69ac0031a6932b60018cac991b000c64646d180061b42302c0030c091f0e00187c29b8b000c7384a51800629426b6c003200d239600188e49153000c4544a078006281a437c00310dd0eae00183aa9ac7000c75347a980061ea241ac0031069136e00184da8bf7000c2fd436180060d8269dc0031fd530f60018ff28d57000c3554c178006358a5ffc00317fd2d8e0018c168373000c0dc415180060542594c00318792b960018d6c80ef000c03b401d800600724dbc0e906d917ce4d889cf16c6010c2f983ff080a26da2f9c9cf138a2b94674804304d226fc4dd839f117a117c59485f316b92b964e28ae5139d2f96059837c96c71d246d188bc8be701740e285f317da32844914b5d89f2272a594c50110852ba62878ce4824b000c02e8bc91a3615a4092812095cb26a44df84c106b52b7663785371ef119e62108d3a86b7102c1748aef0a6a14dc33c835a95ab2d8c727445d88c211747474a6584de01742b48121063a2992558c5071cb52ab6287805d03e926ce27c8ff8935f2d8c74549ab88a2145c27a48f984ce23e205cc1c51eda35f2050c2270172028248fc269123e08ca3a5c74b04ae062a459c3891a891d2e28383311ae613c42288be48b272ae42ab8592898b162c26289d08e8f09a4701459388220cc46b9825707ed131678084c50b1a26bc0218747120e029c2c944c59e0213142108aac898b131422585051e020e9c2bc84211ba622cc2e5859d0e9522ce78084210af20e9c262844b0a0a159c4d98b2901a237123a5c3f309922e8a262cf010842131456a859d0af203744d985ca898b3c042108b5d0b3a3b846eb8f0108220bcc209839b145a13145748ab115ba2b942bc85cb04e23c44459892313561d2c21885de96bb3c042108ad59e022b54556c5770a2e2ab42e74ad5945a13142bc8dc701a22b524cfc0031d2a267c00e49cd84d22d72059c0030165164e2c9858d0b22241c72e89cc955b3c2c143824d136722f478080431e2209c4785853f1366028c11586210c6239ec14b49b39e02010c55689b1014e1d223a5c74b13653c4678589749e1f145c4904f0d882235a2785c58f1dfa26ea780c58f13753bf621083569df710442838dd89def39241f94dd78a2e375a1b2c27d06c93bb628485ac9dd3000c6068ab303823a52771c4510a2e13bc2cd8dd6997f163c65f4c4d861a3132477c5330a7a23ba76ac1651d9935ee27d8d7a96b32c7c5ac843116ad0f8e202841b07c530661868c189c5f09a47174ed187ae0ce246dc58f11b5398610e8e609c3309bc02e850f03ed2bbe27f8aee992f145c74c4b6b9b5a155c55c4b678ab63a54581c1cd04c1217601b885c91f314240e28ad704be153c2ac821f026616b4356837c861f0c3c5b588f9192d)) (q (ReplayFast.packedGroup 6 0x8c2c6856f00ca3bc42c28ef31c7d008e2c6856f00ca008c3068e3f0b09008e032802319421a5432886931ec605940128f1901d611246cc82dd055a1e1c4f540eb8b1a15bc032803f0b0a09042218db30f0e0e7c4f5402580ca16342f2803f1bc1008e65086950c4201940128f191e4213e477588c9043a3d8c6c380230146029427c86e10b2a03ec650869d0cde1a5432e86930b1a15bc2af8bfd13ce0e7c2a38445088e134c2eb81ed0bf203aa790cf190b1a15bc6f08da10c1a00044f84f198b1a3c62012c58d1eaa37843068001004931de02483aa8f0f14342b38786860f0194183858494970bc400e49d798ee275c1ff8a4a829b05341094f1989f6102c6f04f1790be0d7c3f44f0589fa207a4b6c58d1dbe13f44b687129de7163476f84fb0bca368c3ab498f80ca263c6f0473d87fe1cf2712c73f115e24144c44dc78b1a371a52ac50b1c4a29523dfc56f06be1efa75ac26f1d693ba609b88409d6b01746d74a4d9ed2241a511c56f0b1a1612430c861145d1b6628582ef0db11f060b78f028e2b0d7c38a47bf8f8236843df48119c32394455647878086174c3a346159a361ea42db40259e42288a000c56f0b061a543398e2711d2060c27c86210b1a3b7c782802500010f662c68ff8874b1e1c3ce816d10210b160da8aac836f01945268a5706b627a2048c4fd107d009627c8ca10d2616342b7821d07623b7a000c025087a16346c381690c360b1404880010bb618541d283d9036e084a745c42b1d1539c61868b5a847f13e411f4e3d8a06102c1718b0e9c1713ec499423f847e10f46058df182ca0b740ef4dc789fa316217bc53305ed002600980088d57193c35549cd8826273205cc2670171193e226864e87170ff41c54daf880a3ad20eec56503b9128e2c684a2940f36bc27744638ac2118a19fc3d7067d21ae4358a068533102414c424f849e371a6d0c4050b0932b60248cac918b01c4462405385c6014a4c3c58d130d0bde2c88da08013002417b4adb86362b6a634c50918d136ce2b28f168cc314143304c8d99da32326b6cfef1ad9077e55681df0ad1362e63a8c7b061232126b8c50b08f523be0328ff911de0d026abcf931ee50ec62af843d18160ec42a34cd592b210144a14cc19462290c3ba4939946a1014539472d927210341ff872c927324e4201872a98f324f42028954905b1c1c204882c98ef275c5114bff85160a245ff4c6f80ca3fe2454cb3b085222a2532c2dd14c92ff62098e09139a04dc02b843508323ba25c9ce2d17263614365471d95122664518871d11f52d9e2cd859f03e12d966758b5f818e15725a6c9eb09f629825a1c62906bd2b762e8827b1b9529ae1168ca1113d27e63bc84b30ee9275620189d492db0ef427e80a716c220ca207c40f0ec6102c3aa440f881a103c4ee495f845a258425f87b8925b24b43b28409145124b6202840d0edd249e10e86c491ab24f444c8ef30e61226e44f888f9b461cca356c12f0d59218627f89dc909303d443083f70ab62122430c0f507f120c62b7889a905f101c47147fb9e4237c44f8460d8c1a235420588c68fa31f44496840b12751f46203840512511ca63948409081e24b23b0c8611276102439547518ea220bc27c88308ea313f4280895e8e531ca4203872e8e4f162c2c6896c8deb3d0c20686f48e431d844938a228df71bec53587dc80cb019425b47198ff607c2362c40d014e35c21d9c3b316c1064e03a81928d7f1724189c13116cd0c2e35f830b16be0c545b241c78d8a2d5c1898c7880cb382c224806509623fec0e3822d08922a341e0c16517f9071e2588a8d02ca08b42618ecd0f71019603289b100ca130c3f240659c1601946378021045a12c426281c7111e1c8438c41c795ba10343a187270a1638f476640659c1608b425880210fa211241e08165038e2d3427b850b0ea201947118c7713f12b762628b4302ca2b7416e81c6961f225456e49f990661ccc4fc89328fa3241c44f8723103e16343e843c19d9a2c3c1e0858d12d131de2b78fb11ef61634053877a98df272c27e884297fb3b344914b43898a157c2cb86291d9a1c9c0538f2318ed2c3e16e82e3198224cc76688cc87830f04766854512d220cc39984fd081a31da1e0cecd07821cca4fcc055014e2bb24a5c8e11d9a251a44ac53d07711bee20684050df521862068f188fa313f4390c40d17f91c7610e856f0b1a32846d18ecd1b161a7c3ba8165014618dc73889fd161e33521d9c3b30c3519de4fc8f5107fe2182327c2ef198117de6188d568a4738fc4834521806200d409144a58e421c7420488d489030074302886888a715ec3a284530b9108b61168ffa88a708241244241952a13ec501422d896e130422484a50962120411685051746396a116cd2b094a1304240864f0fa2255c6d982dd0ace11242fb857b0abe12c444a8c6f0a1a099c54681771616059416782f504360b24229894b1686148c2908677048234bc21085bb1c02105c6b180e7014608b431386290cae165c80685e498df22543278f251ef214dc63787ef0fca05ac42d48958b1a225426244819a5613043e88567089217dc28582f105de12042fd8f3681ab108406a47d1898212c422481c702ca1f427a2c21f17ad3bfe2c5858d15393b764668907063e23aa50aceff08322852166c2cd1db93d0e3e6840f0ded) (ReplayFast.packedGroup 6 0x25562818a0e86670ccc28e84ec8e9f0ab44ef440f94de13fc4fa40eb881e1d3c34a869701d517062e089b509d9229e69f88a692a3118c02680b31e220072495c22d1ff124561c48df68e1b1c34206840310a11c3638583ff0e1923564ed8a4f07fe28a2460c83f0a022662455c9ff12a1229e500850310f9224e2b08bb4911f2c8460a8317183121966ef83311bed0a3e12d828f025f096c097826090c32ec468584ec90b3016c00e46e58dca2222272c45909c921162998d7890773ce41cc48399d8e0dd2272c0b309ca0134231473d963e1cf460347bf81e6104c1d6833707f11d4603a8ebc8e23291c73c8a3e89cf1d4454744e58a4a02cc27384e500d21c423c3cd2f038d1d762c58844888b111427f8501108d1d4627f8a0e888b215428189d8829f11140a7474d893e0c6239ec30d18111cee2b08ece8e4315e428e889289eb0e0427a471188ae118c66f852c8e0f0cbc6d846ff870613c2159c59d05662882373ce6310f2140c4fe46e58a022a3a371c32f01811af63ee841b0fb518265dd86088cdb15bc6d0460988a20baa2fecc2d095503fe51e8af1061a040c57685fd01fe2e92175c86505d60072188c3170622319a2fecbad061a2eba244c20111762522243c5fd16690d2e1a589ca890b1214243848918f912166208485189117f662083111889176e60884ee88c713bc278804f0165117662f8c5d061a2d121f4c3e90ab90c2622e830888bf1e843f442a383c60a8a184cb3d166e0c2459c445d88ba0c5c1888c4a88bb3134627431595f22bfc1848afa861f2d1c1848b4886170c2c18742df85be117418d831516a111765ad831718e9071e0e3845c8633370c18c8e1f16ad11765ad8c85062231ea1a5ce7d13a10d261c68a0e863331c41848b5085bf32145ab831918e508fe2098e0081d703ac4ea874c836f1be41ff86f6829f1cec2018982820f17cc46040438c2219b465140018002010c4b440a98e66250c6d1889e81232c2438340438086000466a4043800225642c6806500863fe40008fc08087000444f80650002010c05489170122035644789428123162434f86370d2a188428589430122227a054c04300021634032855f0b121a5434f86210c8e18dc27b84f90ea224544aa889911aa24f4048ceb51d1a15140518e7b0451010e00087d100ca00042c68e0b1ff1008e37f80a70fc500060008023120e15bc03285830d2a1884010804306be02440008023120e15bc03285830d2a1884021835f0dfd024648287e280871c446d18858807701340248d288047008c000856f00ca241c10e8e7f1c71008e000856f00ca008c2c186950d3e188431b803b1cea241a01dc0010ade01942c186950c422934048850d008627cc4ee8405120e3d8c01d81650b2203543c389e880771b8c2b78fb10076163c495404380861644048850d000201944838f6302ca179406a878714c1010e0008043144e102c05440438ade101c02180a98ade01942c186950ca200044838fb1161e0b8c262404380ca010a048c0010ade01942c186950c42293404889dd0152241c4f984050dc627ec2b780650b061a74337821d08ba073c08340a9800202444ee856f00ca160c34a8621149a08fa048c0010ade01942c186950ce61a5c0488a6d144e13fc174840b08c5024600080910ade01942c186950c42293443089071a621644203856f00ca160c34e866f0d2a19743108f631b0e02940548bfd036e0e7c0e7861b05be0d2c1a4814f0bb621040f686091b09010e2c28341008604fa048c407000215bc03285830d2a1884526869d0cde117c57786e701223b7c483445f8ade01942c186950c42293448386e50ade3ec401d804306810ec620980f313a508fe48389f3080a1b8c4fd856f00ca160c34e866f08be041e5fe81b681232ff44dc403b80ca160c34e866f1dbe1e842d48bfd14fd008e4ce8001807600042b7858d00ca24b401184fd12da207a01dc0010041008e4968584800301940488001004608fc083856f0b061a7c31b869d0cde163401d88f305531c8c09d829b0116210201dc5670a1e15bc2c186950c423d8c6c3890502ca028c35e80d50ed6104401d8f4081ab0e7c0e7861b05ba10e423f403b8af2143c1d38411014203547e6832d003a016c1788a130075041e133850f0ade160c34f86370d2a17f44968a290eca237409d8f631a1229d40b28271041a07dc028805b020e03a46f98c3d0ab20bbc5ee423f8122008c15480650ade160c34f86370d2a188473a823f11b90c1e71682ad0146299211fc50f11e60c1c4754001800208fc2b780650b061a5431083b11c8224146de43b18ade160c34a858d14861614660856f0b061a4c2c683b1043a1c8a000c23f00ca163471980011bc11c76026804903e91b866c98b34800312940008720888b103439e4091888a0194048858d0ade160c34a86210dc2368445587bf10751b862b785830d2a1884048858d10721efc453444580ca11142b785830d2a188471244458046019437082a908891b862b785830d2a18844538f03088f059440844458a1e264c1838990847f15bc03285830d2a060c011823f0e390d8621e8c0b1be2389a154c3a704660d841544307873e3ad207dc4430a2a123a075c4fb0eb9009610e8f008047008c012858d0ade01947788307131e16146d18f1909fa1c22012c0210047))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c2c480eb05990d061a082cd0b3a10846e44341859a108477042cd91de3fe42c7858d1ffe1da41a0427596fe16143d0858d1b9a04fc3b7877c848b13b41f585ce8487063c124415d8aae0572111c6950b0634f457a412d8bca148c09680a71c7504b62f2866d0a4502a60548003048a04b42868eb705ba09b458f821f04ea3bd45e980e904461f241ce803f0b121a54328865d077228fc4ef8caf1439088e2868eb712ae17dc2648a8d0496090a096c0a9048a0082054c12d0a1a0b342248d990446345c001857f0ace388c6788ef5049602ec1e280f901520362096c2cd0892091409680028163025c05842f584962bf2166c22300060b34286826b07d213245968a8d0aa209d41258bee859b088c1228003179a3f744ab844f08f9088e00185670446112417a826d068e14340fb8d9900ae0b321a3c24500420bd600182230892159c1a3850d04d607dc6cc8033059b0b3417a412d8ace04b21a3c0030ace0914111844902590bae1108af2857f0bac00e855b06060f52096c21f104a04b2123c4c91519088e0018223068e132413680bf028a0afc12343e989923adc0198880844709141118002848f091c23d42238b0209942ea850d03ee2f340e0850d044609946878275043e159c2fb849d15de00cc75b43c5817e039a122c00316d213242bf83470896159c10f82750aba0f1412243478496000a054c21f07d23bd2021c21f1049009648d879e8007000c0128043000209b43e887270e8e0d1c2e8823f1fca02a21a3c00300861d1c3e88b1f068d1d1e70589688e4f00940218020868f1c9c7fc4043963e000c5f182dd00860d1c2498b68868f1f444a1893312b2253c4b8865f1e5a0d1c3d04493891213242258b39192d010e012841317c609a4008889c8007010c24980030ade2c7c4d687468007000c012849310d51d1e295896b0b09124e01280110007009401080430ade2c7c3ec800316d2122424984c88007010c0018b1f0e9d000e00180250ba614142b387468fb3157c3ed88b68f7f140c3d0400380062c7c2b785830d2e010c2af87db0fb1000e012856704da104c2258be318d603cc3df885d1a76000c55983c90ab922de2c186970fb31fb446d87d68e9f15bc2c186970abe1f6c3ec81190f410b065af88eb11b6233207dc8b91425010e0128bb500022eb45d28bdd135a2c7c2b785830d2a09bc10e855f00860b746cc84390ab21544224868d01f609ec2e882c081f72c7c2b785830d3619f407d839f148e22dc4ef40fb94d2298407d8a5c80872c7c2b785830d2a19443a7804304f610a667685d106ae29e40a2842911ca39ba3a7c74f13d5010e58f856f0b061a543288bfd169a046431c88b7055a293c4dd8c1b00860d5603d8354916f28a450e88b71e592d362f282ad16992ff653482ad148d2f760128bad176a21ae00084130a1a09bc11f8d2301e63adc4ab885d1bb621aa5dac02500222eb60128021004a2f8c16e8ba5163e2eb42b78583161e1a543288baf90b60ab44334bad84d2104c44ec7bf01e6232c44e4b8f971e23725d2cba5163e241c71f858d0ade233446e840b0b092e962b78b1f11ba160c34a86510c1a2f8c16e8025077214f4008860d163e3fe45afc81f0a0623323b7c0a70cdb35dc718858281ab14f47fc40a9963e3fe2012c0a91de2035458f8025147e179451140258ade035458f80250b061a543108e3b120a148a012c0d5163e1dbc336856f00491dbe2b780d5163e1dec3b7858d1b411d0e0538e2881ab1d0c06a889f0e872f8c5a38743163e15bc2c186950c422d441af8b5790b624143894b518fca241438047438ade1d0c58f85830d2a194445e88cd103e38f446e4743968e2f8a394c5830d2a18841af8fb70e5214fc2c2438d8abe2c7c2c4869516a23d7431c87431ff216344838be305ba23cc391881f119a0e346894b518b2223cc391881f1bf22332336c90711ba23cc44f858d0cd928362c68a0c94db050c5364b49866235f2503c267038a281a5a3cc690066308a3a1c4c50e863fe222fc5890d2a19443ed845e8927159c53a83a70842124c1298ea28fe315f46e247d98fb2236c3f84b0f82d63d8a22fc6f5161e117a59ecb3d10950d761988dad1bee0dfc1ae4b45877227fc3d08a4691a7163c4694895912a191a59ec71310e220fc7778842831b30c40c68e5c967312646658acc893b12746f9447d899211f259bcfc112d1209e27f8501104d1e467318790964315ac2c58d3d0b0a1a543c888e709fe1e2258fc4b116d201923c8c7910a061f4a57dc30b0be52be6438840510b52936526880a95df18147274aed8a12182253fc069042e34924c3c513130d26ae77183eb1355286e50d8ff894eb145c4a4405f8062017a536cc6b144d29962288b5f1d45034606883d4949b3ac44d0449388a2145c25384931d31290625884a7147528f6195807694570bbc52a4a278a3e147403b49518b762542509ce8b14a127fe4ef850310b526d64da87fc93f7174413f88ce93cf20cc281893293b70cc4208818b07ee155c2dd8dac93b313fc4ef49d58aae13b24e9c4ff126526d627f87d68fb71e5428187d6836f06dc201840d0fb52676258860f00c925564aa88888dab28ac17489f686231054735430f8daa0c441874993953613e4547498f8efe1024540498385e211fa4b6c31f0a5d040e0818a4115d9) (ReplayFast.packedGroup 6 0xe341008b528d9b000c5e146658cca2032262c6f509fe14cc17482e50f6213146f0467184e21d9a332c55f0272386a299c55f1af214d42998d328b8b13fc33882e51089164e58487088a63140427f88128a53029c288ce290a6614fc71c445588b622aa1eac4591bdd0496137812485d71154175433388ae0cca1b2c4570e0d0cfe1ff853081bf163c06f42fb86860cfa0edc59503b5093e11f899e814b1d2c2c940438096093a012c0250086000c1f583650149010e012827b008509fe2e887208087009400183eb014a010c2e883e9042233d413f8e8b1b9509fe012800307d6029402185d107d2084413f82fb0af2294a17dcb3b004909fe021802500060fac3a980a48087000c01283eb014a008433280250a2e000c02183eb04fe1ed42c186950f2a1ff45f987aa84ff046400186e704fe2a7c4b08b0f10f109fe37388fb10620f52021c665000600941f580a50ba2104c3668511008615342a4854b05f609fc2e283f31db60e1419d852900362f9c26584aa85f7174428880430a920bea366c003004a0fac052866504f6147c2e8821507d11996012827b167517e62bc8ea08be30664263821503390fae2e8822d00ca28b452085770a2e114410085c9135613bc2d08b0c814b009405283eb04d62e0413e43eb814a009400185f10bf226d437a826b0ba209ec22983eb07b21eda1f5c9b50ade160c34a86f50abe19941f545f980061e9c37e8da30fbd17c600180250ba20294135827b08a62c442f88a9f0006009405285d104d609ec22989070b1a3d745888de1113d17c6001826b0ba209ec2298b111ebe25845118a88895313fc4664453838a0dac5fd40a5800602943738453153e11ae584879488a73d743d586e7103e11060b689ec87ab27b42c2816d0b1e205a052c02507aa029221fc16b10f10f561328d0f04f9029600180a50ade2582052c7fd11f61b9c3948878804b009405280650ea6000c01280a500ca34ac0e28c69001628b422889211d260ce46f684db05db03d466e40a585da02941ea838f153e20321c7c4ff14210bb6052800315210296001802508a61d4c1ea838f162234f434e866f0d2a197432886730ad6051425487d702de350c713846b168210fc22089f313ba0bb405180a51c12175c3a285f9172512a65888d3d0d2a15ac2c587270be210f425445f19a7a1a542c58727147d0e3e00189fd00061fec2b58a6f0be20e3c36645f1883217c4537475386d2308c02480570c1a136c7498559016603bc56b472788161c9a3a2c9e91e7e1f3a229cd3d0d2a18841ea802500061d143a78452867335f4749833888a71e8422986f48e9f26d458887c11716274a3a2c0030eea368c518472789fe3d3a33dc2e911c10fae3fa87d506b61f8a1eac003178e23341f583d48c1b071405c8cdd0ece0e1474a45d58a1207141be8b331bda176a22fc2710a261d9a222c8cd07d723cc1ad88dc87ab000c47d4025800600941ea83eb088a229c1168b09153e1e62222c90f07d700941168d3d0d2a162c1ea800307d60d4c22287910e89111611683530dce17521f5c3eb045a1d3c69e86950ce618321f5c22d0ad6204c56a881487b713fc2228cd7014e1c221eac0031522009411680030b1615ac1ea86e707b616121eac879045a0f5422f43db97a6355a1eacd3d0d2a18842b5858b1ebe1614222850311921d4c0b58e84804b000c26080248407080c548438d87b621e2012c003004a000c1c6872707aa19b41f58937161e23421f5c2e906b636a447b895d168619ea1eac875109e0d6c42f438d80060f5469e86950c420e3469e86950c420f5443c87bf07d51d3e3c8858b1a7a1a5422f874506a61eaa3a2c7890f061e2c2058f4e8e4f23fc4b18b0f10f919b658488e08c1b36a446e82e9119917de17488dc8bab2a7c3d088150816204a24ecc931eb900963c8855f08fa162c69e845f0d2a12741a980250f4912763c7882f0f1111f63cc880116121eba22fc7f30fa6101c59044538f422a7c7ae43eb91920d7c497438d871a1e821f4c145199d0f563fd8c930c190e36280882709fe1f04409419f957e2b0c0cf8aa686170c2c0728d8a847f012c02783f6825b241c0b78802808709b4701403384de08fa001c12d0892010c6cc850d000615fc0548567043e099c066803307d607d21a0c40b05c60d0206ac26917d9010e06a8021008503565f1812d0a0a010c0018449163e0f5416e838d007e03521eac517167e396c1658ba9119626f42ce859f0242095c0e98421143d03562c486950ca203545a2438d85ba16544ff85890d2a19441dc839d01d7087c3e44043825a0e340018b1f1e4a11242b3804301d50e365f1812d00060e3428285670a2e396c16589bd0b3e15fc10f828714ca39b21c6cb1f0152162434e866f0d2a19443108ef117c60b7422f8b45071a15147db8b3c825b0fa42868eb7025a0fa428683d50152000c2b3826f0af6087c5f680cd00ae0fae72881f687d33954010812c87ab02a458f812d1caa174c010826f047e04642c486950ca216a42868ff9169a0b7475b418d831a17da102c513121102de2bd821f050e379c2298745016e081467b43c58a0627aa1a3c57b04ce0a1c5d98bec8683157c13a86950b0614cc4bc42758ca22252096c003163e395413a8ef1025a0d02166c2871ab909d60968ef104e904b62ca812c81d7)) (q (ReplayFast.packedGroup 6 0x5ec1728507004610541d48047094e06940cf82aa894f1a54328845b08fa2b6435e89c90fd911166f68402856b354c13c82b4829702bc593403784da1564431845908ae2dd44378445006e052a222c45908ae15642838415188e2dd4275837488830cc411944358a0e333469a832b183a0b745d74091961214042c486950ca209b41c685070806144c6f68435056a09c426d8c050d160dfc367866d0122307221ac507199a34d41958c1d05ba2e3a201c50717d613b44a68a3c8747141c21686a118050e3620a83311b5a2a2c079884911650c8679888dc85cb116c01281650236162434a8621088a0b941db401b8036399a172c45b0e9d0a3e0b282711b22119208dc17b0049024616e8b8280470a3c22d80230002046c0488f0f1459024619082e50882008c000828f023602442588507071a2d2c10084a6871b12cc22d89f910fe0e8c52e411b851e116c01180010882046c1728321071a0f4c0b28203043a09cc6cd80870c450e8e2c784031f290e3622d8f0907190c86147845b178d046e147845b0046046a172c28f08b6257a147c44100460004190828f05ca3d8c0b283ed0ade160c34a862116122d5a1bdc16507d90a3e172856f0046160c34f86950642110400085610e46374c147871f18b623aa147c6370a0e116c28088af103e099c0e2828f11e50b96011889f16120c8400084410e660dec1db816507460fb4415840305c90fb62838267038a308c02d8365009234ec6b6812f17fe289c19584f085cb2c24172882a87472c24011800108820e8c052882c87472c2428880a7014a20a21bdc02316121ccc000859510663c3c4b28ee50d2a1884328846112850c86011800108820c841bd83a31ec605941e9853287471104011800106420dec2b780230b062c2434f8637000211047b1816507a60e8c41f81391b690f4e13381c506d2308c1b2804900b634ec6b6875119590e8e584871286f7243c2b785830d3e18dc3498ca708b60dec457813d1d52083428983691bf639dc748437b8ade160c3498ca70d2a162c457881f19f63aa447384190a262dac38f432192e2008c44f8b090e66245c0008d3d0d2a1a7c31086371066395c115822f05c3086c14cc1650bed0a3e09d82990536089479a4173838a0a3a0b4c5890d2a11a47fc858f10a1008e01184bd029b116c1d440919ba60192011c023012219c40a6843d09f216340b4856f1a861bec6f0416989f2163449d8e210e5505360e8843d09f2163422083430ac20dec2b7821d0b0632e4605869502e605a417081830d1a0e7c1d185d7029a190c190437b887a13e42c687610e860fb41bd4091804613e42c680910046163427c83d3086a15bc252858487a7008c38b870507a61bc2338c02309f216342528de10e2e10d6710889687db05bc379409181222c241f6856f043a3bdc597885287db368c414409189f21634048856f043a27043878da10e15008e1f68671086a008a33dce431b4628fa011c9690ade3d8c71b816f004510d6135867b086a291c6d187808ce30fb413589070ce219ee2e8827b08a519c621a890e8a672c2444543ed87da2c2422fc45f0ce10fb640f8435120e14cc22084a50a0227b47fc816d0b1e1e8c132827b1fde17442088e1507da3bec212854f0a92018c03b45338a02129422d88e10a660b9c1d4467190b61dbc38944359a7a10d434a84f90b1615844968646886b10d44838d3d0d2a18844b487c1100d081653182051b7102961988d7d0172155c052466585aa3a4c26d445f90e21024389443588be34f434e866f0d2a197432886210ce203f43e08b5081fb1d7c39188eb11ba23cc716841b0d9603f421a445f8cca11041d38d3d0d26329c2b58ab90832341c22f8ad88ce31d84399889f0ede250a332c665125a34f434a86210b16239c5ab881e8ccb34f434a858b0ec2239c41945e79b5a2ae428985e68883116c2204593838a248428d828e8a63071478e449d803203e2220c49d097e11043eb449d893a041c0b28f63020e05944e983b6893b2334220c441020e059427f83b7097a0ea2220cbc309fe041c0b28f5d13d90f6e0b2855f12be080c2c58ba087ab08941ea42e58b1e3fe2083c10700063d7c6d3410785ca041c1168ef107b61274220858d136511062208754893b1c6c48388c70b1a13e471044419b4627721edcef105ca041c116800307b6278c10f828705aa11021edcef107b51106373849d08822c2428880a7108d1106220879e893b164c38d43db85ca041c1168025000615ac3d08d3d0a021a7c31b821f093a14c42fb879107b6204a2fbc2d51a1a0da2230c0a7045e1184715453192ee22940538cd70f79127601287390e120b541b48271041a178a172cef1093a041c11684ff16122a7c1728287043e14cc174878b05aa1f8c2c6892a893b3d7408384ff045a17dc29942e585ca127437a42e5820e08b4172822d09fe1e8454f853305d21fa2262c4510da10b9627f8f5d0f4219ec2994107898a12741728107098a12fc01280010cca15bc2c186950d3e188431b87c108820da41068d670ce20a52220c4bf102614c422046659122274c54f42e5820e131401289130ade12fc4528c550f81041e083849d0989041e27f84c5097e14cc17287a1153e000c08344c58fae0094000800309fe13142598e830d9a046c38087b9100a19944e185171482) (ReplayFast.packedGroup 6 0xa0e1a98749139e0a0c24689a9139e0d4c3a489bf080e0d2c00887bf10850d2e4df848d135214c44ba89cf1a7a1a54310834b06a61d244e5802102ea05dc31589bb0826138a315c4fb1a7a1a540c1865d08360c7c3598db90d5209c42a080e9193e3372271c8bd02ca0d4c3a4826d0dba03cc6ed8bd3156608cc49183831d66136c0518cdd1a9e0482246c53112ea22f44e78d3d069605941a9874904da15ac28589bf091a008402e89b11b5e3b141cf80a316f226ea246c9bf0a161a5431083530e92273c22583eb13763aac102434b939e000c1a98749068614c44ba8d3d0d26329c34d867d0d2a060c328856b0b5e26fc31584390892112c4e3834b139600842468a63155a35940da84e28c570d4c3a489cf0006142c4df847f13620b7480682ad014626ec0a28e088b270bc45f18fec80df142c302806f10dd14c64e78d3d0d2a1a7c31b86930c5618843e588bd0a622e5449145318d3e18dc4df86950a6222f43e58567052216bc2e9862106a61d244e78593108609bc01989bb0836087c19f89b08b270a442d785d3139e0d4c3a4855f02d6083c80c8fb704e2086c1348a051c5e096c4d489bb036a32d2298c9cf06a61d24141c28307510d4e1a988bc89bf10343b74353939e368c4d840a5889623b42b38267014a07141be8d7d0dc635b469d8c0515ae19945998593194a1312162c50d08962f8c00886e7168d0a0e2f989d1138a22f42b5822d0b061a5416289c708760a0c26f89a8858b17cc11689d10ad6160c34a89c5117a0d4c42186dd058a114429889a900ba1d7c0b284ad014611047498dfb16c62f22298c9c50be627441a988430a1208b42b585830d26329c26f85310881137e27f8f14858b17cc4e8856b138a22f45ae8f1a850727142f989d1117a0d4c4218183090610ec1418b5d0696272c3a584df02ca0b12141c9c5087617cc4e888bd06a6210c11686730ebe059445a84ad08ce086c05182dd05aa0a0c092475f80ba308a3aac6510c42290c230c40d08c1114e00884528ea710740b94353845a0d4a3a8cbd519651d3e6b880028e970194729474597da0a1c75346fd8dfa2662121c55b0aa6090a3a1c867041e1fb239cc267038a3202395c17702ea00722f0c1430bc11ca62ae8cd9013a265a110c2210f3a22b40b5883c8d5f215435788d68e430edc655471b806e00021b9c049009e0dca38bc0650ad61612387c945080a256a1aec4110a0e2d241ae44dd95ae15646be417384ce159c052844b155e071447683651ada34ec1058ad7166605cc65284dc840b1a54349865d194e08121c6c38d19751c2e500892f04e625f2384c85b041e262203ac075042d192e3258df28e0f2e6457b830d172d14b61bf852c8e0b08b434546fd8ffa083c43c46fb8276210237ac1c105d51bce28c89488bf7193c6ca86f0820304045ef8101170a2eaa236c56705de0bc423685fa889f255c22745fb8bf617b2378c371003a05dc355415b82ea056a227c50d089e05d423f46e7814a281a368c3310cc11b3e22585da8d9b110c25146bd889636b2350c38118011a362c5858f14b519de0a986548ce310546c4465f8eee197c47f466d85de0bc42fd465f814e28d2321ca2d098e30a2316c2671cd9188e10c84c1099630a2306ca810bef101452245f18ff210143f345d79a3616dc16e831d0cbd0bfe17f87dd07fe1faa17fc3fd05fd14ce0b789248a23083c40f416d82da349c3ca416d82da05c43d544f590720e6a253c4511bda01dc27a84ae88fb2a142028a48888f23d420288de888b262c2028994886b140421a414b84da05140a54441843e0b5221ac1710e750d265408349139d107610f828705a90e962838ab906620b92110c45b0749058e6f68bea808f013402481f2805b364c023802d06ed056e175822102b6058a172c91509d905a601b802308b605a41728bc7086a257a172c2e502d10cbe197801c87d7100c1c6416988b6132c0118169083a0faa21ac4471d99107606d80e1179105a60b480370002008c201841c82d3116c0b483a8883b00dc0118001071b09a4220855707190fae02e8431083905a62c486950ca20fac0b4850110ce272442d41698b121a5423481691ff22c24469443181c603745e444038a0e105413484031df2110220ecb5b00f22e7a201c0f313b50fae33b8b0906410f6e1d3841c806f00dc20184bf08b600945e383eb0a5626d41ed44038046051401b845b08062f240518bc716c2257a201c03705cb12fc22d8bc712be3c243ca42ab81de02b408e419d8a0e0cac1bf8c1c824f141c432403780460b9420a826d006e17440ce850f15d2049c73282aa8747105428782b5824e09b42e88e6515d20aae2a780638ba209b413d806d00c63f4c79385c8833b008c0a2803704f600dc2e8802304da0aec10a81ff167500de011814500460b9401b845b0339067e3068dfa833b0174048cbc90996037475d4037806e008401140378046051422d817b05ca141c01184150122155c2a58451006e110414e84c704e209dc2f88c2f08fa2064359841b0c590246172850701222eec67f409180460b94048826d082a03b40ea82b48123008c172844505ca008c136838d0746162434a865108b605ec26384031416067c0488c0f185e321c21a8819033a10c423e8f2d0f19067e2c4802304da0b940a5838d0806144c505845b098e))) (q (q (ReplayFast.packedGroup 6 0x2ac417f42a98642237447d85890d3e18dc34e866f0d2a1974328835b119a22bc20280db05520c8e0d4805d10ee23aa190c8dd080a0c8a183c8dd080a23ec01b822d06b61624466830705ba0c84191c9071b7a0f62190c69d0cde2374202850715261144487820507b623aa102c39f04090c1e46e88fb006e08b42c486950ca20d6c46684051c222e3c6de83a70cf2114417fc5e7121d0ad6483806518150ac617a8036852703a41388df482e705cc34a823994d61622054cbed043e07340544173847223ac479817311ba0e7c32e859b0ca22e3c16e855f0b1e00fc0d4864703e6207c47388fb0c1e12c42cf8daf00b20a4c1b289490b7a35b2149cd4f17c508e60b985d10472100c00042399e5605ca0f9c9071b7a02b478241738ba223cc4578723027623740b9822d0b121a7434f866f0c6e1bec045829a82e722bc391813b0da6227c00081690ade23ec6a581730a221eaa0d7c13b1bba162413888a30d3906b60c3801e835709441fb41a9873e0c1a0d2c05703e505262b28cda81c7104c1db40db8982035c0bd821901b61bf443c89990ffa23ec0b58f630c8625842bf85891d1e0ac434d821b04e21b7c3058f1281b7130406b817b043205b406d8149103e20fc7b188330996188c61780e301ca2fdc0d28293047230ca0a4c0d70982036c0b6817b029222bc28886228293035c2608b0881b711ac3d540d7949a05ec1a98622819717445ed40b5816a032c5b781a9186d032e0d781ab166102d66368b4f035a30aa046c8a90bf102265308a7b08362a7200fc2b5166a007c0428c44803f331c0448bf901960ad45e78c4100fe310c06b8bb7003e0e5417e401f81ae2edc59a801f01b62f3c046807f1886310416384871f6a02d467085ef0292190419184cd1872020c03c8c3b172207947ee42b5811203845fc40db856a036c62242b581120bfc5fc40db86860e6a044c07b01021b845c8407f81b62fe40448b9100fe0de415a839281130c841ac8c4501b602245fc43958c7a2ada190c0db17f20e540448c4481b7036c5c88bcb188a0bfe04280e11669036e07080da80ff01fc62242b586b20ad206dc0791669035e06d80d7166a02045fc42b580f62e42049c3cb0786024a0a8c86d0741043e19885071b5a0e941728df70a9a0fdc1bf810f1ad102562b38670807f00fc04a88d503a217ec496409582a22634190892d007e2be404a82ff13ad05460a8832117a624b20a8c03f125a0ad41f58150856b0c84496803f15f202544c6803713ad054601f8af90a1e0c8449683fb056a0c84496803f15f202540a88939006e11f20a8c321088a00dc306412b825605442db4445864224b401f8af9012a09b42f88c7900ca15ac2c18693194e03cc783892d15f203cc190826d088a1064344827104be247c0de812a888b0fec2f54321864200fa1dbc0f3038a1b8a190c3b70bee0c821dbc321076e2be217fc59505fd0ede2b484050b2a237454f84b886432be42b4832102d21c3c222898d0ad212fc496826f07d603cc5bc844714fa3c1c0518625026e361c0b286211c3218c4756432195f215a419084450a56111a190caf90ad212fc496826f1702087c1db81c50c0a059470c88d501e638bc7838ddf16c50bfe1908a9f05fd18162ca8720876f24b41378595155a09840b280f3076e0c822b4c92d015a15a22f8ca33080a29c225fc4bf0c1914ae303898d125a09bc0798b791c5e3c1c0518271026e0a5c3188621045e05bc2f844bf845a24b425f8119015a05a44eb44bf80ca24b430284bf00221fea25fc605097e14aa302c06507d624b22fdc3eb004115a6518840514dd13d602c82f106e90dce1fd8595142a2792188ccbb089635cc0e18b1b05e2376a140c28114f103c652289a1121a25bc3bf8d6b1501036672f890c815b004404a805d082a09bc28680f11a360dcc17780ad02422044077872a815b14340788d1b05de10541b980ad01b103c627a80f1082a33cc02e826f0de202b4077812081e3025420a8cf309ea204402e841504de11d439580f1062113d602e84150a1a0bbc27a40d9812a1cac4084095812a17ec23a85691d8e346a04ac749082a09bc2868aad1c3203645e48f07012a052c302847f05de1d2e0e0801c81b314342b380d88bf717ec3a4c04f00d60e642db45fb828a17ea052c01101491b9e40d87188dc723e460640b98ac62e6a021c26b05aa07143b380b906d60d942aa825f070a294466680428dbb09ac28481c50ece02e41b58e49070a333438c45438aca163425185431a091ace2c58a188ccb05bc6ce462b92de14c601b89608a430b941f944e382f62afc1a9c3530f2d123629081788783164c037435386a623f47c3882086a71ffc47e887a869728ac001428384da159c2e8867080c7018c45e84b1139e08b41d4806507822da2031c063050627442f983530e92273c36e834b00061204491800117c60fac16e89bb039e26c2240c269050e39b45f68f2b01de164c03781cd038200821a5c28313a20d4c3a4806312ea22f44e781651ec6248c79589bb04d22fb40aa81b51cda03bc10f857b0be6159c2af86dd137e02a40bb8031108600843e5820f0896141465a8c6113520e746d789b08153159c2404063939e018c491828313a217cc2b383530e9209b42e88671015205947b188bc80c70a0c4e883530e921b742bd821f00c5) (ReplayFast.packedGroup 6 0xddc02c832e8a8f116c2a381d101b5151e01b822d1612102229ec04d009e01a40358c528a470014291452b8af2099c2e8835704f610847f788c51d1512766b6849d04bd148e0098c6b09e5147e117840882b314240bf815903861392288c01d1a762b1227acc9519320c5c5b644f38b4e05fc38e432f809e0cba272c4ef1c8a13ca26ac7c70e0604ec3fc44d38ace19b46cf44cf93422a04743877e897f08b42c444b98b3a167c6e044a58452102213fc993111a02b47e2408d84fe15e4528808d0a3e3a2a250c4db04b902d65958bc50169121e1008bc503e10ade0cc8bc5056d12160708f3310761d3223ecbff1d71062622586e70d9d01f60c4808b00fa2bfa23dc0ef06ca379405985071ada1ab42774435887610d21c5c26f1dd90c460568310868702941c6834284eb0ff420d8658839f05bc05441a989f21c5a054c80b0f5602a405187f7123a1f92054c7ab0fca00fc405847b01521ee40008ca11d9a1a540b281a90fae000c3fe89b505d209d20d4c7b90f56368c380816907d61ff43f68be305ba073a054c03f0f56202c3f2847b0f8a1fdc6d187010aca1b0c11685890d2a1a7434f86970ca21974337863704d2087c25087ed0b1e0e7c15685dd05ba13dc23e8daf03520e2c02c80db0042106c5f1880d037602a223ec9b512a61f6c6dd880688f711ec17a87b888f71eac40587e51b461c040a287e5101615bc2c386950cba194411880370ffa1eac3fb8da30e0209b423e880d08f610541f1811d01e61fb223dc47b0f5511f611880370ffa1eac141847b9daa000a235cd6f1b0d0e362e8838c85ff31ac17f41a584de0692229c41509e9054645d8150855709a4155415d8aa205721edc40107b5111e1ff8d8c888b15ec3a2440980162432202c51916e50afe2be82be848b154c12242758ac609d21f8c5510b8105762a5815c87b713ec49843d988a213920ecc2e300c5075e20481d703b2042a1dbc56f1b3609cc0b283b686c313e41b043b7963e178a1d2c225196d0e8626a895a872b00fc3b78a288727110c6bd404380861b721c6c26b04f6114a1b1cf2f08810d76328865d03510d66483858d1db10d0e05687528197145c2bb80ca818f031c63042ff85fe0b12078c98f1c1a03c44d08883121903c62c5858d15422a6c20e80f08303112c6b981550da206046a788768647268c40642eb839a0baa190c64f0de10b0603a8667042e305c7b242bb8c421f02154ca2717c9043e087835c84fb099c7a24239840234840f84235814e02e2119c80908f507ce49f87e111b20d7c42b41e18e1a06dc38f8b0f0e5906be68c8d4d171105ce2428972824f159c764410d901e1e6c3c281710f6503f6340880110fa05ac47f40958b5a153c12d407f84ce07dc5b3805b0e95014e6f68920806b0fc4652400b806a241c07e800b055200d448382c50f5605d42258d7d04ce1414787841d1206195444f818700fe093413d85d108a5002e154800b0abe014c134810d04721a5c09380950581049e005855f02e60b02086c035120e03f648782a90896141400588eb11ba23cc102863e80a71c8c1548035120e112c28288dd001623ac1ff839f0abe23cc11c86950d2e0814328865d0582243c5c7817305ba26745f18053115e099413d8235063a2b340608a6d03f20aea029c579035d00d601a8265099a019446e800b11d60ffc1cf858f0552159c2af86d30b121a5434d86930d3a194432e867d0cde014c08681f301fa243c2e8827b046a09f426784d3113e1eac723856f1206151c22485771b96086c5b2410d801623ac46e84cd00ca162434a83ff0b1e4002029c4cd00ca162434a865d006a23cc46e800b11d60ffc1cf88cd1dba240411a890e806b133403288dd001623ac1ff858f0abe162434a8647099a01942c4869d0cde1a5432e8651000222bc479800b1c7e07cc39180fd121e15ec0b981ae801700d4483858d0016148c03288dd119a102c7fc4035855200d4369800b05fe000a01ac8dd001623342058035121e2d7c471403585521414005800302ca2374466840b0abe1b4c17f8b5f103e014c0608e5b036a0554481856d006a376c119872300aa32c40f0853d0c321a5c3298583024e0ee201ac81f00162d7c154800302ca233401c8035006226744e68dd50e461a5402a810c80a71b4c154800b00060bfc5af88f311ba233418e805300c50bfe2258d7d02ea05dc64583370039049e16e899c8017002c6e9800b0552112c369838d05e20bbc1d3812704ef15f45c6400b80ca241c20882a90a16159c2af86d305fe1c8c1908dd911e605cc4878d3d0d2a371c40f800b01ea208a005cddf001601dc089c265037a09dc12f400b81ee09942b384110a16002c0898c8d0e560a7c12b81f08227104436c832d02260e62005c00b11da3874378432185520bfc25289070b1a019420885671ff23c1470281730ba50bfe05685fa855323cc15482ff11f623741b1835b119a0c1e17a816885ff23ec4818ee50d3a19bc34a865d0ca223741b1835b119a101419082ff121e174c2c588e7103e099c18382dd171e0e9c1d2854b1e190c1e46e840506460f6c07e42ff915e23741b1835b119a05a42c089031dca1a5432e8651080a05cc6e988eb171e163c16e88e7103e0c8c0d78722855323ec1838ec111ba23ec1ad8589119a1a54328832108a20aa416e8b8f074e)) (q (ReplayFast.packedGroup 6 0x8c002841d01b508a647983950ed906460c884bf0d2a18840458e5502ca002c22582290436141433b8263850e1a8a0c8c01b0116395425b8165001602ee7b180bb016f137c39940938a0a112c72a84c907a1022e2bc80b70ace112404585171a2a141453a8acd0016064458c82d1070207343f8836f046605942588e8f0436024a0c8c579016e022c00d8a750892159c28b82631d3a167c0638e6c811710240028283016e12fc34f86370d3a19bc032801b007e06441ca8da3131204ec14d808b086d0646032877b097e1a5401f855f0b1a191c27e840f08bd02de0dd8191050612fc34a803f0abe0d640c88283097e1a7433785f3007e001405b8a2913120aa409d8391086d0aa600d8065007e1d8c29986f6816f064414184bf0d2a01942f9801b007e11a42c880b6832317cc00d803f032208b425f86950ce619440dd800b05520b9c4e484df07721504233816502de041c55886f88553151c20e885a8377006c78f41918036008c78f41598c8e16442c6845d120d02de01f855f0c8e13e433d840880df01340278db080770894581401b816e006c1348283000a15e406d856718d60564502803b01de064423d81cd04ae353403741918a0a114c0be832b073100ee1418403000a036c01d8269032212e42c94191800a036c141848918d6112c2b38d9707aa0d2c6e24159816e0a0c002801b01b631ac13480031a3206ec0ac841301e633bc6e0801c82b3001405b801b01b60a0c2bc849300771414635844b0ace09a43078b6904661b6c33081bb1a9a118c1308a5f0a3a11ec6f4401b84d20a0c00285090022038c0e28f0f009207d42638a3b049a069c01d801b17822e7c03c8b5b0056056423d8510809309a40248057057603bc07682a8816f02dc002841d01b602dc06a894d043e0a1c0f380030322309435141e78896159c06a81cd04d239b4077821f00da34042bc8481059e03160ce8076816f3cac14383f1004202b4001817504de15e406a821f00da103c1a3894d03ce02dc0ca859d01890fc679583f1162200fc25f86950abe26b432343f19e5612fc34a803f0abe17cc1f889ad082e3b6451f44178ca219cc4e48d8114c10fc60108f2b097e1a5401f855f13720fc43238e3306ba29621f8ca2f06ba295a1f4c34306b50c4e76689e70fdd0a0e002800081773d8c4a1400584f633d42e880050af229e41d188e507d214aa002c313000a02ec14185790ace3bf42e8826504f63f4c35f86a48627001406580bb050615e42b38efd0ba2099413d8fd30b920c4c675850b0667132436d428189be0ab43b541af889212d46a88478826300fc63740bb8ba215e4002800301760084065844b0a0a09ec1d18efd035e132411940bb800a15e42e8827b0b923f4c2b382651dfa0c4c3528505082e3762009cd4d09c900162e88281017600140098020811b00fc24f4013817609b42e88013082a35a45d3808c8027046c002c0bb028a09ec09880bb1dfa17440028ccf11ca0e8c2a48cc5004a004c15183328747172c1c485c88667155467b413181763bf42e885090262001466783a311ca147419985c907e21732098c1450175004e5e08024800b09b40258013000a0124279811e81773bf42e8826504f614ac2a9857713f62b742e485170d4a04c405d4553856228b426ac7750016137c518449f80ca286a24dc4fd16ae3f0224ac4091d9a2cda1d0c8a1030e1eb2142c3a109a9051e1338cd11e7239640a3864b050a09721d0ca970742061c48c813b0e6912161398637052a021c14b445d845a10ba215c58f1b55103e1228449043e2e042b3814f0bd90f461198d4c86df260c00142638afe0a1c71a404180821172122c1750de906de2f284df1c75064628b85050892087c14382450f91054e25f8695045a157c32387a10b1e29a20a7c17711da000a07cc5d10af209941ab86a504f63bf401088c5085602ee07c8f29081d02c62b380b08083132c03180410996126c1e882f502a6087c25880030a16053c025804d001a14f436382630dd609c42c48ff90d3e18dc1b780ba829f132c0a9800314aa0bc424a834b17b2063c3f840bb836e1c3480c814e8083126c24f8191031e2f642bf821f03763524697804102f20c6401880bb090a34b45664485893e1c1c24f848500f61cf2242c57f05ea087c010848487a3087c1e887c882a7018c444821f05ea054c20443d19d3a0f447e8445d843e170a0a9ca4d01b6159c10c86ef015205ac2a98c27152e06ec0a98d2f0afe11241678c2d08b9154e24184bb099231922a8cc751ce231ea2a6c5250a5a0dfc5918b1c890f2e7424345079aa6384a1ecc7431321092602a8e88824728746d1876a81933d8c4a740c5849203140648122808709ec1ec8f0f00850626133818885b30b4416c84ae897b364c75f44b58afa37f224ec4111b11103e07c800709390f6613d826d0ba207145fd876704be04c451343a9896a2efa170cb2f05c236721bbc35d0bae19ac2fa419d8a0e0cac0ce84ec86b70bfc6dd4189838a0d0c0c442bb95ae0714113825f05160aa20b3c3d91af905360b4845b007e059c5148c8f029a269c207837682cf0aec1d4816706b50ea622d83a9057605a438d8023006e151c2ec839f13d6038c42542bb82d205344948ca10d2a24a446182bb0f9905360a684bd007e17121bbc4bd1c21016620a8507183a) (ReplayFast.packedGroup 6 0x2da43078171003213140d3c095096905c6031801d059234bc1cd81c682a31b4400a859d089614145858ba301820fe42be8c608157005427480ab013a0fe204ac50502a202520b7c063073635443c3411984d214240e2844103760a3c0fa41178b16159410440e18376308a064c16b041e15943a88c9c80370384530801b14ce045c0b780ad0192038400084bf0d2a157c2c689eb09f60464323401b94ce045c00d811702de299c06480e1000212fc34a81830ce6019453485a90ad6298452c81a906c204620b7c1a701c305bc07080c914ce26444a7817107b206fc1db88ea837f045c00d8a6882e3004408b416f81c2299c0548a5902d22dc454f88ea81c305bc52c81170022219c06480db089614141ec8a67097e1a5430b81710006059468c84e501c232f20b8c171019226420b8ca67022e105406480db18d60f6425f869f0c6e0a54138829b026e09a410f890b04b603bc0e6848d078105be0b880a902de23aa0b8c1710192116c06d80c9022e09bc53f850914ba11440dd8dfb037e085a0b8c1170192116c06d826f14ce34e45b8805d058237ea064c0c90562299a064ca5902e2219c53388eb00c602a417a816b098603220d3c021022d05c608b801114ce045c05689eb000a29a40328a611a7a13ec34a869d0c7219bc5278407143a018c60d861105c60d520b0c24d18c504b613481411d49045e08b8a6682470b9c0314117824623aa087c45b01b504361b4826707da07141e98f65042d03ee73b832e81c30f1443340d789f209f200bc459002e0734112803b1ae63b4a011c2310046266406b80e10116080a070c0e1046200047b18165020e03ec1f680da81f708c4730802301ae197a070c23101ae008c04588fe81af03ec11880010046035c0708a2d12421bf207dc2730c39038609e86330d2e328206bc2730ade160c34f8637052a021c6da40cf88a20eec5f54095840215d200ac01501ca00540708ab500f6364c5544083862e018a01ec409015205b421f401597b200540868aa701062b22016cf5b0f7500565ec8015012a092c2b38eca802b00542b3854b174e00b46a98d5f019e0f7c01e81ff16ed033e016856702f6357c04a839900c6132c26080cf17ea2afc15783c715ce2062016c0fb012a084406b85af002a159c03184cb09822b4c157810f07322b8c1a48117005a2a9c1e38adb15ce2afc3fc88f302de29c2016c5a30b4200b208bc0630a96152409684aa821f018c00a854b0a92168408b40fb812a084406b85af174e00542b3854b0a92168401b80fb004a043403184cb021e239408bc305022e12ac2938d37025b35645fa410f812a159c2658ad3055e018c039839901ca10c45fa8229078e2b9a07dc09501ae00542b3854b0a9e07e468f8b770a2603ec086c567098103ee3458271188d035e04a8ba701ae005410880fb154200dc2b38a9081f715242cc80fa81af02542b3817b01ae0d4c55e82a11542025400a8b3b0a2e03e206bc567011600dc101896301fa3d8c47f40cf95a62b3c18d8aa4812b35d400a8599012a233c10b4095819e035c03a80150a9e0b542d185670a9616942cc85a1012a08046aa8b7681af199c126856702f62af41a98221021a022c0b080fd04e62b2a067c54f042e07f40fd86a2802b159c2638567145a035c56982af15760a8400a854b0b3216840878211025a29e406785db16f601ec555412d81ae00540878ad305422e9c2a4854f0b3223941d182d5019d043e2b384e281af2e9c2b38a2d034e035c6b385490b32171c1468e8a81af159c516801501ae152c6b3837d019f149470b8aea802b04b400a8b87019e28e40a684bf0d2a022c55185a30a9616642d08409153229dc39382051406043c52e40cf802a159c54340158ace28b42a5808b025a168440d85db019e00545758c311586122c5d88ade819f159c04581710ada152c2d0812d103613341728df715c213b4296838715c61b0456f82c7019e160c31d86950c82194419282c3055a28c2067cadf05fa033c5fa41718a96022c09685a11036176c0b88ee50d2a12cc2048bf303be216a0b8c4b30ada2b54259808b044612cc2d0854b0116206c2ed817103bf078c55f81cf081105c625985a10a96022c2d1859908122fcc445884b1a7a043c433820510e104b6045856700ca1494575871103be0a8c55f812d04261c6c25f86950ce6060c6f58171120e05bc6b04171887606d42d185a10a2a13e427088e9121e284418e82dd02e20dd40f2888a84272a2428a8a90825b159c543806505462afc0da808b0a4a2bac38885a30b421c6c25f86950ce6060c09688e9187e084c16e8a03063a2dec1ba41df811601942928aeb0e222a8c5d38ac705522a542b38a8701161c44032871b097e1a543398c3f1406077c15d840883bf134403284d70e3612fc34a867308ca059447482dd0306077c01042bb8eaa1de2154c065158e022c2b382a90a2a1344548890f0e3612fc34a8673075202a2154c0651546159c4838a890e3612fc34a87270eaa1dec15482bb00ee28246ef8a6107fe0d7401042bb8e3616947b242a98a9e169409741bf837e206c35a423588360dda0c4c53d0311082613986b1010e1aca0ddc0570882087c7978ad71d2603bc0594191881a08d2045c57903220a0c0458287043e1a8c6188bed088a167c1048a52832306440dd81910036)))) (q (q (q (ReplayFast.packedGroup 6 0x75c0ee810a83af16540ed8e870bfe180467e8635045e075c14d42778b160ff420d8e0f02be14dc32d8686834b03bc0e2816709e2359c0d2426d8aca057a071c0f3082607140718cdd1bae136a128c0e9036a14ba127c049184500165188a3f000a1634514803f04ce291403284bf081e022c7fc8693148e1c442e985e5194e298c309801a800b2914032840f000a132429287110496322211fc2671eca39720c6c50d04ce087c0ba81c11fd22f340c6423991b6006a00ac0150bf9031e00a80c6846300541c54229802a1312111c01515d9088600a85aa842700543f84209802a378a101c0150c1107f600a829c83f7005472741f9802a17b20f9c015140907be00a8e0483c7005414f41e1802a12420efc0151b89071e00a8a5e837f005466241ab802a21a2066c0150199067600a88248317005441a4097802a025a09bc0151985030e00a85e8816f00545f040b5802a3392052c0150b59024600a855c811b14245c08441038a0d8c59486fe8073087c1ad4019801234bc004816500323b344a14019802a00240b280250072000422585890d2a188400c8fbb1859006601280090072000400c847500c60c640488025001200e4000801908ea112c046883b014306741cc408d804a002401c8001003211d40b285890d2a023405186210896018c05280a08123005401280090072000400c847502ca112c0488ec318590246031839b06310066012844b0122002403180b704660b740f7801b003202d40e3839b002a112c635849d1ae609440aa8ddb031502d600a844b1aa20f1c208849d066206ac6b94039802a02440048165004a018c01f85890d2a194404680b5016e0b742388039077207bc1ce801b026e071c6a883c7079a0f2c61680c3082208fc2f58cd9013a0afa09bc39b1bbe0e62061cd511bbe332205bc06308f20b7c2a8844d0892030a05ac025001211bc23a85890d2a18840b280630146029405081450175029600a80a302ca04dc0738fbb079d028607383cd0e790246004802500c6142c23b847307360b7a046ce071d8900260468025000600240568020811b02440128b1f00c62f8c16e80a1003607bc0468a288123009458f8be305ba028400d81ef01210286012800307d60022048c08b148d00260128b1f00121024048808b076a160c3498ca70d2a1944310808b17c60b746358003163e02843b2878105020c4422f835f0151028658f821d0c42022c635800309be1f947db80a510b5024605b89428013009400180910a163adc16e8b1f05060d2c17880090b121a5432882ad0036104401f881d07720e74012844904ed026638a8724812302a44a18015004a2c7c03182830696000c2858eb705e215bc2c186950c4200042048a4706be216c1358d171452023400d8411191a0a7c14e8239013100261418025163e13244b3874f0872002448385830d3619f404884df0ef502464a087e3146e1c442474009804a13243a784390aae0244012800309920004135850b0e3a1aac58f828312ce160c34a86511d6e00240cb852505ba10240548d17016a068406e871101420a02048cb1f0506102422f858d12ce160c34a86210352157c32380910eca0ecc399409183c21a4c653869503061884206809103e60dcc78b41a989363c120d3c411003505c64798f03072a1cba0a8c08b11c23c0c4a3413d8116006c1568a2914c604f4364885f02d6238209ec08b055a28a4531894a81fb1dcc3f78ecd106e140c49b409192e213f43d0840d1285021e2c287a10ade251c1a08936806f083c4254025829a008e0128063006e008c39888991b4624f201bc08b010e262445680370d26329c34a86511336162c000855f012220f471e897d07d6006c1ff88c10c8d021e04580fd113223fc1398ca10bbe1a7c31b8087027903f606d808b006e1a54349869f194e024449e848514690246328800101c61a3400d81c50a120e7c1ff866906ba2804497870b1b22186a046c3911e5900de31f8c1e804b0544298856f006e00942c386950c4228c44828774804b00940488151098218ac002803701fa05141368f630d5e34f434a865d0ca2162c20a808d10320f8c1f5801a81fb258c07e8f628123046c012c06302a2009401b80910fbe130c26a4091806e368c3ba402582a200dc00280630122258c4008ca30d2a00940a2803f146a3c2c1ae80e581e6006a012c063000a20045398ca30d3a19bc34a86510c42009450081650c223acc09b80a31c1205c451a40918c7e1a54328809101c905c6334801a81cb00541798145004a00dc03184c10736132c07282df061603741e383cb078613d466c817f00622c4c00d841b13e219a4514409180ba0514260809082a300dc47d40e581ca132c25e40ab80c6130c05440198036006428281a71d2e25245b480ab161605440b8844b0c1e2184031854d0f0d069e28280ab161605440b8859d089608cc30787a90a4105c62ce844b0a0a08cc0b88951049d05c600a8b690a0a3a5c66c85b9129105460558cf10c1d02ae225850504662da463583310d7a35cc0aa8ddb15720e242dd8df6803300542ce844b0a0a08cc635801b02a20dc46ed80190c9e1af46b98321098a02ac0d34019802a0544635844b0a0a08cc1b88ddb0b3a183c5b48171003206a41e383f307ea0cd46718728835300540a88c6b0896141411983711bb6) (ReplayFast.packedGroup 6 0x87c002401581223a4c6be879304ce35f40e281c6800b00040028015080a11440378362802b000c009c2f501b500160008451033a06ac19c80030236036a001c0010a0a31ac002857f08a2000c5b4860f0466004c269866d031e0052009c57f02de033411b81ae800700040028451020e00640018013005605dc23a80010a0a0014228801b16720e6c0318319097e1a5432880010152022c1258219061e1c241918669040a00dc4bd40138032000c0008505000a11442078009021a004a00cc001000a3cf42288019029e010424c815b1e7a31ac00e846d065e0b6a020c0fb159900660028041000231ac00284bf0d2a188400c821b0cda2f8c0b284a480330004002824b00be0594228857f0122086405f8019080a31ac25f869b0c1608b40548f2f0d46090c0c28d2f03f206c4018807c80bf0014000850501ad006600084050731002668c834a800b02a403184c3000a093400c8408800b000404a850508a2001411981af0002183c16e80a900c6130c2c48693194e1a543288009019e144c02f81810279017e000803398d60d0a002c00118d600141a18001000a00cc24c8aae80670e6c00080950012017c019800502ee05d423a8063011615f4111855b1a5e0c6406882ff1e760daa02fc4510a322b341c08e9e806700140088000800b0004282800908ea02a403184c30b121a5432e803f000a10140c0801b006605140a584151a9a05e469789490182055c0e48499063a07841ce83e107ce10640748a2103722f2c05e813503fa0c62019c001000a101463584510066050c03281628067000422885050012059403180050302006c03d8b7d080a11d405484c30b121a5432e8621012a017c6a78d4d005600cc24c8acd063a021c074810315e20c5c1cc8100810f00fc0f683e51452106c0a840338002072c019407b8152130c04585890d2a1884000807b010e08143b240878b121a54310817080f7026439b405f80020024002840508ea02544a4851b093200ce03180a9073234bc10a8309111e0c3c0d1807b00be0c52002c001012a31ac002803312921bcc28d849709b60bb42534033800a00046358033028637b4566833500cb072c03b4033800200246a6802b02aa1a3c6a7800508ea059404a8c6b08a22c4c0198305074e049c12c8253039601dc21185e080670e6c031808b063215f41d38e9f024e03442898259083203fc0f580fd0e49001600481650116018c01f80050152130c00d858f010d00161898b5e800310240718001000a00240b2803f00ca10bc7b18747128602b444d400580020014004890702ca00fc0328495085d0016000803f00ca163401080051a7a1a5431081a91ff100162c6808b1f9204c2000c2f50116000407185d3021e14340028033007e054c20880c2806714340018165097e1a542af815907f6030a002c10f01c6022c20485d3000212fc3498ca70146099c2078005043e022401981191d021e0208cc5d3000212fc3498ca700ca0464541868b04e2357208cc0651b4606dc3bc8613023100ce27d81f30066090450889f502333e2c00d408984ce2a746d1877b0066006c044833e821f043c20483bd1b46008438984fd0ef5043e032810f007e1e82087c001097e1a54310808b0152157c7e4810f007e191a087c53f0b1a221c7db8dcc821b11bc6a48d190315041e10f819c81c7038c079c0a30eea03cc6d1840881e7028c51840e380ca028c07180f31a7a1a5432e802500423bd45e980e9003629bc365800481e7022c0518a9081c7036c07180f30036000425f8695014600141ff835c81e7000425f869f0c6e028c4cc821f122203cc1388eaf1e15038e04580a315222c440008065014627f43d0840b000903866e8801a81af112c6358e5506960dbc1758212816f02dc11440a3829a08b406b89af01c2022c08785090a7a035c086858b021e142425f8693194e1a5432e8673045a028c10f8441038a2b5c13880e90e0a364428984f1063a07b400d80e3020e059423284a90eaa1d5a086c0e10116043c284853d0562035c25f869f0c6e1a5432e822d01460e3c086821f15ae03a408c8a430eb6038c0d288bf00350466087829905ed038604580d70146038408c858b1419046601f80a308b62c4449540e1897e1a54339822d1b4a14d429d80e0821b022c06b822d014626bc4c040e1897e1a5417487270569035e05189df0146276404584bf0d3e18dc3498ca70d2a060c3398697045a043c2af810d01c228fc5238e2701ae059451c857f0dea08e410f8b8104de104c5e980f31c5e0ec40fd898904e23abc01740e1843e043c5c089d9011612fc3498ca70d2a1974339822d0a120ac456b80e10232038c07481a502ca27bc00d831d18ae1192086c0a3020e059411682f7097e1a54051855f09fe23c414140a3811600fc0518063001605a425f86950ca21884116845b0abe049408684f90502390a092c307021e099c287841501160882086c469027e191a051c00b02d212fc34a822d021e116c0868165095a2c0405182dd178205fc0878267043e107415881c51eca04bc092873882ff070c43b805b02fd043608781cf02190a3e0578614839f002c0b4822d08b6132c12581cf185d0a061408a3e8387070c628410f8562043a146c3f300350a0e7ae864685031184206852883bb0e1c59241db8b1632fc6ad875c8217)) (q (ReplayFast.packedGroup 6 0x358a016c003023200b407e801102a6039403d826904e2015c0e081e904a6047c09081390252037c0c181811a8a055c0aa80ae81bf008c18e8f59020e15fc104836706760024057c0af19bd015e138802302a6039413482610ab615542ac821f0302006c18e8edb00ae33e47ac8207095e041a016c01102a6039413481c509ba08c412f804f02e2136c2e9401180f6162c00181190ac209a4008802d01be071456b825f0ab209c41be807d01e6144c13a40df80060464011843d005a03f4044801100f6158403e808b063e037c00c821f162a339a06fc08b063e106c0018119087a1584134857301be151410d8db904ba198c13886bb110900b600881f3005a174a008c07d000604642b0807b01d203b42048011004610f420d858b0032017c2b9821d073e340c36b40df81160c7c06f8113873e017a008c40907fa01ec074858b0006004407981310ece144c089413180060044079807b01d204642b0827104ed03b60018119026203b403d858b07fa15847cd40ed826203a403d86a901da0c74011850905ea0692098c07b0116017c1fe8234825b023c04a4113944a09b2076c31f0d52261451440ad8226054403ac04b003500b60a28f0a804b105402e812d01ca3c2c089812b00ee05fc0c14011838a142402e841503e636dc2e981e30269000e00880ad005a000c03d808b0046017c18f80ff004a106c03e405784d2098412f813304a9000e016800304d2054c2e98e00800700b400180e502a6067c089804b82b2056c3e1402583b2111c16983da800702b40168011000615f408380cd0a4a03b2001c0ad089e000c5e68ef5015a004401180250096022a001c0ad01fe000c083802d0022008c03a82dd00ad01d607f839b0046022c02f831f03b2324403a8193030903b61cd80ff090613240c58c9a800700440168483019a10242b28023015a0094045807b063e04c40018f4880eb0c7c17d8c91030a0e1416c405781160c7c1ed86450cb601ec03e8e7300bd012e0da80e9025d00b6286802d016a054c2bc81631fa500b61348409015a0044012816102c6012c016821f01aa3a7403681b500ae0ae408340578a2602242b286cd004500b6126802d04d205840b1804b0a1a02b404484090aca004401180ed00e601d40f881f7036a015c0a1810710e6022a0a1c0ad0aee393415c8d51163103b6286816102c600b40a18011015a0614134804b072e01dc07680ff032e31fa0a1c269129a0a240f8814303fe15542e7402d82c209a4056801100461024012802d129a3d940ca402d82ee05d4134816102c6012c2048011004602b4012802d0892065410f81f8832b0594044858d1eb60062016c17502ca058405680890022008c2c68409004a06540d481a3005906a610f82628347093408381ad0031012e286804b00d2011c773821682c7106420485650022008c0b18bf100bd058e056808a82c309a407281531c02067c0b081630b7e33b412f81bd00ed067e0a980e504d2060c004801b009e155c16b850d0a221cac42e847e830703940a98182833b01cc03586a083331cac12340bb81760d42031cb0700c62ef20cbcc8307ba2fa20c5c18b0151063e1bc8ed081130ff42008088831b0544084801a80c70c34031418b8976018a0c4c3d7085906161eb833c80370fd400d418387ee006a0c0c3f9003505fe194801a82f30cc400d4171866a006a07ac0f5003505be19b801a82d30cb400d4163884e006a0b0c4250035056e20f801a82b3108c00d40f781ee006a0abc3ad003505561d7801a82a7104c00d4151874e006a0a7c56518b1053613284a08287099c23e413f848a063209ecc6b07d104ee135852280a73474029413984ce192a09accf5033d04c622185710b160e4c18f839f0d06269433a8f58825f10044b640d7873603fc06b816081230db41498d10810f021c048409386a2024a043c089010e26dc10f862d1bea2b5c77f8271025d0426210801a817b00f439d40658dda00fc138821f04c2165c64e80e90c06019405e8108825f02440448d11010d049613383a4821704ec085411b873e0ffc348400180021dc208cc001151d00b6000802c82230004142410f80020e82086c001099d03c600080f081b3000406c410780022a5a081c0011cbd040600086d481ff00041a440fd8002115207dc00112a903ce00084e681c7000437240d780022932067c0011c1903360008e16817f00046ff40bd800222c205dc0011f8902ae00089928147000437740998002268204ac00113c1024e0008934812300044bf408b8002283a044c00113ed021e0008758810300043bf407d80022a0203dc00115410196000874080bf000452240418002223201bc65b194e0af43444025800209fa011c00115350066000896e80270004444400b86020c9c16d40098222006a000c08b0001001610081970332003a001c41b1451000600282690002000c01282f51a1e00240e281bb1eca085c6fd40098006004c0124003800a09a400180010a0a112c00880090126132436789490466082c6b640058006000400280f3011614240c4400580160014054816b003212fc34f86370d36182c1168023006e1cfc1078d47010206ca01bc0a902d61a54310822f0d3e18dc05389890272351a015c0a70ead008e17a8019815200140b580ab017500163898da310b5000e00180a30046) (ReplayFast.packedGroup 6 0x142400a80b3006208fa008c02f01563bfc08c85610006020404c80110812040c048807c802300bc0558003125a026403d8011003100be20480030aca24b401780231dfe008402f803b0c8e057c35b867f0006020403d8d9d032209f40b282dd1c9a041a01dc021005e010401d813f04ce343c10f803d0892357201ec8ed03f100ee01780990006040c02f892d04e200ec0678296807701ec318862f0c421944653851f045638ac0b2853905ba16cc72680cc805f00cc01c802180f6102400180810206026400c82a500f900160178005004100be0228409125a040c02f80130102006410e802f0132361c313860100fa033c152810b0492075c03d858f0116069c01e402f80fa011400c805f0812040c4968d8719fa011c024803b08d600ba01dc409008a0064081805f08d600ea024c56506a210ac2c5802f00f5011e02280190812040c49680f91dfe02ea022c2f50812036400980a9013205ac11786210c62033c6a3403d80be029c4968b2f1f2e163c2c6815102120634146802301d205e41a28055011500ee27b80e301f6112c0708179034e05640ad8d4501820b942be80c6805f04241ab402b80560252007c3510031001600285050015000600783fb1452000408080b8803b112c00a86990589003e2d3800b881200740178415001603a4007805f00120034014807b0152006403e835f1cd21b2a016c019005a02a2017c0a9000603ec007800900be0ffc2c78029003200b60a48408803b02642048029003a003c00c8273043a2f44054401d801a01ea007c05f0052003c00e8408801f0bd404c4005809a000c0108269028a00140728153001e00ec510802f18ed00160018005007a00b400182f50402163c0108451005204642808561082a33a46d8800b00be0c740748044807b000c010800508a205ec1ea802d082a33a40a5806f00160eac101825906c900b607f84c10059001600182f5000a041c01f803d02f604640148a2d098e2b046108435021d01161ff8e9a805b132c1cd803d02f630d2014c0030025007610f826900120a441ff858f003a0324054401d801a140c04585d3026d0026072800880170034001802104d200ec004858f005200740a2802f1b7e101408382ab075600fc059800b05de28b416e811901c6224a00ec26900060034004801d031209e40ea8506803b000c00680290042007403b84db0bc100a629e8020801300340a98009009e019c034806b0f86060a004c26902a602940068003004200740048171030606041c489d4803b09a44a6826104be1564609400982a6000c010800f04d200ec014811d005e34ec00e8261001205540c084eb0792025a014c5d3028201da006c00d00f1003e0ab816f030100360018021001a028c07180fb026e003c2de85bf12922b3412b8028801f09a4010844b001e01b412d894d039a00b4062400f844a003c016c2ef05e221ba007c225044e008402c802108960282006c58f001a000c007803f005a041c08c843b145a02f2016c003001e0cca006c00304d200840368863005a0c7401f800d144e163c024402d805a000c089858f001e09a401f86ed001a008426685970d4e18a433183e701d200ec12f82610336086c2ac804509de14742de81371da2102402382cb1b0500b600181130b1e00fc3768579004232fc20c8fd3005a115c0268d190c9a1924515847f01fe0b741a7808a809b000c06d402d8dda000c0898269007e32fc20c858f0d4e198c1f380e9005215e44a6804d004200b42ac82531a7613b42e5851d0b3a358c0174049959a011e08c8019081205b47ad402d84d200fc00181130b1e1bb4353866307ce03a412e8271197e10642bc8fd30b1e004c04c86ed007e191c3189019015100a62bc800f000609a401081cd129a01345aa84eb0b9e171c14582530b3a082451e8ed1031e06740168dc1005221745f184c715f500b666f80970d71003e00180210196036c00180211696073428b8e5b019615e40068b1901ae0b440108451033a2eec0ef839902f900360018287001a008475182690599003613480031cda039406a894d01d2008420c800f03ce038c006400f81f60036047805e8007000c08c800d004a003c1348e6d01d2039406a81b5008e00b42898e9d083213e40244047801a003c06a81c1037a06d4143805d008d003e006800f04f60a2402b808904ae085c6db408980ae09a420a805d0b6a3c2a02bc00d0006009402b807981ca054c0c64057823200fc2c6856109f21a9c32b8ca9055a017a007c00d0852003a024c08f025e0252023c00d19da000c08c80250af200fc02389870b9d011e0df812b1e1621340778ae5051d003e00781bd19da00340238e8b03a5011e00781b5000604640128513087a13e42b0803f094500b60018119004a13e421e856101ca0224251400f80060464012843d09f20034134825f04b603a40728555001e36dc016859b024900b62e585c90832144c26c812c801f003c6a0800d04d2096c2ac855504be000c0128217099a07fc2e7824d16ee041c51684c7162e0fbc0b94025801a000c0118f0f049e10740248a2d098e1ba4021824d173e01e46978b5a8023045c204400d84d20044072800d0a1e01740f985d30566011c012400d8022054c07280ad0022054c0728269001a174c061802d04be09740de81e90ab6047c0c0801b0706))) (q (q (ReplayFast.packedGroup 5 0x1ec03e800d01b21024040805f014613dc00c821d0ae6005c224857d01622414362846b0c3e189c16e81a70022329c3378eb71a5e00740a8857d0b2a006c06884190b6210cc28984d101062c64582401b82a20c0c1e3872b013a006a00ec063160e0f340418ee901cd005e03d8267001a036427b8525017e041c00c80a9090e061c0d680dd1771003627b800a80130014004800d000614aa006c0030046003400e80d904ce2fb40da82870006102400b892d0af2150c28981090b9d00760018409002e24b4011858d001e000c06c400d8812159400180230b1a005c00e831f0056021c006401d8006005c496801d04ce18b41288bec803b000c204858d0029003649680170056024a004c0090b1e005c284800d081200842b2892d0b2e18dc040809905c2017a004c509003a002420e82671e1e07142438a2d098e0084126801f0222303c669871880431424021813b01690076635844b0039005e05180f3008203ec2258017003b35f47878c8b02de066200bc0fb0006005c31386570c02017c1cf808b01f60104079859501b20efc1a6838d0219005e2bc80fb008203cc00e8408800f000400380f500e605342ad807100ea0004003827904ce03d412f8ef5038a3bfc2048003034e010400a40078002000c1338007042206f41b48bcd1afe3bfc02080150811001e00385590002005c4728e93004e00840204017800e00841b48eff0082005a013c0071dfe005a010c0070ab600040d3802102d2012c1464021834e07bc28782270ab6099c69d807f00b623940fa817f04b2060200bc21f0812000c00ac92d003203641a8400780021024001892d04ce01ec2c580070046020403e80150232005c02082f9029e1a1435b8bd70022041a00bc50d04ce069c5158e01002e078c4728c471be605fc0e081e501ee292c0694017834e01fc07b815500ee05fc0c040158812000c04080230b1613e402f8665015100460a88126800f000c133850905ea071409e82d51b1e308c15081e3054e014c0d382b7098e04540d080a8800300440008dfb0042099c16040018022008410f8ad7038a099c7b28ed70882142429e802f0232000c02880150812005c003802700b6285c0798f2f011a175438c81710aae0834278828d06fe00040a3806516b202145684017800600440108015043e2b5c0e282671eca142429e8017013e026c05b815d0bb5005e10f8ad7038a099c7b28ed70a1214f405981670bb600d405b401580220084284853d0006005400380610022142429e8021002a087c56b809f088208ec0e28f2f011a0cac0ee84f0802b07140018267002a005c1b28858802b087c0e28441047a) (ReplayFast.packedGroup 3 0xbd40164001881200140018081013224b400681031f2e000403e80f1021a392c106805101d237ec31680230b1a003a005cce90015000e0018004801b003407d800d008203cc01c800d09ee022c02f801903b2102410e86c50035003600b800d023213e402f80e30246102401280110102249c00c4017801a046427c802309ee102402f80e30246005c00dc00b0101005e1bd8dce80230bd4000400d8812017c00b80050022003408180990102000403e801b01d218b423580188037392c08d85fe802f00141338011001a040c0408595034e054400080cf031a03a4082801901d60b32008c005001a14ac01982f50046)) (q (ReplayFast.packedGroup 2 0x1f40af865b0b5e00041328005002200642b9800708360e7c73986cb006e0c74074821b09ba076c01140078b5e00140088019007e017c2b1800d0b16165c31480030016028c003816508120364759400380060744004807b0b1600a42048001001a0bd400a400380be022c205800d001201ec2c580010026) (ReplayFast.packedGroup 0 0x2000c005800700f614ac00240078b16017c2b1803f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27007 : (runProg 6 (evenMask 217) (s27007,get4 s27007 0) p27007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h56 h64 h76 h84 h90 h93 h107 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27007 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5182 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1167 71),Z5742,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2356 62),Z7437,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3456⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5305 u124 124),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1589,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z1589,Z1589⟩,⟨Z2612,(R Z7757 u28 28),Z2612,Z2612⟩,Z3803⟩,⟨⟨Z657,(R Z5408 u90 90),Z657,Z657⟩,⟨(R u107 Z1802 107),Z6732,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u62 Z2790 62),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z915 u90 90),Z5607,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),Z6925,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z5055 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5206 u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),(R Z5767 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2439 107),Z7499,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3564⟩,⟨⟨Z436,(R (R Z5325 u90 90) u124 124),Z436,Z436⟩,⟨Z1637,(R (R (R Z5872 u56 56) u120 120) u124 124),Z1637,Z1637⟩,Z2651,Z3866⟩,⟨⟨Z703,(R Z5450 u100 100),Z703,Z703⟩,⟨(R (R Z1893 u5 5) u39 39),Z6785,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,Z2868,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z974,(R (R (R Z5650 u56 56) u120 120) u124 124),Z974,Z974⟩,⟨(R u57 Z2091 57),Z7003,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3204 126),(R (R (R Z5078 u84 84) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5245 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1381,(R (R Z5784 u106 106) u124 124),Z1381,Z1381⟩,⟨(R u57 Z2516 57),(R Z7590 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3663⟩,⟨⟨(R u76 Z573 76),(R (R Z5362 u90 90) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1659,Z6395,Z1659,Z1659⟩,Z2682,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z787,(R Z5469 u106 106),Z787,Z787⟩,⟨Z1923,Z6817,Z1923,Z1923⟩,(R u57 Z2945 57),(R Z4989 u124 124)⟩,⟨⟨(R u93 Z1054 93),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2162 u44 44),(R Z7132 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3254,(R (R Z5120 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5285 u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5832 u56 56) u120 120),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2579,(R Z7691 u28 28),Z2579,Z2579⟩,Z3738⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5381 u90 90) u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1720,Z6666,Z1720,Z1720⟩,Z2744,Z4532⟩,⟨⟨(R u65 Z856 65),(R (R Z5496 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1960,Z6858,Z1960,Z1960⟩,(R u62 (R u57 Z2970 57) 62),(R Z5015 u106 106)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5715 u106 106) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2316,Z7314,Z2316,Z2316⟩,Z3331,(R (R Z5152 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5188 u84 84) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),(R (R Z5747 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2364 62),(R Z7446 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3505⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u93 Z1594 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2623,(R Z7768 u28 28),Z2623,Z2623⟩,Z3830⟩,⟨⟨(R Z677 u30 30),(R (R Z5413 u90 90) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1819,Z6741,Z1819,Z1819⟩,(R u126 Z2807 126),Z4926⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R (R Z5614 u56 56) u106 106) u120 120),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u71 Z2023 71),Z6939,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5212 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2444 107),Z7520,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3570⟩,⟨⟨Z460,(R Z5344 u90 90),Z460,Z460⟩,⟨Z1642,(R Z6062 u28 28),Z1642,Z1642⟩,Z2662,Z3875⟩,⟨⟨(R u71 Z739 71),(R Z5454 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1899,Z6793,Z1899,Z1899⟩,(R Z2874 u120 120),Z4955⟩,⟨⟨Z982,(R (R (R Z5660 u56 56) u100 100) u120 120),Z982,Z982⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7062,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3208 126),(R (R Z5084 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5261 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1393,(R (R Z5788 u106 106) u124 124),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z7596 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u76 Z578 76),(R Z5367 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1689 65),Z6526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4248 u124 124)⟩,⟨⟨Z811,(R Z5481 u112 112),Z811,Z811⟩,⟨Z1930,Z6832,Z1930,Z1930⟩,(R u121 Z2949 121),(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨Z1062,(R Z5701 u100 100),Z1062,Z1062⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7196,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R Z3259 u125 125),(R (R (R Z5128 u84 84) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5290 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5836 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2585,Z7707,Z2585,Z2585⟩,Z3758⟩,⟨⟨Z599,(R Z5393 u90 90),Z599,Z599⟩,⟨Z1729,Z6703,Z1729,Z1729⟩,Z2761,(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z873,(R (R Z5503 u56 56) u120 120),Z873,Z873⟩,⟨Z1968,Z6869,Z1968,Z1968⟩,Z3018,Z5032⟩,⟨⟨Z1112,Z5728,Z1112,Z1112⟩,⟨Z2328,(R Z7357 u28 28),Z2328,Z2328⟩,Z3351,(R (R Z5156 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5195 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1210,(R (R Z5751 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u126 Z2382 126),Z7455,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩,⟨⟨(R u1 Z396 1),(R Z5316 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1606,(R (R Z5861 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2640,Z7803,Z2640,Z2640⟩,Z3854⟩,⟨⟨Z687,(R (R Z5417 u90 90) u124 124),Z687,Z687⟩,⟨Z1825,(R Z6754 u28 28),Z1825,Z1825⟩,(R Z2821 u120 120),Z4933⟩,⟨⟨Z961,(R (R Z5629 u56 56) u120 120),Z961,Z961⟩,⟨(R u8 Z2048 8),(R Z6961 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u62 Z3181 62),(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5218,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1341,Z1341⟩,⟨Z2463,Z7533,Z2463,Z2463⟩,Z3615⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5350 u90 90) u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1650,Z6163,Z1650,Z1650⟩,Z2666,Z3879⟩,⟨⟨(R u71 Z746 71),Z5460,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z6805,Z1905,Z1905⟩,(R u57 Z2936 57),Z4960⟩,⟨⟨(R Z992 u28 28),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2141,Z7076,Z2141,Z2141⟩,(R Z3232 u64 64),(R (R Z5092 u84 84) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5269 u106 106),Z247,Z247⟩,⟨(R u93 Z1481 93),(R (R Z5821 u112 112) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u121 Z2544 121),Z7632,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3708⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5372 u90 90),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u65 Z1698 65),(R Z6551 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2723,(R Z4300 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5486 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1948,(R Z6840 u28 28),Z1948,Z1948⟩,(R u121 Z2955 121),(R Z5005 u112 112)⟩,⟨⟨Z1076,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1076,Z1076⟩,⟨(R u107 Z2228 107),Z7232,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3294 126),(R (R Z5141 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R (R Z5841 u112 112) u124 124),Z1553,Z1553⟩,⟨Z2596,(R Z7741 u28 28),Z2596,Z2596⟩,Z3763⟩,⟨⟨Z632,(R (R Z5397 u90 90) u112 112),Z632,Z632⟩,⟨Z1757,Z6715,Z1757,Z1757⟩,(R Z2769 u125 125),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z882,(R (R Z5507 u56 56) u120 120),Z882,Z882⟩,⟨Z1973,Z6886,Z1973,Z1973⟩,(R u57 Z3029 57),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨Z1124,(R Z5732 u112 112),Z1124,Z1124⟩,⟨Z2339,Z7383,Z2339,Z2339⟩,Z3425,(R Z5171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5201 u90 90) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5763 u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2401,Z7469,Z2401,Z2401⟩,Z3530⟩,⟨⟨(R u65 Z422 65),(R Z5321 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5867 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2645,Z7846,Z2645,Z2645⟩,Z3861⟩,⟨⟨Z699,(R Z5441 u124 124),Z699,Z699⟩,⟨Z1834,Z6764,Z1834,Z1834⟩,Z2863,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R Z968 u84 84),(R (R Z5640 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R Z6994 u28 28),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120)⟩,(R u126 Z3200 126),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5237 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1372,(R (R (R Z5780 u56 56) u106 106) u120 120),Z1372,Z1372⟩,⟨Z2507,(R Z7568 u28 28),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1655,Z6326,Z1655,Z1655⟩,Z2675,Z3883⟩,⟨⟨(R u8 Z772 8),(R Z5465 u106 106),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1919,Z6811,Z1919,Z1919⟩,(R u57 Z2941 57),Z4980⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5683 u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z2157 u44 44),Z7106,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3242,(R (R (R Z5099 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5273 u106 106),Z291,Z291⟩,⟨(R u93 Z1490 93),(R (R Z5825 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2551 121),Z7654,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3715⟩,⟨⟨(R u76 Z586 76),(R (R Z5377 u90 90) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1704 65),Z6610,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,(R Z4498 u100 100)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,(R Z6845 u28 28),Z1954,Z1954⟩,(R u121 Z2962 121),(R Z5010 u124 124)⟩,⟨⟨Z1089,(R Z5711 u106 106),Z1089,Z1089⟩,⟨Z2300,Z7299,Z2300,Z2300⟩,Z3322,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z5300 u56 56) u120 120),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u93 Z1582 93),(R (R Z5845 u112 112) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2607,(R Z7749 u28 28),Z2607,Z2607⟩,Z3782⟩,⟨⟨Z647,(R Z5404 u90 90),Z647,Z647⟩,⟨(R (R Z1764 u100 100) u106 106),Z6723,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u62 Z2777 62),(R Z4913 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5600,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6895,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u71 Z1158 71),(R Z5737 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2346 u125 125),(R Z7413 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5183 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),(R (R Z5744 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2358 62),Z7438,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3458⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5307 u56 56) u120 120),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u93 Z1590 93),(R (R (R Z5851 u56 56) u112 112) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2613,(R Z7760 u28 28),Z2613,Z2613⟩,Z3805⟩,⟨⟨Z663,(R (R (R Z5409 u56 56) u90 90) u120 120),Z663,Z663⟩,⟨(R u107 Z1805 107),Z6733,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z2792 62),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5609 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3092 u44 44) u64 64),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5207 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1277 121),(R (R Z5768 u106 106) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2440 107),Z7500,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3566⟩,⟨⟨Z440,(R Z5326 u90 90),Z440,Z440⟩,⟨Z1639,Z5947,Z1639,Z1639⟩,Z2656,Z3868⟩,⟨⟨Z704,(R (R (R Z5451 u56 56) u100 100) u120 120),Z704,Z704⟩,⟨(R (R Z1894 u5 5) u39 39),Z6786,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,Z2869,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨Z976,(R (R Z5651 u56 56) u120 120),Z976,Z976⟩,⟨(R u57 Z2093 57),Z7047,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3205 126),(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1389,(R Z5785 u106 106),Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R Z7591 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R u76 Z574 76),(R (R Z5363 u90 90) u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1666 1),Z6442,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2686,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5470 u56 56) u106 106) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1924,Z6823,Z1924,Z1924⟩,(R u57 Z2946 57),(R Z4991 u100 100)⟩,⟨⟨Z1056,(R (R Z5692 u100 100) u112 112),Z1056,Z1056⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7139,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3255,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5286,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5833 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2581,(R Z7692 u28 28),Z2581,Z2581⟩,Z3739⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5390 u90 90) u112 112),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,Z2745,Z4540⟩,⟨⟨Z859,Z5498,Z859,Z859⟩,⟨Z1963,Z6861,Z1963,Z1963⟩,(R u62 (R u57 Z2971 57) 62),(R Z5017 u106 106)⟩,⟨⟨Z1103,(R Z5716 u106 106),Z1103,Z1103⟩,⟨Z2318,Z7337,Z2318,Z2318⟩,Z3333,(R (R Z5153 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),(R Z5748 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2365 62),(R Z7447 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z5311 u56 56) u120 120),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u93 Z1595 93),(R Z5858 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2632,Z7782,Z2632,Z2632⟩,Z3833⟩,⟨⟨(R Z678 u30 30),(R Z5414 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1821,Z6742,Z1821,Z1821⟩,(R u126 Z2815 126),(R Z4927 u106 106)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5615 u106 106) u124 124),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2030,Z6940,Z2030,Z2030⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z5063 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5214,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5772 u106 106) u112 112) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2446 107),Z7521,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3572⟩,⟨⟨(R Z461 u12 12),(R (R Z5345 u90 90) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1643,Z6094,Z1643,Z1643⟩,Z2663,Z3876⟩,⟨⟨(R u71 Z740 71),Z5456,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1900,Z6795,Z1900,Z1900⟩,(R Z2875 u120 120),(R Z4956 u106 106)⟩,⟨⟨Z983,(R (R (R Z5665 u100 100) u106 106) u112 112),Z983,Z983⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7063,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3209 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5265 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u76 Z1426 76),(R Z5817 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2538 121),Z7605,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3677⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5369 u90 90),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u65 Z1692 65),(R Z6534 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u1 Z814 1),Z5482,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1936,Z6834,Z1936,Z1936⟩,(R u121 Z2951 121),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u93 Z1064 93),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7197,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R Z3260 u125 125),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5291,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1541 126),(R Z5837 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2586,Z7713,Z2586,Z2586⟩,Z3759⟩,⟨⟨(R (R (R Z620 u5 5) u15 15) u29 29),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R (R Z620 u5 5) u15 15) u29 29),(R (R (R Z620 u5 5) u15 15) u29 29)⟩,⟨Z1730,Z6710,Z1730,Z1730⟩,Z2764,Z4720⟩,⟨⟨Z875,(R Z5504 u124 124),Z875,Z875⟩,⟨Z1969,Z6876,Z1969,Z1969⟩,(R u57 Z3019 57),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z1114,(R (R Z5729 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2332,Z7364,Z2332,Z2332⟩,Z3353,(R (R Z5165 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5197 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5752 u124 124),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u126 Z2384 126),Z7461,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3522⟩,⟨⟨(R u1 Z398 1),(R (R Z5317 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,(R Z5862 u124 124),Z1614,Z1614⟩,⟨Z2642,Z7810,Z2642,Z2642⟩,Z3858⟩,⟨⟨Z689,Z5432,Z689,Z689⟩,⟨Z1828,Z6756,Z1828,Z1828⟩,Z2825,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5635 u56 56) u112 112) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6976,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,(R u62 Z3182 62),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5219 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R (R Z5777 u106 106) u124 124),Z1358,Z1358⟩,⟨(R (R Z2475 u44 44) u64 64),Z7537,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3616⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5352 u90 90) u100 100),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1652,Z6270,Z1652,Z1652⟩,Z2668,Z3880⟩,⟨⟨(R u71 Z751 71),(R (R Z5461 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1909,Z6807,Z1909,Z1909⟩,(R u57 Z2938 57),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R Z996 u28 28),(R (R (R Z5670 u100 100) u106 106) u124 124),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2143,Z7077,Z2143,Z2143⟩,(R Z3233 u64 64),(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z5270 u106 106) u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1484 93),(R Z5822 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2547 121),Z7637,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u76 Z583 76),(R (R Z5374 u90 90) u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1700 65),(R Z6562 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2725,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z840 65),Z5487,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z6841 u28 28),Z1949,Z1949⟩,(R u121 Z2956 121),Z5006⟩,⟨⟨Z1077,(R (R Z5707 u100 100) u124 124),Z1077,Z1077⟩,⟨(R u107 Z2233 107),Z7242,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5296 u112 112) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1560,(R Z5842 u112 112),Z1560,Z1560⟩,⟨Z2599,(R Z7743 u28 28),Z2599,Z2599⟩,Z3776⟩,⟨⟨(R u93 Z635 93),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6716,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R Z2770 u125 125),(R Z4906 u84 84)⟩,⟨⟨Z884,(R Z5508 u124 124),Z884,Z884⟩,⟨Z1974,Z6890,Z1974,Z1974⟩,(R u57 Z3031 57),(R Z5041 u112 112)⟩,⟨⟨Z1126,(R Z5734 u112 112),Z1126,Z1126⟩,⟨(R Z2342 u125 125),Z7404,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427,(R (R Z5172 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5202 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R Z5764 u106 106),Z1235,Z1235⟩,⟨Z2404,Z7474,Z2404,Z2404⟩,Z3531⟩,⟨⟨(R u65 Z424 65),(R Z5322 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5869 u56 56) u120 120) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z7848,Z2646,Z2646⟩,Z3862⟩,⟨⟨Z700,(R Z5443 u100 100),Z700,Z700⟩,⟨Z1837,Z6773,Z1837,Z1837⟩,Z2864,(R Z4941 u90 90)⟩,⟨⟨Z969,Z5642,Z969,Z969⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120),(R Z6995 u28 28),(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120)⟩,(R u126 Z3201 126),(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5240 u112 112),Z87,Z87⟩,⟨Z1373,(R (R Z5781 u106 106) u124 124),Z1373,Z1373⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R u76 Z525 76),(R (R Z5357 u90 90) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1656,Z6342,Z1656,Z1656⟩,Z2676,Z3885⟩,⟨⟨Z774,(R (R Z5466 u106 106) u112 112),Z774,Z774⟩,⟨Z1920,Z6812,Z1920,Z1920⟩,(R u57 Z2942 57),(R Z4981 u106 106)⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z5684 u56 56) u100 100) u120 120),(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩,⟨(R Z2159 u44 44),Z7122,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3245,(R (R Z5100 u84 84) u124 124)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5274 u56 56) u106 106) u120 120),Z292,Z292⟩,⟨(R (R u93 Z1495 93) u125 125),Z5827,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2560,Z7673,Z2560,Z2560⟩,Z3733⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5378 u90 90) u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1706,Z6622,Z1706,Z1706⟩,Z2738,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5492 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,(R Z6846 u28 28),Z1955,Z1955⟩,(R u121 Z2963 121),Z5011⟩,⟨⟨Z1092,(R Z5712 u106 106),Z1092,Z1092⟩,⟨Z2304,Z7300,Z2304,Z2304⟩,Z3323,(R (R Z5149 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5301 u124 124),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u93 Z1583 93),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2608,(R Z7752 u28 28),Z2608,Z2608⟩,Z3783⟩,⟨⟨Z652,(R (R (R Z5405 u56 56) u90 90) u120 120),Z652,Z652⟩,⟨Z1768,Z6724,Z1768,Z1768⟩,(R u62 Z2780 62),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5601 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6896,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3057 121),(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u71 Z1161 71),Z5739,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2348,Z7416,Z2348,Z2348⟩,Z3446,(R Z5179 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),(R Z5745 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2360 62),Z7439,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3501⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5308 u124 124),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u93 Z1591 93),(R (R Z5852 u112 112) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2619,(R Z7761 u28 28),Z2619,Z2619⟩,Z3806⟩,⟨⟨(R Z675 u30 30),(R (R Z5410 u90 90) u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u107 Z1808 107),Z6736,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z2803 126),(R Z4921 u90 90)⟩,⟨⟨Z917,(R Z5612 u106 106),Z917,Z917⟩,⟨(R u71 Z2019 71),Z6927,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3093 u28 28) u64 64),(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5210 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5769 u106 106) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2441,Z7506,Z2441,Z2441⟩,Z3568⟩,⟨⟨Z450,(R Z5341 u90 90),Z450,Z450⟩,⟨Z1640,(R Z5990 u28 28),Z1640,Z1640⟩,Z2660,Z3873⟩,⟨⟨(R u71 Z733 71),(R (R Z5452 u100 100) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6787,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R Z2872 u120 120),(R Z4951 u90 90)⟩,⟨⟨Z977,(R (R Z5653 u100 100) u106 106),Z977,Z977⟩,⟨(R Z2105 u43 43),Z7060,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3206 126),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5256 u100 100) u124 124),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1390,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z1390,Z1390⟩,⟨(R u57 Z2524 57),(R Z7592 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3671⟩,⟨⟨(R u76 Z575 76),(R Z5365 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1668 1),Z6470,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4238⟩,⟨⟨(R u76 Z796 76),(R (R Z5471 u106 106) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1925,(R Z6829 u28 28),Z1925,Z1925⟩,(R u57 Z2947 57),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u93 Z1058 93),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7153,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3257,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z298,Z5288,Z298,Z298⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5834,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2582,(R Z7695 u28 28),Z2582,Z2582⟩,Z3753⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5391 u90 90),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1724,Z6683,Z1724,Z1724⟩,Z2746,(R Z4576 u106 106)⟩,⟨⟨Z864,(R (R Z5500 u56 56) u120 120),Z864,Z864⟩,⟨Z1965,Z6864,Z1965,Z1965⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z5018 u56 56) u106 106) u120 120)⟩,⟨⟨Z1105,(R Z5725 u112 112),Z1105,Z1105⟩,⟨Z2319,Z7347,Z2319,Z2319⟩,Z3337,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,Z5749,Z1182,Z1182⟩,⟨(R u62 Z2367 62),(R Z7448 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3517⟩,⟨⟨(R u1 Z389 1),(R Z5312 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1597,Z5859,Z1597,Z1597⟩,⟨Z2634,Z7798,Z2634,Z2634⟩,Z3835⟩,⟨⟨Z683,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z683,Z683⟩,⟨Z1822,Z6743,Z1822,Z1822⟩,(R u126 Z2816 126),Z4929⟩,⟨⟨Z954,(R Z5616 u106 106),Z954,Z954⟩,⟨Z2041,Z6941,Z2041,Z2041⟩,(R u62 (R u57 Z3129 57) 62),(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5215 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1312 u28 28),(R (R Z5773 u106 106) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2451 u112 112),(R Z7525 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3613⟩,⟨⟨(R u76 Z467 76),(R Z5346 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1646,(R Z6131 u28 28),Z1646,Z1646⟩,Z2664,Z3877⟩,⟨⟨(R u71 Z742 71),(R Z5457 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,(R Z6796 u28 28),Z1902,Z1902⟩,(R Z2876 u120 120),Z4958⟩,⟨⟨Z986,(R (R Z5667 u100 100) u106 106),Z986,Z986⟩,⟨(R u121 Z2126 121),Z7074,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R Z3210 u125 125) 126),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5266 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5819 u112 112),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u121 Z2541 121),Z7607,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3703⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1694 65),(R Z6546 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2719,(R Z4282 u90 90)⟩,⟨⟨(R u1 Z817 1),Z5484,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1943,Z6837,Z1943,Z1943⟩,(R u121 Z2952 121),(R Z5002 u106 106)⟩,⟨⟨(R u93 Z1067 93),(R (R Z5703 u100 100) u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7209,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z3261 u125 125),(R (R Z5138 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5292 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 Z1542 126),(R Z5839 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2589,Z7732,Z2589,Z2589⟩,Z3760⟩,⟨⟨(R u93 Z628 93),(R (R Z5395 u90 90) u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1732,Z6713,Z1732,Z1732⟩,(R Z2766 u125 125),(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨Z877,Z5505,Z877,Z877⟩,⟨Z1971,Z6881,Z1971,Z1971⟩,(R u57 Z3020 57),(R Z5036 u112 112)⟩,⟨⟨Z1116,(R Z5730 u124 124),Z1116,Z1116⟩,⟨Z2334,Z7371,Z2334,Z2334⟩,Z3413,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5198 u90 90) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5761 u106 106) u112 112),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z7463,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨(R u65 Z418 65),(R Z5319 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5863 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z7815,Z2643,Z2643⟩,Z3859⟩,⟨⟨Z693,Z5437,Z693,Z693⟩,⟨Z1830,Z6758,Z1830,Z1830⟩,Z2836,Z4936⟩,⟨⟨(R Z966 u84 84),(R (R Z5636 u112 112) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6987,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,(R u62 Z3191 62),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5220 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1363 u28 28),(R Z5778 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7559,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3618⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R Z5353 u90 90) u100 100) u106 106),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1653,(R Z6310 u28 28),Z1653,Z1653⟩,Z2670,Z3881⟩,⟨⟨Z754,(R Z5462 u124 124),Z754,Z754⟩,⟨Z1911,(R Z6808 u28 28),Z1911,Z1911⟩,(R u57 Z2939 57),(R Z4964 u124 124)⟩,⟨⟨Z1023,(R (R Z5671 u100 100) u106 106),Z1023,Z1023⟩,⟨Z2145,Z7089,Z2145,Z2145⟩,(R Z3234 u64 64),(R Z5097 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5271 u106 106),Z267,Z267⟩,⟨(R u93 Z1485 93),Z5823,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2548 121),(R Z7646 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1701 65),(R Z6563 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2731,(R Z4330 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5488 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1950,(R Z6842 u28 28),Z1950,Z1950⟩,(R u121 Z2957 121),Z5008⟩,⟨⟨Z1082,(R Z5709 u106 106),Z1082,Z1082⟩,⟨(R u107 Z2241 107),(R Z7251 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319,(R Z5144 u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5297 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1580 93),(R Z5843 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2602,(R Z7746 u28 28),Z2602,Z2602⟩,Z3778⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6720,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R Z2771 u125 125),(R Z4910 u84 84)⟩,⟨⟨Z897,(R (R (R Z5595 u56 56) u100 100) u120 120),Z897,Z897⟩,⟨Z1975,(R Z6891 u28 28),Z1975,Z1975⟩,(R u57 Z3033 57),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z1127,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1127,Z1127⟩,⟨(R Z2344 u125 125),Z7405,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3428,(R (R Z5174 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5204 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),Z7490,(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),(R Z5323 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R (R Z5870 u56 56) u120 120),Z1633,Z1633⟩,Z2647,Z3863⟩,⟨⟨Z701,(R Z5446 u100 100),Z701,Z701⟩,⟨Z1871,Z6782,Z1871,Z1871⟩,Z2865,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨Z971,(R (R Z5647 u56 56) u120 120),Z971,Z971⟩,⟨Z2083,(R Z6996 u28 28),Z2083,Z2083⟩,(R u126 Z3202 126),(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5241,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1374,(R Z5782 u106 106),Z1374,Z1374⟩,⟨(R u57 Z2512 57),Z7582,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1657,(R Z6362 u28 28),Z1657,Z1657⟩,Z2680,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R u8 Z778 8),(R Z5467 u106 106),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1921,Z6813,Z1921,Z1921⟩,(R u57 Z2943 57),Z4983⟩,⟨⟨(R u93 Z1051 93),(R (R Z5685 u100 100) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2160 u44 44),(R Z7130 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3246,(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5275 u106 106) u124 124),Z293,Z293⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5829 u56 56) u120 120),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2572,(R Z7689 u28 28),Z2572,Z2572⟩,Z3735⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1712,Z6623,Z1712,Z1712⟩,Z2740,(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z5493 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1956,Z6850,Z1956,Z1956⟩,(R (R u121 Z2964 121) u125 125),(R Z5013 u106 106)⟩,⟨⟨Z1095,(R Z5713 u106 106),Z1095,Z1095⟩,⟨Z2310,Z7301,Z2310,Z2310⟩,Z3325,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5302,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1586,(R (R Z5848 u112 112) u124 124),Z1586,Z1586⟩,⟨Z2610,(R Z7753 u28 28),Z2610,Z2610⟩,Z3789⟩,⟨⟨Z653,(R (R Z5406 u90 90) u124 124),Z653,Z653⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z6725,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,(R u62 Z2781 62),(R Z4915 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5602,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),Z6911,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u107 Z3058 107) 121),Z5053⟩,⟨⟨(R u71 Z1163 71),(R (R Z5740 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2351 62),Z7417,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3452,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z5746,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2362 62),(R Z7445 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3503⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5309,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u93 Z1592 93),(R (R Z5854 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2620,(R Z7766 u28 28),Z2620,Z2620⟩,Z3823⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1814 u100 100),(R Z6738 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2806 126),Z4922⟩,⟨⟨Z926,(R Z5613 u106 106),Z926,Z926⟩,⟨(R u71 Z2022 71),Z6938,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5770 u106 106) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2443,(R Z7512 u28 28),Z2443,Z2443⟩,Z3569⟩,⟨⟨Z459,(R (R Z5342 u90 90) u106 106),Z459,Z459⟩,⟨Z1641,Z6022,Z1641,Z1641⟩,Z2661,Z3874⟩,⟨⟨(R u71 Z736 71),(R Z5453 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1898,Z6788,Z1898,Z1898⟩,(R Z2873 u120 120),(R Z4954 u100 100)⟩,⟨⟨Z980,(R (R Z5656 u100 100) u112 112),Z980,Z980⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7061,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3207 126),(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5258 u106 106),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1391,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1391,Z1391⟩,⟨(R u57 Z2525 57),(R Z7595 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3672⟩,⟨⟨(R u76 Z577 76),(R (R Z5366 u90 90) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1672 1),Z6486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5472 u106 106),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1927,Z6831,Z1927,Z1927⟩,(R u57 Z2948 57),(R Z4998 u100 100)⟩,⟨⟨(R u93 Z1060 93),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7182,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R Z3258 u125 125),(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5289 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2584,Z7705,Z2584,Z2584⟩,Z3756⟩,⟨⟨(R u76 Z593 76),(R Z5392 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1726,Z6702,Z1726,Z1726⟩,Z2758,Z4680⟩,⟨⟨Z869,Z5502,Z869,Z869⟩,⟨Z1966,Z6867,Z1966,Z1966⟩,(R u126 (R u121 Z2996 121) 126),(R Z5029 u112 112)⟩,⟨⟨Z1108,Z5726,Z1108,Z1108⟩,⟨Z2320,(R Z7356 u28 28),Z2320,Z2320⟩,Z3341,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5193 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1193,Z1193⟩,⟨(R u62 Z2368 62),(R Z7451 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3519⟩,⟨⟨(R u1 Z392 1),(R (R Z5315 u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1604,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1604,Z1604⟩,⟨Z2635,Z7801,Z2635,Z2635⟩,Z3837⟩,⟨⟨Z686,(R (R (R Z5416 u56 56) u90 90) u120 120),Z686,Z686⟩,⟨Z1824,Z6749,Z1824,Z1824⟩,(R u126 Z2818 126),(R Z4930 u112 112)⟩,⟨⟨Z958,(R Z5625 u112 112),Z958,Z958⟩,⟨(R u8 Z2045 8),(R Z6949 u28 28),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5216,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5775 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2458,(R Z7529 u28 28),Z2458,Z2458⟩,Z3614⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1649,Z6146,Z1649,Z1649⟩,Z2665,Z3878⟩,⟨⟨(R u71 Z745 71),Z5458,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,Z6804,Z1903,Z1903⟩,(R u57 Z2935 57),(R Z4959 u112 112)⟩,⟨⟨Z989,(R (R Z5668 u100 100) u106 106),Z989,Z989⟩,⟨(R u121 Z2128 121),Z7075,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5267,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1479 93),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u121 Z2542 121),Z7613,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5371 u90 90) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u65 Z1695 65),(R Z6550 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2722,(R Z4298 u90 90)⟩,⟨⟨(R u1 Z821 1),(R (R Z5485 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1945,Z6838,Z1945,Z1945⟩,(R u121 Z2953 121),Z5004⟩,⟨⟨Z1072,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z1072,Z1072⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7217 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R Z3263 u125 125),(R Z5140 u84 84)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5294 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2590,(R Z7735 u28 28),Z2590,Z2590⟩,Z3762⟩,⟨⟨(R u93 Z631 93),(R Z5396 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1744,Z6714,Z1744,Z1744⟩,(R Z2767 u125 125),(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨Z879,(R (R (R Z5506 u56 56) u120 120) u124 124),Z879,Z879⟩,⟨Z1972,Z6883,Z1972,Z1972⟩,(R u57 Z3022 57),(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨⟨Z1118,Z5731,Z1118,Z1118⟩,⟨Z2336,Z7377,Z2336,Z2336⟩,Z3424,(R (R Z5170 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5200 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5762 u106 106),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7468,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3528⟩,⟨⟨(R u65 Z421 65),(R (R Z5320 u90 90) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5866 u56 56) u120 120) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z7825,Z2644,Z2644⟩,Z3860⟩,⟨⟨Z696,(R (R Z5440 u56 56) u120 120),Z696,Z696⟩,⟨Z1831,Z6759,Z1831,Z1831⟩,Z2862,(R Z4937 u90 90)⟩,⟨⟨(R Z967 u84 84),Z5639,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z6993 u28 28),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5221,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z5779 u106 106),Z1369,Z1369⟩,⟨(R (R Z2480 u44 44) u64 64),Z7566,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3619⟩,⟨⟨(R u76 Z522 76),(R (R Z5355 u90 90) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1654,Z6322,Z1654,Z1654⟩,Z2674,Z3882⟩,⟨⟨Z758,Z5463,Z758,Z758⟩,⟨Z1914,Z6810,Z1914,Z1914⟩,(R u57 Z2940 57),Z4965⟩,⟨⟨(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R Z5680 u100 100) u112 112),(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨Z2154,(R Z7097 u28 28),Z2154,Z2154⟩,(R Z3235 u64 64),(R Z5098 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5272 u106 106),Z290,Z290⟩,⟨(R u93 Z1487 93),Z5824,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),(R Z7650 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5376 u90 90) u106 106),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u65 Z1703 65),Z6578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2732,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5490 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,(R Z6843 u28 28),Z1951,Z1951⟩,(R u121 Z2961 121),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z1088,(R (R Z5710 u106 106) u112 112),Z1088,Z1088⟩,⟨Z2295,Z7278,Z2295,Z2295⟩,Z3321,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5299,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u93 Z1581 93),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2605,(R Z7748 u28 28),Z2605,Z2605⟩,Z3780⟩,⟨⟨(R u93 Z644 93),(R (R Z5402 u90 90) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6721 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2772,(R (R Z4911 u84 84) u106 106)⟩,⟨⟨Z909,(R Z5598 u106 106),Z909,Z909⟩,⟨Z1976,Z6894,Z1976,Z1976⟩,(R u121 Z3055 121),Z5046⟩,⟨⟨Z1128,(R (R Z5736 u112 112) u124 124),Z1128,Z1128⟩,⟨(R Z2345 u125 125),Z7409,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5766 u106 106) u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2438 107),(R Z7491 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3563⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1634,(R Z5871 u124 124),Z1634,Z1634⟩,Z2649,Z3864⟩,⟨⟨Z702,(R (R Z5447 u100 100) u112 112),Z702,Z702⟩,⟨Z1879,(R Z6783 u28 28),Z1879,Z1879⟩,Z2866,(R Z4944 u90 90)⟩,⟨⟨Z973,(R Z5648 u124 124),Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z6999 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3203 126),(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5244 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1375,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1375,Z1375⟩,⟨(R u57 Z2515 57),Z7586,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1658,Z6394,Z1658,Z1658⟩,Z2681,(R Z4146 u84 84)⟩,⟨⟨(R u76 Z785 76),(R Z5468 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1922,Z6816,Z1922,Z1922⟩,(R u57 Z2944 57),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z1053,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1053,Z1053⟩,⟨Z2161,(R Z7131 u28 28),Z2161,Z2161⟩,Z3247,(R (R Z5117 u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5276 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5830 u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2576,(R Z7690 u28 28),Z2576,Z2576⟩,Z3737⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1717,Z6646,Z1717,Z1717⟩,Z2741,(R Z4510 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5495,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z6856,Z1957,Z1957⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5714 u56 56) u106 106) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2313,Z7302,Z2313,Z2313⟩,Z3326,(R (R Z5151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z5304 u56 56) u120 120),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1588,(R Z5849 u112 112),Z1588,Z1588⟩,⟨Z2611,(R Z7754 u28 28),Z2611,Z2611⟩,Z3801⟩,⟨⟨Z654,(R Z5407 u90 90),Z654,Z654⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6726,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,(R u62 Z2789 62),(R Z4917 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5606 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6924,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121),(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨⟨(R u71 Z1165 71),(R Z5741 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2354 62),Z7428,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3454,(R (R Z5181 u84 84) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27007 ok27007)
