import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s28115 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080947480969412632) (lf 90117) (lf 90117)) (node (lf 100066833784994) (lf 981883680853655604) (lf 100066833784994) (lf 100066833784994)) (node (lf 7449862223) (lf 6124994647185017716744) (lf 7449862223) (lf 7449862223)) (lf 3227943)) (node (node (lf 253963) (lf 1053928081825792028) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 918834386253217846) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 8191291192222633558024) (lf 1794139) (lf 1794139)) (lf 3440987)) (node (node (lf 84023517546408279848181766) (lf 8265006128515753967656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362510377) (lf 954868680830386240) (lf 4362510377) (lf 4362510377)) (node (lf 61029808136231) (lf 7674728321559367811092) (lf 61029808136231) (lf 61029808136231)) (lf 864785690750451723)) (node (node (lf 4228112407) (lf 8855274919476792344620) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 1035940071327170636) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859795) (lf 6494001601647080685604) (lf 1859795) (lf 1859795)) (lf 6641584554839210524696))) (node (node (node (lf 1597603) (lf 8855473066865280729112) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 954862083760619572) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948557) (lf 6051252706886319079432) (lf 16174948557) (lf 16174948557)) (lf 3227961)) (node (node (lf 936845490254872712) (lf 8855491083462813499420) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12953460905) (lf 8855419040162426601526) (lf 12953460905) (lf 12953460905)) (node (lf 1794261) (lf 6272568601973985820684) (lf 1794261) (lf 1794261)) (lf 3408231)) (node (node (lf 18143619751945) (lf 8043699242826365239336) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 8634085138372831739968) (lf 105015911276699) (lf 105015911276699)) (node (lf 1974503) (lf 7453277321781414592534) (lf 1974503) (lf 1974503)) (lf 864791188308672523)) (node (node (lf 123708011454621) (lf 918828888695078956) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 8855491114249139077204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3293443) (lf 7305793449980110340134) (lf 3293443) (lf 3293443)) (lf 7084324427007554584600))) (node (node (node (lf 11074183301) (lf 6715425576528734748700) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 8634085131775761973300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 186922681647172) (lf 8191093033839028895752) (lf 186922681647172) (lf 186922681647172)) (lf 3506497)) (node (node (lf 15944596496403) (lf 7527082322370501181480) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 918836583665827898) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393488019486) (lf 6272640659568023879692) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3187075)) (node (node (lf 32437673615379) (lf 8855401018067335692328) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953575607) (lf 116554944118856) (lf 12953575607) (lf 12953575607)) (node (lf 925803) (lf 7674593216869081333786) (lf 925803) (lf 925803)) (lf 981890277923356683)) (node (node (lf 15235080355) (lf 7084369478396991160372) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142137864) (lf 8855473106447699329120) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3244303) (lf 7674755355251759988778) (lf 3244303) (lf 3244303)) (lf 6863008534118911098904))) (node (node (node (lf 92369178402948) (lf 837755297430192156) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318390292645) (lf 7896071254737473241142) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134423) (lf 8191147077034557440008) (lf 14430134423) (lf 14430134423)) (lf 3178833)) (node (node (lf 6641530511650192507012) (lf 8264961092519480180776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691307031) (lf 918839882200711232) (lf 3691307031) (lf 3691307031)) (node (lf 1843409) (lf 7674521155976508391444) (lf 1843409) (lf 1843409)) (lf 810733698323546123)) (node (node (lf 1279039888305635348) (lf 7527082324569524437036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4765294659) (lf 1053965465221333064) (lf 4765294659) (lf 4765294659)) (node (lf 132507192090855) (lf 7231916398394055458848) (lf 132507192090855) (lf 132507192090855)) (lf 1008923970718318603)) (node (node (lf 6641602578041397330052) (lf 8486340042399976734772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 7674476113383164837896) (lf 42336231399437) (lf 42336231399437)) (node (lf 3277083) (lf 8191264200311683235902) (lf 3277083) (lf 3277083)) (lf 8855274908481676066840)))) (node (node (node (node (lf 155659) (lf 954846690597830680) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1053941275965325364) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 7305586267904576503816) (lf 62127843434573) (lf 62127843434573)) (lf 3162411)) (node (node (lf 647215) (lf 8265096193911231774748) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 8043735279319965663286) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558295504352788506) (lf 5903624713299868942348) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277151)) (node (node (lf 118209782145171) (lf 8855301938875533361192) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056562061215858712) (lf 8043744292016778559552) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 13208400242012120989734) (lf 7453178242589612261398) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 1035922479140667403)) (node (node (lf 35736342732825) (lf 7896071249239915102252) (lf 35736342732825) (lf 35736342732825)) (node (lf 954875284410613892) (lf 8855491109851092566092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798679) (lf 7453250307880231714852) (lf 7986798679) (lf 7986798679)) (lf 756688305114120216))) (node (node (node (lf 1409359877) (lf 6715371533333206204444) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 8043744285419708792884) (lf 11342766217) (lf 11342766217)) (node (lf 5839167571) (lf 7305631303900850290696) (lf 5839167571) (lf 5839167571)) (lf 3391803)) (node (node (lf 1812127763) (lf 774711499716657192) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863656) (lf 1035927976699265078) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1843405) (lf 6272586616372495335436) (lf 1843405) (lf 1843405)) (lf 3285391)) (node (node (lf 88520954929301) (lf 7896161319033439420456) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466155454618) (lf 1080969471202197568) (lf 104466155454618) (lf 104466155454618)) (node (lf 16108011688) (lf 7453367393773962166294) (lf 16108011688) (lf 16108011688)) (lf 963870381587218443)) (node (node (lf 15101075617) (lf 8855392013067104190508) (lf 15101075617) (lf 15101075617)) (node (lf 14362927298) (lf 8855446079352376918102) (lf 14362927298) (lf 14362927298)) (node (lf 3178761) (lf 7674737338654227218470) (lf 3178761) (lf 3178761)) (lf 8855211858086892765208))) (node (node (node (lf 188423) (lf 810733701544968220) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 1080962874132430900) (lf 129205167022243) (lf 129205167022243)) (node (lf 1745107) (lf 7305658325498614562824) (lf 1745107) (lf 1745107)) (lf 3211591)) (node (node (lf 46732801187861) (lf 8264952085320225423400) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 102261292859450) (lf 1482805) (lf 1482805)) (node (lf 14967070935) (lf 7674611223571009454092) (lf 14967070935) (lf 14967070935)) (lf 702645106632753163)) (node (node (lf 102814874558611) (lf 1008898682219397160) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592305) (lf 981902372551442504) (lf 4362592305) (lf 4362592305)) (node (lf 925797) (lf 7453367395972985421850) (lf 925797) (lf 925797)) (lf 119852807815179)) (node (node (lf 29140078338083) (lf 7896026217641687826484) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 8855491124144743727206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178773) (lf 7305793455477668479024) (lf 3178773) (lf 3178773)) (lf 7822239225953552613400))) (node (node (node (lf 614411) (lf 7822284264148849655836) (lf 614411) (lf 614411)) (node (lf 96768634470540) (lf 8486367065097252634678) (lf 96768634470540) (lf 96768634470540)) (node (lf 122609976631495) (lf 7674701293364533772296) (lf 122609976631495) (lf 122609976631495)) (lf 3391829)) (node (node (lf 7822230220957885309060) (lf 8855256902879259574312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 1008911876090298432) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 7674539170375017906196) (lf 6913040483) (lf 6913040483)) (lf 918820090991050763)) (node (node (lf 10805813403) (lf 8486313016404165951532) (lf 10805813403) (lf 10805813403)) (node (lf 13624713411) (lf 131948912345160) (lf 13624713411) (lf 13624713411)) (node (lf 131957436268774) (lf 8191147090228696973344) (lf 131957436268774) (lf 131957436268774)) (lf 1035951066443415563)) (node (node (lf 810742502000967812) (lf 7527136372163099492404) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980293) (lf 6051198663690790535176) (lf 13758980293) (lf 13758980293)) (node (lf 3391773) (lf 8781587035567761784900) (lf 3391773) (lf 3391773)) (lf 7896071238244798824472)))) (node (node (node (node (lf 548883) (lf 8855401009271242670104) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 8043699249423435006004) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395977) (lf 8781325793804024987656) (lf 53331750395977) (lf 53331750395977)) (lf 3309867)) (node (node (lf 1450125) (lf 8855401011470265925660) (lf 1450125) (lf 1450125)) (node (lf 11216124835161333678124) (lf 8634031089679745056822) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569931) (lf 6493920523659648335884) (lf 14698569931) (lf 14698569931)) (lf 3408225)) (node (node (lf 117659959230615) (lf 981877083783888936) (lf 117659959230615) (lf 117659959230615)) (node (lf 1405158271601672216) (lf 8634040102376557953088) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 16040911047) (lf 7453205264187376533526) (lf 16040911047) (lf 16040911047)) (lf 98960878764043)) (node (node (lf 10625612834976808796184) (lf 8855301941074556616748) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630279) (lf 981901273710936148) (lf 1630279) (lf 1630279)) (node (lf 1949918) (lf 7674737337554715590692) (lf 1949918) (lf 1949918)) (lf 8043537104443686584344))) (node (node (node (lf 2483134469) (lf 7895963154052764991516) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 8634040095779488186420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916691) (lf 8781370829800298774536) (lf 14295916691) (lf 14295916691)) (lf 3162431)) (node (node (lf 14161191059) (lf 8043555127638289121320) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 8855491097756464660534) (lf 3959873587) (lf 3959873587)) (node (lf 1679517) (lf 7674539165976971395084) (lf 1679517) (lf 1679517)) (lf 3506545)) (node (node (lf 10268893321) (lf 8486457129393218813992) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 963882476215304264) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407411962059) (lf 7231844337501482516506) (lf 131407411962059) (lf 131407411962059)) (lf 954865381221548043)) (node (node (lf 2885984291) (lf 8855419034664868462636) (lf 2885984291) (lf 2885984291)) (node (lf 126458200121538) (lf 8855473100950141190230) (lf 126458200121538) (lf 126458200121538)) (node (lf 3293449) (lf 7305703380186586021930) (lf 3293449) (lf 3293449)) (lf 7527082313574408159256))) (node (node (node (lf 22541666164741) (lf 7084369465202851627036) (lf 22541666164741) (lf 22541666164741)) (node (lf 128655344099490) (lf 837769591081353270) (lf 128655344099490) (lf 128655344099490)) (node (lf 14295802005) (lf 8781397851398063046664) (lf 14295802005) (lf 14295802005)) (lf 3342663)) (node (node (lf 99516339626131) (lf 8855247895680004816936) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 8265096210403906191418) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556818512) (lf 7453340366678639755276) (lf 193520556818512) (lf 193520556818512)) (lf 837753097467133963)) (node (node (lf 119859250954395) (lf 1053934678895788072) (lf 119859250954395) (lf 119859250954395)) (node (lf 1441187619047604256) (lf 1053959967663112264) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 827437) (lf 8781559990880253329434) (lf 827437) (lf 827437)) (lf 981896874993221643)) (node (node (lf 29140078338053) (lf 8486322028001467220020) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860459299010) (lf 5903588682303826657288) (lf 119860459299010) (lf 119860459299010)) (node (lf 3211543) (lf 7674737344151785357360) (lf 3211543) (lf 3211543)) (lf 819738701776470040))) (node (node (node (lf 9887652997285959254020) (lf 8486367050803601473564) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719399) (lf 963870381587365942) (lf 3288719399) (lf 3288719399)) (node (lf 1761493) (lf 8781532959386884407304) (lf 1761493) (lf 1761493)) (lf 3539285)) (node (node (lf 47830836387863) (lf 8264979106917989695528) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617260679318) (lf 1080969471201968192) (lf 100617260679318) (lf 100617260679318)) (node (lf 15772475619) (lf 7674566191972782178324) (lf 15772475619) (lf 15772475619)) (lf 1008892084880637963)) (node (node (lf 720662262378037388) (lf 819749695013699628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 8855392030659290234956) (lf 14161600707) (lf 14161600707)) (node (lf 16175194321) (lf 7674728328156437577760) (lf 16175194321) (lf 16175194321)) (lf 1080990361923141643)) (node (node (lf 56628540153895) (lf 8265006135112823734324) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 7231790284410349322248) (lf 5436465223) (lf 5436465223)) (node (lf 3178785) (lf 8191291228506517274698) (lf 3178785) (lf 3178785)) (lf 8486367048604578218008)))) (node (node (node (node (lf 1335429) (lf 8855446045267516456984) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 8633995059783214399540) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292552) (lf 6272586614173472079880) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3309873)) (node (node (lf 1712265) (lf 1035913683048103964) (lf 1712265) (lf 1712265)) (node (lf 132503030833321) (lf 963870382527004726) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245066907) (lf 7453151215494289850380) (lf 122610245066907) (lf 122610245066907)) (lf 3539297)) (node (node (lf 1677910037) (lf 1053934678895558696) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371814629402) (lf 8634058116775067467840) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143526567) (lf 7674593214670058078230) (lf 131407143526567) (lf 131407143526567)) (lf 981883680853491723)) (node (node (lf 10805813401) (lf 94564711465004) (lf 10805813401) (lf 10805813401)) (node (lf 56630151012419) (lf 1035944469373681748) (lf 56630151012419) (lf 56630151012419)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075)) (lf 8633832914803465977880))) (node (node (node (lf 13221568645) (lf 8855193845887406506012) (lf 13221568645) (lf 13221568645)) (node (lf 58827831861283) (lf 8634058110177997701172) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698569923) (lf 7231862342004387381256) (lf 14698569923) (lf 14698569923)) (lf 3309887)) (node (node (lf 12013756563) (lf 6715425583125804515368) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8265006138411358617658) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001999) (lf 7453205258689818394636) (lf 53332690001999) (lf 53332690001999)) (lf 3506547)) (node (node (lf 1269787) (lf 8265105207707556298792) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 1080976068271767624) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130857656139978) (lf 8191075029336124031002) (lf 130857656139978) (lf 130857656139978)) (lf 1035930175722176523)) (node (node (lf 12013838499) (lf 1053936877919043628) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 8855473103149164445786) (lf 44535120437257) (lf 44535120437257)) (node (lf 3244301) (lf 7674728333653995716650) (lf 3244301) (lf 3244301)) (lf 8264952076524132401176))) (node (node (node (lf 9740205143286557491204) (lf 8264961085922410414108) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288703019) (lf 8855274924974350483510) (lf 3288703019) (lf 3288703019)) (node (lf 12618104422856248672278) (lf 7231916385199915925512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162443)) (node (node (lf 117110136316053) (lf 7527091329569755938856) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148048020) (lf 1008908577824047162) (lf 12148048020) (lf 12148048020)) (node (lf 15101321425) (lf 8191264172823892541452) (lf 15101321425) (lf 15101321425)) (lf 963853888912556043)) (node (node (lf 18143888236565) (lf 8855491090059883266088) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567392) (lf 1053962166686400584) (lf 12953567392) (lf 12953567392)) (node (lf 110620845065368920025317422) (lf 7231871362397781671968) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 981901273039798283)) (node (node (lf 99517413499043) (lf 837768491569725492) (lf 99517413499043) (lf 99517413499043)) (node (lf 128657491845314) (lf 6493884492663606050824) (lf 128657491845314) (lf 128657491845314)) (node (lf 3326231) (lf 7305793463174249873470) (lf 3326231) (lf 3326231)) (lf 837753098406936600))) (node (node (node (lf 13758603405) (lf 954848888547246108) (lf 13758603405) (lf 13758603405)) (node (lf 4228243499) (lf 1035927976699035702) (lf 4228243499) (lf 4228243499)) (node (lf 15101239449) (lf 8781541966586139164680) (lf 15101239449) (lf 15101239449)) (lf 3473751)) (node (node (lf 47832447049751) (lf 7527136365566029725736) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421721) (lf 8855355995265201438784) (lf 3691421721) (lf 3691421721)) (node (lf 15772442787) (lf 7453277320681902964756) (lf 15772442787) (lf 15772442787)) (lf 864783491727163403)) (node (node (lf 6375612447) (lf 8633895976193365557292) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 981896875664425036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974899) (lf 8781541979780278698016) (lf 974899) (lf 974899)) (lf 702645109585575960)) (node (node (lf 88859811120685952419553286) (lf 8855301945472603127860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 8191020976244990836744) (lf 6375989323) (lf 6375989323)) (lf 3293473) (lf 954846689523990552))))) (node (node (node (node (node (lf 155653) (lf 918817893578801176) (lf 155653) (lf 155653)) (node (lf 126455112851618) (lf 1008905279020531764) (lf 126455112851618) (lf 126455112851618)) (node (lf 1712209) (lf 6272568599774962565128) (lf 1712209) (lf 1712209)) (lf 3260711)) (node (node (lf 385035) (lf 1080949679992668188) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 8633995060882726027318) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8781587002582412951560) (lf 52232909840411) (lf 52232909840411)) (lf 3490139)) (node (node (lf 84023517546408279781031942) (lf 864783494143279144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362510361) (lf 8486457142587358347328) (lf 4362510361) (lf 4362510361)) (node (lf 13208400242012121219142) (lf 7674737328758622568468) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 94562832187403)) (node (node (lf 6375596055) (lf 864785691287486508) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 1053954470105088076) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859763) (lf 7305658340891777351716) (lf 1859763) (lf 1859763)) (lf 6715371531134182948888))) (node (node (node (lf 106663500726404) (lf 8855491081263790243864) (lf 106663500726404) (lf 106663500726404)) (node (lf 11342766245) (lf 8486457135990288580660) (lf 11342766245) (lf 11342766245)) (node (lf 16175079633) (lf 6125039683181291503624) (lf 16175079633) (lf 16175079633)) (lf 3277113)) (node (node (lf 1204243) (lf 6641602578033813061672) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 1008906378800791606) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794253) (lf 7231799293808627335180) (lf 1794253) (lf 1794253)) (lf 3457383)) (node (node (lf 2214797333) (lf 918826689671823400) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 8855446067257749012544) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175128745) (lf 7674638250666331865110) (lf 16175128745) (lf 16175128745)) (lf 100060390408203)) (node (node (lf 12953329817) (lf 8633995055385167888428) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821735768226848774) (lf 981902373222563926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163)) (lf 7527046284777389129752))) (node (node (node (lf 13221666949) (lf 7084360458003596869660) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 8855446060660679245876) (lf 102815948431523) (lf 102815948431523)) (node (lf 186922681647124) (lf 6272640657369000624136) (lf 186922681647124) (lf 186922681647124)) (lf 3522881)) (node (node (lf 29139004497941) (lf 7822230227550390878248) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 954865381221662778) (lf 12550824099) (lf 12550824099)) (node (lf 12913148743045081579550) (lf 7453232280287582666764) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3219847)) (node (node (lf 85231410240267290920763402) (lf 981877084455125032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 1035944469373550664) (lf 12819325111) (lf 12819325111)) (node (lf 876645) (lf 7453250302382673575962) (lf 876645) (lf 876645)) (lf 1008911876090232843)) (node (node (lf 12013887651) (lf 819754093060210740) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8855491120846208843872) (lf 1663051) (lf 1663051)) (node (lf 3260687) (lf 8191264189316566958122) (lf 3260687) (lf 3260687)) (lf 7084369463003828371480))) (node (node (node (lf 106507) (lf 837755299309240348) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967038151) (lf 7231979435594699227144) (lf 14967038151) (lf 14967038151)) (lf 3244369)) (node (node (lf 7822122132367603810436) (lf 819747497869492264) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 954868679756546112) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843361) (lf 7231817312605183361044) (lf 1843361) (lf 1843361)) (lf 819740897712504843)) (node (node (lf 1279039888305635340) (lf 7822230229749414133804) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033730115) (lf 1080987063388209224) (lf 5033730115) (lf 5033730115)) (node (lf 16175194347) (lf 7305703374689027883040) (lf 16175194347) (lf 16175194347)) (lf 1008926169741606923)) (node (node (lf 810742502202319010) (lf 8633913994989921583156) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388872717) (lf 5534689829625983565832) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467)) (lf 864774696171208728)))) (node (node (node (node (lf 286731) (lf 8855392002071987912728) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 1080962874132201524) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 7453160220494521352200) (lf 53331750412361) (lf 53331750412361)) (lf 3195179)) (node (node (lf 9961593105864873558022) (lf 954848889621086236) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 62126769446953) (lf 8265096208204882935862) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070931) (lf 6051198665889813790732) (lf 14967070931) (lf 14967070931)) (lf 3318163)) (node (node (lf 100065759912082) (lf 918826688061177896) (lf 100065759912082) (lf 100065759912082)) (node (lf 1405158271735988264) (lf 8265105220901695832128) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 16040911075) (lf 6493974572352735019030) (lf 16040911075) (lf 16040911075)) (lf 819754091852234763)) (node (node (lf 53328528777241) (lf 864785693166534700) (lf 53328528777241) (lf 53328528777241)) (node (lf 112163408068740) (lf 963886875201421396) (lf 112163408068740) (lf 112163408068740)) (node (lf 7986798647) (lf 7305703376888051138596) (lf 7986798647) (lf 7986798647)) (lf 7527028270378879615000))) (node (node (node (lf 2483101701) (lf 7084306414808068325404) (lf 2483101701) (lf 2483101701)) (node (lf 11879653541) (lf 8265105214304626065460) (lf 11879653541) (lf 11879653541)) (node (lf 6107603027) (lf 7453205256490795139080) (lf 6107603027) (lf 6107603027)) (lf 3440955)) (node (node (lf 10134659219) (lf 7527046293573482151976) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1053942375477182518) (lf 1466419) (lf 1466419)) (node (lf 1843357) (lf 7231817308207136849932) (lf 1843357) (lf 1843357)) (lf 3309935)) (node (node (lf 84122774184073) (lf 8043735271623384268840) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816283967642) (lf 8855473088855513284672) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925227) (lf 7674728322658879438870) (lf 1925227) (lf 1925227)) (lf 981884780365135883)) (node (node (lf 1008911880453062808) (lf 963864884968865836) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15436669122) (lf 1035945568885309526) (lf 15436669122) (lf 15436669122)) (node (lf 3211529) (lf 7674755353052736733222) (lf 3211529) (lf 3211529)) (lf 6715425574329711493144))) (node (node (node (lf 319495) (lf 8486313007608072929308) (lf 319495) (lf 319495)) (node (lf 102266125508770) (lf 8634112153373526245428) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916693) (lf 7453232278088559411208) (lf 14295916693) (lf 14295916693)) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 810740298614734888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187621) (lf 1053944574500208698) (lf 3557187621) (lf 3557187621)) (node (lf 123160269373654) (lf 7305703363693911605260) (lf 123160269373654) (lf 123160269373654)) (lf 756688302966505483)) (node (node (lf 120409073868947) (lf 8486511172588747358248) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592289) (lf 1008923970718318664) (lf 4362592289) (lf 4362592289)) (node (lf 925773) (lf 7453376403172240179226) (lf 925773) (lf 925773)) (lf 123151745351691)) (node (node (lf 29140078370853) (lf 8043600170231632674868) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206375243971) (lf 5460866824533992112136) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195157) (lf 7453367408067613327408) (lf 3195157) (lf 3195157)) (lf 7896026202248525037592))) (node (node (node (lf 1155085) (lf 7896071240443822080028) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 8633941017687197483062) (lf 95119165653132) (lf 95119165653132)) (node (lf 118211661586583) (lf 7453367386077380771848) (lf 118211661586583) (lf 118211661586583)) (lf 3424597)) (node (node (lf 1237015) (lf 837761894499958824) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 105559827742784) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 7231844334202947633172) (lf 7181475939) (lf 7181475939)) (lf 954848888546885643)) (node (node (lf 10537361557) (lf 8633886968994110799916) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 1080992560946430024) (lf 14161584323) (lf 14161584323)) (node (lf 1974385) (lf 7453340377673756033056) (lf 1974385) (lf 1974385)) (lf 126450683117579)) (node (node (lf 810742502202318980) (lf 7822284277342989189172) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13758931085) (lf 6124985639985762959368) (lf 13758931085) (lf 13758931085)) (node (lf 3440925) (lf 7674755370644922777670) (lf 3440925) (lf 3440925)) (lf 8043645190834743672856)))) (node (node (node (node (lf 548899) (lf 981868288362102808) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 8265060178308352278580) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 5903651732698609958920) (lf 62127843418185) (lf 62127843418185)) (lf 3178801)) (node (node (lf 1712269) (lf 981870487385358364) (lf 1712269) (lf 1712269)) (node (lf 11216124835161333678120) (lf 8855392018564662329398) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698569883) (lf 7010429357724455305228) (lf 14698569883) (lf 14698569883)) (lf 3440993)) (node (node (lf 117659959222418) (lf 1008898681950765096) (lf 117659959222418) (lf 117659959222418)) (node (lf 1531963) (lf 8855401031261475225664) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 8191075027137100775446) (lf 16040911015) (lf 16040911015)) (lf 918833285130780683)) (node (node (lf 10625756950164884652056) (lf 918828887084433452) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 56629748359235) (lf 8855419056655101018196) (lf 56629748359235) (lf 56629748359235)) (node (lf 1949886) (lf 7453250308979743342630) (lf 1949886) (lf 1949886)) (lf 8264898033328603856920))) (node (node (node (lf 4630618117) (lf 8264898035527627112476) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8855401024664405458996) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 6125057697579801018376) (lf 14698602707) (lf 14698602707)) (lf 3211583)) (node (node (lf 10403111059) (lf 774711501595705384) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 864793387868880954) (lf 3959840787) (lf 3959840787)) (node (lf 1008926177527169180) (lf 6125039685380314759180) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3359091)) (node (node (lf 10805780629) (lf 8634031081983163662376) (lf 10805780629) (lf 10805780629)) (node (lf 96111964126363120197550110) (lf 1008918473160097864) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407411962027) (lf 7305631313796454940698) (lf 131407411962027) (lf 131407411962027)) (lf 963872580610506763)) (node (node (lf 2886000675) (lf 1008900881242652716) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8855491115348650704982) (lf 44535120453701) (lf 44535120453701)) (node (lf 3326217) (lf 7453277332776530870314) (lf 3326217) (lf 3326217)) (lf 7822230218754297856024))) (node (node (node (lf 40133852209157) (lf 819740898920677404) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 7231889363602151653384) (lf 1761367) (lf 1761367)) (lf 3408201)) (node (node (lf 117110136283283) (lf 6863008542915004121128) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148162724) (lf 954865382295502906) (lf 12148162724) (lf 12148162724)) (node (lf 193520556818464) (lf 7453367388276404027404) (lf 193520556818464) (lf 193520556818464)) (lf 864774695634010123)) (node (node (lf 981886983818403986) (lf 1080956277062664232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691323553) (lf 1080981565829988424) (lf 106115691323553) (lf 106115691323553)) (node (lf 630829) (lf 6125057710773940551712) (lf 630829) (lf 630829)) (lf 1008918473160097803)) (node (node (lf 55528894341157) (lf 8633895980591412068404) (lf 55528894341157) (lf 55528894341157)) (node (lf 128656552321218) (lf 6051162634893771505672) (lf 128656552321218) (lf 128656552321218)) (node (lf 3227927) (lf 7674755358550294872112) (lf 3227927) (lf 3227927)) (lf 8486322012608304431128))) (node (node (node (lf 9887797112474035109892) (lf 8633941003393546321948) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4228259887) (lf 981884780365283382) (lf 4228259887) (lf 4228259887)) (node (lf 1843415) (lf 7453376393276635529224) (lf 1843415) (lf 1843415)) (lf 3359063)) (node (node (lf 47832447000599) (lf 837761896379007016) (lf 47832447000599) (lf 47832447000599)) (node (lf 104465886920854) (lf 7822338327135587500096) (lf 104465886920854) (lf 104465886920854)) (node (lf 15504007363) (lf 7453232284685629177876) (lf 15504007363) (lf 15504007363)) (lf 1035913683047514123)) (node (node (lf 2214846491) (lf 7822239236948668891180) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 8043744298613848326220) (lf 15235342531) (lf 15235342531)) (node (lf 16175194289) (lf 8781532972581023940640) (lf 16175194289) (lf 16175194289)) (lf 6198808653873847435288)) (node (node (lf 88858040197222780681601030) (lf 864790091213045812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (lf 3211553) (lf 8633941001194523066392)))) (node (node (node (node (lf 1597573) (lf 1035911484024848408) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 8855355988668131672116) (lf 2751766537) (lf 2751766537)) (node (lf 12396716465226540220488) (lf 6493947543058389352456) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3522869)) (node (node (lf 1450145) (lf 1053928081826021404) (lf 1450145) (lf 1450145)) (node (lf 12953460909) (lf 8486466144289054965814) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 7674512144379207122956) (lf 122610245001371) (lf 122610245001371)) (lf 3391845)) (node (node (lf 18143619768329) (lf 1080956277062434856) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814563866) (lf 8855419045659984740416) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 127008828350631) (lf 7453250300183650320406) (lf 127008828350631) (lf 127008828350631)) (lf 98962757812235)) (node (node (lf 106113677893785) (lf 1053936877918814252) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687883331) (lf 1053958868151599188) (lf 56630687883331) (lf 56630687883331)) (node (lf 3195139) (lf 7453277330577507614758) (lf 3195139) (lf 3195139)) (lf 8855193843688383250456))) (node (node (node (lf 10000375941) (lf 774704902646890524) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8855419039062914973748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 7305649318299359805448) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 14161240211) (lf 6862999535715749363752) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 864793389747929146) (lf 12148170899) (lf 12148170899)) (node (lf 53332690001951) (lf 7674566187574735667212) (lf 53332690001951) (lf 53332690001951)) (lf 3539315)) (node (node (lf 32437673631771) (lf 963862685945610280) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 963886874261880904) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130857656139946) (lf 7453223280784909303834) (lf 130857656139946) (lf 130857656139946)) (lf 105557948629003)) (node (node (lf 15235063971) (lf 1080958476085919788) (lf 15235063971) (lf 15235063971)) (node (lf 1477224663142154308) (lf 1035951066443448416) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3293453) (lf 7453376411968333201450) (lf 3293453) (lf 3293453)) (lf 810731502521712664))) (node (node (node (lf 9740205152082650513412) (lf 819740900799725596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 864791188845625398) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104419007622332438) (lf 7305703361494888349704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195211)) (node (node (lf 99516339626117) (lf 7822239234749645635624) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 8855446063959214129210) (lf 1499191) (lf 1499191)) (node (lf 15101321425) (lf 5903633724897170210836) (lf 15101321425) (lf 15101321425)) (lf 981868287690473483)) (node (node (lf 18143888236557) (lf 6715425585324827770924) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624206496) (lf 1080983764853276744) (lf 106115624206496) (lf 106115624206496)) (node (lf 13503521126143666798638) (lf 7305658338692754096160) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1035944469373550603)) (node (node (lf 99517413531813) (lf 7896044232040197341236) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 7231754255613330292744) (lf 1679437) (lf 1679437)) (node (lf 3162395) (lf 7674728344649111994430) (lf 3162395) (lf 3162395)) (lf 7527109335172172431384))) (node (node (node (lf 13758734477) (lf 981870486714122268) (lf 13758734477) (lf 13758734477)) (node (lf 7449468971) (lf 1080963973643829302) (lf 7449468971) (lf 7449468971)) (node (lf 1745049) (lf 7674755336560062316552) (lf 1745049) (lf 1745049)) (lf 3490135)) (node (node (lf 84022336846697872777953286) (lf 7822284270745919422504) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362526761) (lf 7896161332227578953792) (lf 4362526761) (lf 4362526761)) (node (lf 1053968771877191842) (lf 7674638249566820237332) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 92363808899083)) (node (node (lf 2080595991) (lf 8855256905078282829868) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 7674755349754201849888) (lf 811091) (lf 811091)) (lf 702645111464624152)) (node (node (lf 88859811120685952352403462) (lf 918833285130944564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 5682272789415183171592) (lf 7449731147) (lf 7449731147)) (lf 3227941) (lf 981868287690866712))))) (node (node (node (node (node (lf 286725) (lf 8633995044390051610648) (lf 286725) (lf 286725)) (node (lf 126456052383911) (lf 98962757976116) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535523156041) (lf 6493929528659879837704) (lf 44535523156041) (lf 44535523156041)) (lf 3309863)) (node (node (lf 385055) (lf 8265060165114212745244) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 8855355989767643299894) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558297154224275530) (lf 5534689831825006821388) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539291)) (node (node (lf 100615582834835) (lf 8486367057400671240232) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557105689) (lf 8634031095177303195712) (lf 3557105689) (lf 3557105689)) (node (lf 13208400242012121219110) (lf 7674755343157132083220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 954857684640038923)) (node (node (lf 6375858207) (lf 7527136367765052981292) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1080976068271964236) (lf 55531042086981) (lf 55531042086981)) (node (lf 1728691) (lf 7453232293481722200100) (lf 1728691) (lf 1728691)) (lf 6862945483724127797272))) (node (node (node (lf 1089541) (lf 6346436651858344083484) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 8634031088580233429044) (lf 97318121824393) (lf 97318121824393)) (node (lf 131956429430988) (lf 6493974564656153624584) (lf 131956429430988) (lf 131956429430988)) (lf 3309881)) (node (node (lf 1543675923) (lf 6715389554328785485864) (lf 1543675923) (lf 1543675923)) (node (lf 16174686377) (lf 8486511180285328752694) (lf 16174686377) (lf 16174686377)) (node (lf 1794205) (lf 7453160222693544607756) (lf 1794205) (lf 1794205)) (lf 3162479)) (node (node (lf 1677893641) (lf 8486421100596199784488) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 1035933474257403968) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892521) (lf 7453340372176197894166) (lf 1892521) (lf 1892521)) (lf 918834384642424843)) (node (node (lf 15100813465) (lf 8855355984270085161004) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768159698950) (lf 8855419057754612645974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935)) (lf 7822194189957278826520))) (node (node (node (lf 13221798021) (lf 810733699665920028) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 1035926877187637300) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531270608053633044) (lf 6494001586253917896712) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3547567)) (node (node (lf 46731190542357) (lf 7896017203845363302440) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 981886979388538938) (lf 12550824083) (lf 12550824083)) (node (lf 15101321435) (lf 7231889365801174908940) (lf 15101321435) (lf 15101321435)) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 8486484150990983086120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583414) (lf 1053958868151468104) (lf 105565935583414) (lf 105565935583414)) (node (lf 876621) (lf 7453277323980437848090) (lf 876621) (lf 876621)) (lf 105559827677195)) (node (node (lf 15235113123) (lf 7527091336166825705524) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1080990361923141732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3293455) (lf 8781559999676346351658) (lf 3293455) (lf 3293455)) (lf 819738699897421848))) (node (node (node (lf 221195) (lf 8855274910680699322396) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 8265006136212335362102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967038103) (lf 7305766411889671651336) (lf 14967038103) (lf 14967038103)) (lf 3342673)) (node (node (lf 7822230220957885309074) (lf 8486322021404397453352) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841255) (lf 963875879145504832) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101206689) (lf 7305604288900155785236) (lf 15101206689) (lf 15101206689)) (lf 837755296490422283)) (node (node (lf 1279038238836817932) (lf 7896017206044386557996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 126450683117640) (lf 5033746499) (lf 5033746499)) (node (lf 16175194343) (lf 7453277327278972731424) (lf 16175194343) (lf 16175194343)) (lf 119853479051275)) (node (node (lf 774711505958748292) (lf 8855274923874838855732) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082885) (lf 5682263782215928414216) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326235) (lf 8191246189211708604484) (lf 3326235) (lf 3326235)) (lf 7527136356769936703512)))) (node (node (node (node (lf 548875) (lf 8043744270026546003992) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 7822338320538517733428) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 7674521149379438624776) (lf 62127843434569) (lf 62127843434569)) (lf 3244331)) (node (node (lf 1155209) (lf 8855392004271011168284) (lf 1155209) (lf 1155209)) (node (lf 11215908654132681343016) (lf 954863183272247350) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070923) (lf 6124985642184786214924) (lf 14967070923) (lf 14967070923)) (lf 3342687)) (node (node (lf 117657945956498) (lf 954855485617012776) (lf 117657945956498) (lf 117657945956498)) (node (lf 1405152774043533336) (lf 963875880085143616) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15504007367) (lf 7231844335302459260950) (lf 15504007367) (lf 15504007367)) (lf 837768490630152203)) (node (node (lf 53330676293661) (lf 8486367059599694495788) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561454579844) (lf 8855401042256591503444) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986667575) (lf 7453277329477995986980) (lf 7986667575) (lf 7986667575)) (lf 7822176175558769311768))) (node (node (node (lf 4630585349) (lf 756690504137375772) (lf 4630585349) (lf 4630585349)) (node (lf 11342749833) (lf 963869283015376948) (lf 11342749833) (lf 11342749833)) (node (lf 6107619411) (lf 7674566185375712411656) (lf 6107619411) (lf 6107619411)) (lf 3506491)) (node (node (lf 10403094675) (lf 7822194198753371848744) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1080963973644058678) (lf 3691421747) (lf 3691421747)) (node (lf 1745101) (lf 7305604284502109274124) (lf 1745101) (lf 1745101)) (lf 3408241)) (node (node (lf 10268893333) (lf 8265096200508301541416) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 8855491103254022799424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181262891) (lf 7674737329858134196246) (lf 7181262891) (lf 7181262891)) (lf 1008906378532012043)) (node (node (lf 1335331) (lf 8855401020266358947884) (lf 1335331) (lf 1335331)) (node (lf 126458200121538) (lf 1053959967663226966) (lf 126458200121538) (lf 126458200121538)) (node (lf 3227913) (lf 8191264187117543702566) (lf 3227913) (lf 3227913)) (lf 7084360455804573614104))) (node (node (node (lf 581639) (lf 8633886960198017777692) (lf 581639) (lf 581639)) (node (lf 128654404575394) (lf 8855473082258443518004) (lf 128654404575394) (lf 128654404575394)) (node (lf 1745093) (lf 7674593206973476683784) (lf 1745093) (lf 1745093)) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 8486313014205142695976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557072917) (lf 1080966172667084858) (lf 3557072917) (lf 3557072917)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (lf 774702701744422923)) (node (node (lf 102265051635858) (lf 8855446054063609479208) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356162593) (lf 117654455763016) (lf 35738356162593) (lf 35738356162593)) (node (lf 925741) (lf 7674755346455666966554) (lf 925741) (lf 925741)) (lf 954875276826345483)) (node (node (lf 55528357437477) (lf 8264961099116549947444) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 5534653800828964536328) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227925) (lf 7674728336952530599984) (lf 3227925) (lf 3227925)) (lf 8043600154838469885976))) (node (node (node (lf 42333143932933) (lf 8265006121918684200988) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768634421388) (lf 8855301946572114755638) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976533143) (lf 7674728314962298044424) (lf 122609976533143) (lf 122609976533143)) (lf 3473749)) (node (node (lf 30238247673875) (lf 7527109343968265453608) (lf 30238247673875) (lf 30238247673875)) (node (lf 104465887019174) (lf 1035933474257174592) (lf 104465887019174) (lf 104465887019174)) (node (lf 7181492323) (lf 7305631310497920057364) (lf 7181492323) (lf 7181492323)) (lf 963856087935844363)) (node (node (lf 10805813397) (lf 8855247897879028072492) (lf 10805813397) (lf 10805813397)) (node (lf 15235326147) (lf 8265096220299510841420) (lf 15235326147) (lf 15235326147)) (node (lf 62129856716849) (lf 7305793446681575456800) (lf 62129856716849) (lf 62129856716849)) (lf 131948912345095)) (node (node (lf 1368103) (lf 7896071253637961613364) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 6272559592575707807752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3490077) (lf 8191264204709729747014) (lf 3490077) (lf 3490077)) (lf 8265006119719660945432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855419023669752184856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 918833286741590068) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 6051225685288554807304) (lf 62128917192781) (lf 62128917192781)) (lf 3211569)) (node (node (lf 1319049) (lf 1008892085149630492) (lf 1319049) (lf 1319049)) (node (lf 106114751766697) (lf 8043744286519220420662) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698504347) (lf 7231790286609372577804) (lf 14698504347) (lf 14698504347)) (lf 3490145)) (node (node (lf 1253401) (lf 92365688209448) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 981890278594658368) (lf 34638576050203) (lf 34638576050203)) (node (lf 15503777959) (lf 6494001593950499291158) (lf 15503777959) (lf 15503777959)) (lf 954862082686615563)) (node (node (lf 10625756967207516225564) (lf 954857684640268332) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630151028807) (lf 1008922871475208276) (lf 56630151028807) (lf 56630151028807)) (node (lf 1818814) (lf 7674611237864660615206) (lf 1818814) (lf 1818814)) (lf 756688306993168408))) (node (node (node (lf 10000343173) (lf 756690506016423964) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 981883681524891700) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 6272631650169745866760) (lf 14430134467) (lf 14430134467)) (lf 3244351)) (node (node (lf 12013723795) (lf 8486276985408123666472) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 7822284280641524072506) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 7231844329804901122060) (lf 1826911) (lf 1826911)) (lf 3424627)) (node (node (lf 10268876937) (lf 8855392010868080934952) (lf 10268876937) (lf 10268876937)) (node (lf 11732417495893935570974) (lf 112156897542216) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407411765419) (lf 7453205266386399789082) (lf 131407411765419) (lf 131407411765419)) (lf 981886979388424203)) (node (node (lf 11208532131) (lf 8855446056262632734764) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1053962166686482522) (lf 40136939708425) (lf 40136939708425)) (node (lf 3178765) (lf 7453340383171314171946) (lf 3178765) (lf 3178765)) (lf 7896017195049270280216))) (node (node (node (lf 40134926082057) (lf 7822239228152575868956) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 8264979114614571089974) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 7453250292487068925960) (lf 52232641372183) (lf 52232641372183)) (lf 3424585)) (node (node (lf 99516339658901) (lf 7084369471799921393704) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148162708) (lf 8855392020763685584954) (lf 12148162708) (lf 12148162708)) (node (lf 193520556703776) (lf 7453376395475658784780) (lf 193520556703776) (lf 193520556703776)) (lf 918817891967762443)) (node (node (lf 119859250946194) (lf 8634112146776456478760) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115624206496) (lf 119853479051336) (lf 106115624206496) (lf 106115624206496)) (node (lf 1957999) (lf 7305649331493499338784) (lf 1957999) (lf 1957999)) (lf 1035940071326973963)) (node (node (lf 88253503491431971867082756) (lf 8855256909476329340980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128657491853515) (lf 6124949611188743929864) (lf 128657491853515) (lf 128657491853515)) (node (lf 3277079) (lf 8191264192615101841456) (lf 3277079) (lf 3277079)) (lf 8855256894083166552088))) (node (node (node (lf 9887797121270128132100) (lf 8855301932278463594524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449485359) (lf 1008906378532159542) (lf 7449485359) (lf 7449485359)) (node (lf 1761433) (lf 7674737322161552801800) (lf 1761433) (lf 1761433)) (lf 3408215)) (node (node (lf 47830836371475) (lf 8855274917277769089064) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362526773) (lf 918839883811356736) (lf 4362526773) (lf 4362526773)) (node (lf 15504007331) (lf 8781397857995132813332) (lf 15504007331) (lf 15504007331)) (lf 1080949679992307723)) (node (node (lf 2214846487) (lf 819749696892747820) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 963882477154910284) (lf 14161633475) (lf 14161633475)) (node (lf 16174948529) (lf 7453376406470775062560) (lf 16174948529) (lf 16174948529)) (lf 6715317487938654404632)) (node (node (lf 88859811084653856798556166) (lf 8486367063997741006900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 7453151213295266594824) (lf 7449747535) (lf 7449747535)) (lf 3244321) (lf 8855301930079440338968)))) (node (node (node (node (lf 1335443) (lf 1053925882802765848) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 7896161325630509187124) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078771784) (lf 7453178234893030866952) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3178809)) (node (node (lf 1712289) (lf 1080949679992897564) (lf 1712289) (lf 1712289)) (node (lf 132504104607917) (lf 8855401025763917086774) (lf 132504104607917) (lf 132504104607917)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457381)) (node (node (lf 2214797335) (lf 7822338313941447966760) (lf 2214797335) (lf 2214797335)) (node (lf 1414162721943142426) (lf 1008911876358930496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143297191) (lf 7231916392896497319958) (lf 131407143297191) (lf 131407143297191)) (lf 1080962874132037643)) (node (node (lf 12953329821) (lf 1080958476085690412) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 1080980466318475348) (lf 56630687948871) (lf 56630687948871)) (node (lf 3227907) (lf 7453340380972290916390) (lf 3227907) (lf 3227907)) (lf 6641602569237720039448))) (node (node (node (lf 11074117765) (lf 774704904525938716) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1008905279289163828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 7453223270889304653832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3375425)) (node (node (lf 7748434236364146507923) (lf 7084360464600666636328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 8486367067296275890234) (lf 12550856883) (lf 12550856883)) (node (lf 105784551419033653416149022) (lf 7305649320498383061004) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619)) (node (node (lf 32437539397651) (lf 8486466136592473571368) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405495) (lf 981901273039798344) (lf 106115691405495) (lf 106115691405495)) (node (lf 130857655943338) (lf 7010510430214329516058) (lf 130857655943338) (lf 130857655943338)) (lf 954868679756480523)) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 1477220814650114056) (lf 1053965465221365856) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3162383) (lf 7674737340853250474026) (lf 3162383) (lf 3162383)) (lf 8633886957998994522136))) (node (node (node (lf 9740205152083657170950) (lf 8486322014807327686684) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3020251149) (lf 7527136373262611120182) (lf 3020251149) (lf 3020251149)) (node (lf 14967038163) (lf 7453277314084833198088) (lf 14967038163) (lf 14967038163)) (lf 3293515)) (node (node (lf 117110136348821) (lf 7896026211044618059816) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309031) (lf 1080966172667314234) (lf 4228309031) (lf 4228309031)) (node (lf 15101321377) (lf 7231799298206673846292) (lf 15101321377) (lf 15101321377)) (lf 1008889885857349643)) (node (node (lf 15944730714125) (lf 7084360466799689891884) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953452704) (lf 123152013983816) (lf 12953452704) (lf 12953452704)) (node (lf 13503521126143398363182) (lf 7453232291282698944544) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080980466318344203)) (node (node (lf 99517145063557) (lf 8264979113515059462196) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921925) (lf 7305541231908302716936) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195163) (lf 7674737351848366751806) (lf 3195163) (lf 3195163)) (lf 837753100285984792))) (node (node (node (lf 112711552835717) (lf 85768618442780) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 7822338321638029361206) (lf 4228243495) (lf 4228243495)) (node (lf 1843353) (lf 8191264170624869285896) (lf 1843353) (lf 1843353)) (lf 3359067)) (node (node (lf 84023517438318590189256710) (lf 7896071247040891846696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362526745) (lf 8043735284817523802176) (lf 4362526745) (lf 4362526745)) (node (lf 1603336999258325028) (lf 7453340371076686266388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1080956277062172683)) (node (node (lf 4228112411) (lf 837764093523214380) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 1008918473428697164) (lf 46734412128323) (lf 46734412128323)) (node (lf 811059) (lf 8191264183819008819232) (lf 811059) (lf 811059)) (lf 8855139800492854706200)) (node (node (lf 127005875314855) (lf 954862082686779444) (lf 127005875314855) (lf 127005875314855)) (node (lf 6375989319) (lf 5903633718300100444168) (lf 6375989319) (lf 6375989319)) (lf 3162407) (lf 83569595187224))))) (node (node (node (node (node (lf 548869) (lf 8855355973274968883224) (lf 548869) (lf 548869)) (node (lf 126456052375714) (lf 1035926877187407924) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750412365) (lf 7231799291609604079624) (lf 53331750412365) (lf 53331750412365)) (lf 3326247)) (node (node (lf 647199) (lf 918820092602056732) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 7896161326730020814902) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275482) (lf 5682263784414951669772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162463)) (node (node (lf 118209782161559) (lf 8633941009990616088616) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362412057) (lf 8855392024062220468288) (lf 4362412057) (lf 4362412057)) (node (lf 13208400238163494748198) (lf 7010456384819777716246) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 981879282806915083)) (node (node (lf 1318945) (lf 7822284272944942678060) (lf 1318945) (lf 1318945)) (node (lf 116561924366530) (lf 8855473095452583051340) (lf 116561924366530) (lf 116561924366530)) (node (lf 15168323762) (lf 7305676355290286866468) (lf 15168323762) (lf 15168323762)) (lf 7084306412609045069848))) (node (node (node (lf 872488965) (lf 6641584557038233780252) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 8855392017465150701620) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 7231844327605877866504) (lf 1728595) (lf 1728595)) (lf 3359035)) (node (node (lf 1812111379) (lf 7084324435803647606824) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 8855446061760190873654) (lf 16174817457) (lf 16174817457)) (node (lf 1843413) (lf 7674521151578461880332) (lf 1843413) (lf 1843413)) (lf 3244399)) (node (node (lf 2214797321) (lf 8855355982071061905448) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454634) (lf 1053947873035321408) (lf 104466155454634) (lf 104466155454634)) (node (lf 1974441) (lf 7305793441184017317910) (lf 1974441) (lf 1974441)) (lf 954863182198259723)) (node (node (lf 123708011454617) (lf 954857685714108460) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044291) (lf 1008923970986836054) (lf 127008023044291) (lf 127008023044291)) (node (lf 3383707) (lf 7453376409769309945894) (lf 3383707) (lf 3383707)) (lf 774702705502683160))) (node (node (node (lf 73735) (lf 7896017197248293535772) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 1053941275965554740) (lf 129205167038635) (lf 129205167038635)) (node (lf 186922681532436) (lf 7231871349203642138632) (lf 186922681532436) (lf 186922681532436)) (lf 3162439)) (node (node (lf 46732801155093) (lf 8043591156435308150824) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 1008908577555415098) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101321431) (lf 7453250294686092181516) (lf 15101321431) (lf 15101321431)) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 8855419032465845207080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1080980466318344264) (lf 1581121) (lf 1581121)) (node (lf 876589) (lf 7453340374375221149722) (lf 876589) (lf 876589)) (lf 1035933474257109003)) (node (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1080992560946430052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3326223) (lf 7453340386469849055280) (lf 3326223) (lf 3326223)) (lf 7527091320773662916632))) (node (node (node (lf 352267) (lf 864776895194464284) (lf 352267) (lf 352267)) (node (lf 96768634470564) (lf 864791190724673590) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430036119) (lf 7453340364479616499720) (lf 14430036119) (lf 14430036119)) (lf 3375445)) (node (node (lf 7822230220957683957892) (lf 8633895973994342301736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 981890277923422272) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 7453178241490100633620) (lf 1859683) (lf 1859683)) (lf 864776894657298443)) (node (node (lf 1279039888305586188) (lf 810742497637990444) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 128649974808648) (lf 13356277955) (lf 13356277955)) (node (lf 16040943847) (lf 7674638256163890004000) (lf 16040943847) (lf 16040943847)) (lf 1035947767908483083)) (node (node (lf 810740302977712260) (lf 864790089333997620) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027432139) (lf 5903624711100845686792) (lf 14027432139) (lf 14027432139)) (node (lf 3375389) (lf 8191291225207982391364) (lf 3375389) (lf 3375389)) (lf 7822284261949826400280)))) (node (node (node (node (lf 286739) (lf 963853889852588056) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 7896125296833490157620) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 8191029983444245594120) (lf 62128917192783) (lf 62128917192783)) (lf 3260715)) (node (node (lf 1319053) (lf 963856088875843612) (lf 1319053) (lf 1319053)) (node (lf 11216124826914795126824) (lf 8486457137089800208438) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967070875) (lf 6272559594774731063308) (lf 14967070875) (lf 14967070875)) (lf 3375457)) (node (node (lf 963870386017198226) (lf 963862685005971496) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405158271735889944) (lf 8486466149786613104704) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 15504007335) (lf 7305631311597431685142) (lf 15504007335) (lf 15504007335)) (lf 864790088797028363)) (node (node (lf 53330676293657) (lf 8633941012189639344172) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561924366468) (lf 8265123246295321624660) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040845503) (lf 7453340379872779288612) (lf 16040845503) (lf 16040845503)) (lf 7895963151853741735960))) (node (node (node (lf 1409392645) (lf 7527028272577902870556) (lf 1409392645) (lf 1409392645)) (node (lf 11879653513) (lf 8486466143189543338036) (lf 11879653513) (lf 11879653513)) (node (lf 14295916739) (lf 8191075019440519381000) (lf 14295916739) (lf 14295916739)) (lf 3522875)) (node (node (lf 12013707411) (lf 7895981175048344272936) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8855473083357955145782) (lf 3959857203) (lf 3959857203)) (node (lf 1745053) (lf 7453178237092054122508) (lf 1745053) (lf 1745053)) (lf 3482023)) (node (node (lf 10805780631) (lf 954855486690852904) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 954875276826345544) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 7674755344256643710998) (lf 61030076604459) (lf 61030076604459)) (lf 102259413696523)) (node (node (lf 2617548835) (lf 981879283478380588) (lf 2617548835) (lf 2617548835)) (node (lf 15436792007) (lf 1080981565830103126) (lf 15436792007) (lf 15436792007)) (node (lf 3260681) (lf 8781559997477323096102) (lf 3260681) (lf 3260681)) (lf 810731500642664472))) (node (node (node (lf 1122313) (lf 8855247889082935050268) (lf 1122313) (lf 1122313)) (node (lf 128655344107691) (lf 8855491096656953032756) (lf 128655344107691) (lf 128655344107691)) (node (lf 1745045) (lf 8191102041038283653128) (lf 1745045) (lf 1745045)) (lf 3293511)) (node (node (lf 99516071190675) (lf 8633886966795087544360) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387137825643986964) (lf 8855355991966666555450) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (lf 819738698689216523)) (node (node (lf 119857237680274) (lf 1035920280117870632) (lf 119857237680274) (lf 119857237680274)) (node (lf 4362477601) (lf 1035945568885194824) (lf 4362477601) (lf 4362477601)) (node (lf 827469) (lf 8191264180520473935898) (lf 827469) (lf 827469)) (lf 963882476215304203)) (node (node (lf 55528894308389) (lf 819754094939258932) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314768067) (lf 5682227753418909384712) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162391) (lf 7453376415266868084784) (lf 3162391) (lf 3162391)) (lf 8264961083723387158552))) (node (node (node (lf 42334217805837) (lf 864776897073512476) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 954863182198407222) (lf 3288719403) (lf 3288719403)) (node (lf 999917328870719638) (lf 8191237149027105013768) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490133)) (node (node (lf 30238650343447) (lf 7822257249148155150376) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465887019158) (lf 1053947873035092032) (lf 104465887019158) (lf 104465887019158)) (node (lf 6913024067) (lf 7453205263087864905748) (lf 6913024067) (lf 6913024067)) (lf 981870486713761803)) (node (node (lf 10537312397) (lf 7084369473998944649260) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 954875277900152908) (lf 13624729795) (lf 13624729795)) (node (lf 1657386792661942320) (lf 7453367399271520305184) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053968763756265483)) (node (node (lf 56627600613411) (lf 8043645206227906461748) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465227) (lf 6493920521460625080328) (lf 5436465227) (lf 5436465227)) (node (lf 3522845) (lf 8191291226307494019142) (lf 3522845) (lf 3522845)) (lf 864774698050256920)))) (node (node (node (node (lf 1204357) (lf 1008889886126374936) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 8486421107193269551156) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192777) (lf 6125012661583527231496) (lf 62128917192777) (lf 62128917192777)) (lf 3244337)) (node (node (lf 1450121) (lf 8855446047466539712540) (lf 1450121) (lf 1450121)) (node (lf 11879686313) (lf 8265105215404137693238) (lf 11879686313) (lf 11879686313)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 18143619768341) (lf 1035920280117641256) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 8486484164185122619456) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407143526599) (lf 7453232285785140805654) (lf 131407143526599) (lf 131407143526599)) (lf 963869282075574283)) (node (node (lf 10625756967207516225560) (lf 981879282807144492) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 56630687899719) (lf 8855446078252865290324) (lf 56630687899719) (lf 56630687899719)) (node (lf 3162371) (lf 7231916401692590342182) (lf 3162371) (lf 3162371)) (lf 8486258962213521129496))) (node (node (node (lf 11074084997) (lf 8486258964412544385052) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 8486484157588052852788) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 6493992579054663139336) (lf 14430134419) (lf 14430134419)) (lf 3277119)) (node (node (lf 14161207443) (lf 8855211866882985787432) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 7896071256936496496698) (lf 12550840499) (lf 12550840499)) (node (lf 53332690034775) (lf 7305631306099873546252) (lf 53332690034775) (lf 53332690034775)) (lf 3473779)) (node (node (lf 720660063086346376) (lf 8043744278822639026216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732417495893935505438) (lf 1053954470104891464) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 129207851638955) (lf 7674566195271317061658) (lf 129207851638955) (lf 129207851638955)) (lf 102261292744715)) (node (node (lf 11476967587) (lf 1035922479141126188) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1080983764853358682) (lf 44535120453641) (lf 44535120453641)) (node (lf 3195149) (lf 7453367404769078444074) (lf 3195149) (lf 3195149)) (lf 8043591147639215128600))) (node (node (node (lf 9740061028098481635332) (lf 7896026204447548293148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131661) (lf 837769592960401462) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672326) (lf 7674611221371986198536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457353)) (node (node (lf 99516071190661) (lf 819747495990444072) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517749035156) (lf 8855401027962940342330) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843423) (lf 7674755338759085572108) (lf 1843423) (lf 1843423)) (lf 954846689523597323)) (node (node (lf 1286173) (lf 8855473075661373751336) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 1035947767908483144) (lf 12953567408) (lf 12953567408)) (node (lf 62129856929895) (lf 7453223284083444187168) (lf 62129856929895) (lf 62129856929895)) (lf 963886874261880843)) (node (node (lf 99517145063587) (lf 7084387492795500675124) (lf 99517145063587) (lf 99517145063587)) (node (lf 1053962173263995074) (lf 6272523563778688778248) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 3293463) (lf 8781560002974881234992) (lf 3293463) (lf 3293463)) (lf 7084387477402337886232))) (node (node (node (lf 11611119757) (lf 918820090991411228) (lf 11611119757) (lf 11611119757)) (node (lf 3154468903) (lf 100062269603894) (lf 3154468903) (lf 3154468903)) (node (lf 1843413) (lf 8191246156226359771144) (lf 1843413) (lf 1843413)) (lf 3424599)) (node (node (lf 47832446984211) (lf 864783492264230952) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421737) (lf 8486421113790339317824) (lf 3691421737) (lf 3691421737)) (node (lf 15772442819) (lf 7453250299084138692628) (lf 15772442819) (lf 15772442819)) (lf 810740295393411083)) (node (node (lf 4228128799) (lf 8486322023603420708908) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8855401037858544992332) (lf 15235375299) (lf 15235375299)) (node (lf 132507124760752) (lf 7674737335355692335136) (lf 132507124760752) (lf 132507124760752)) (lf 7084252369413516525592)) (node (node (lf 88859811120682653817520134) (lf 8633941016587685855284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 7674512142180183867400) (lf 5302214727) (lf 5302214727)) (lf 3277089) (lf 918817891968155672)))) (node (node (node (node (lf 1597587) (lf 1080947480969642008) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 8265096207105371308084) (lf 97318121824421) (lf 97318121824421)) (node (lf 15101206733) (lf 7674539163777948139528) (lf 15101206733) (lf 15101206733)) (lf 3211577)) (node (node (lf 1712305) (lf 8855473069064303984668) (lf 1712305) (lf 1712305)) (node (lf 16174686381) (lf 981884781036519478) (lf 16174686381) (lf 16174686381)) (node (lf 1843419) (lf 8781316788803793485836) (lf 1843419) (lf 1843419)) (lf 3506533)) (node (node (lf 1677910025) (lf 7896125290236420390952) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276715) (lf 8486511185782886891584) (lf 105015911276715) (lf 105015911276715)) (node (lf 1071983720075411622) (lf 7305703369191469744150) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 837769590141796363)) (node (node (lf 15100813469) (lf 8043699245025388494892) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 8855473099850629562452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3252619) (lf 7674701309857208188966) (lf 3252619) (lf 3252619)) (lf 6715389545532692463640))) (node (node (node (lf 13221601413) (lf 8855211860285916020764) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 8486511179185817124916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (lf 3408193)) (node (node (lf 1220629) (lf 810740296735686696) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8855301948771138011194) (lf 12282388643) (lf 12282388643)) (node (lf 12913153249393756454942) (lf 7453223273088327909388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3449251)) (node (node (lf 50031738724379) (lf 8634040089182418419752) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 1008922871206674504) (lf 12953575611) (lf 12953575611)) (node (lf 129207784521898) (lf 7453232287984164061210) (lf 129207784521898) (lf 129207784521898)) (lf 963875879145439243)) (node (node (lf 12013854883) (lf 8855491092258906521644) (lf 12013854883) (lf 12013854883)) (node (lf 1477224663142154248) (lf 1080987063388242016) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3211535) (lf 8781541985277836836906) (lf 3211535) (lf 3211535)) (lf 8855247886883911794712))) (node (node (node (lf 11342651529) (lf 8855256896282189807644) (lf 11342651529) (lf 11342651529)) (node (lf 3288702989) (lf 7822284278442500816950) (lf 3288702989) (lf 3288702989)) (node (lf 14430134471) (lf 7674638242969750470664) (lf 14430134471) (lf 14430134471)) (lf 3342667)) (node (node (lf 117110136283269) (lf 8043600163634562908200) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309015) (lf 8855473085556978401338) (lf 4228309015) (lf 4228309015)) (node (lf 123710025113761) (lf 7305586274501646270484) (lf 123710025113761) (lf 123710025113761)) (lf 1053925882802143243)) (node (node (lf 18143888187405) (lf 810742495758942252) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1035951066443415624) (lf 1597507) (lf 1597507)) (node (lf 13503516619794991923246) (lf 7453250305681208459296) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 981902372551442443)) (node (node (lf 99517413499013) (lf 837768493448773684) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 7453115184498247565320) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244315) (lf 7674755366246876266558) (lf 3244315) (lf 3244315)) (lf 8633913979596758794264))) (node (node (node (lf 918828892453707908) (lf 1035913683047874588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468967) (lf 8265060179407863906358) (lf 7449468967) (lf 7449468967)) (node (lf 123159665344664) (lf 8781559980984648679432) (lf 123159665344664) (lf 123159665344664)) (lf 3391835)) (node (node (lf 84023517546404981246148614) (lf 8043645199630836695080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691323417) (lf 8265096213702441074752) (lf 3691323417) (lf 3691323417)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 810742494416699403)) (node (node (lf 6375596059) (lf 837764095402262572) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1666396739890462770) (lf 8781559994178788212768) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 6346436649659320827928)) (node (node (lf 127005875298467) (lf 963869282075738164) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (lf 3211559) (lf 1035911484024619032))))))
set_option maxRecDepth 524288 in
private def p28115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18cc19d45d5811a3d0c78c8d431a36331c04a8d5f069a056c08e817d0baa3b6c0c84f1984e6019c0d98f311e3234227a2c0710006050a798c1b300ce012c13982e31e8a0b8c0d98067009609cc18a8f3104813d166578257047a3cc6798860c9e8709cc6c98d3f1a2e330c033817d062a02a412b823f0c221a2c2f1814302b602546ae4f318d7a18047714f19862a090430686bd0c02012c1398f311dc7084473145d582fa012c1718ee289bf137c26545d3804207a22e7cf4302fa011c18a806704e63b8c2e785d50ba61b0435486bd0b523c643078635047e0a1477a4f19808e019c74d868b0c223c641204f438236023c6ae4f41811e34d279fc4dd03553be61098ef89e6f3a4c31a4ed98482178676c85e09e5f3cbc79f817d1e623cdc6cd8d931896345c1398349043a047c77a8e9b0c731a2c31c4f3782fa09f479a8f3718ba3be46904f3784fa05f41a48f371a363be462a4f3784fa012c0be8ef51e6e398a79ac2111e693cfe6ce8dc718ce34941388213023e3cf60bd8f3b85c2181279cc3491b653cde30086bd0c693cd610a8c5c9e670d241a58d649e630b7416f8d169e5f34fc6a38c1d1a8a342413e821305c6047c0c086048cbf18ec32f45db8d82176a796c2e104222352795c0a5022e03ea794c01f002e0e32792c1b503c93b2e76582409e23012c78845c38b86022a5b9c45516e516962d280748b83011c04580470b7a170436086bd0b52174c02b8f2501f53c9e2b6841a9e4b082416d82009e47191c2d445a3808e01a42d18f029e4339e43244f1f84a60a3278ec45101c53c6e76d81969e2f011c78b4f19800a015a78bc127042a015c00281f29d1f3a3c0454f1584ee398a789c6490cb71b0c32d4f1185ba07ea748c08b1d2203f2325c08b0b7a170436086bd0b52192c02c8007073d3c3e16e8e629e1b0b8c3024f0b8482003c0a14f09804e01d2783cebf0c193c0e1f7804706ca3c0a782c0471e070edc1d04f018116170475f805a8b8f171c0454eff808e046c07e4efd84b208f276ec11b1db93bee2de808a83d707ac0fa4ef9823e181277bc047041e00ac02b4ef5862a0cca779cebf0c2d397672e805c9de3046c10982710c0939ae1a68292883b133c20e4605808e3a6c345860503e6003c0028e6a9d37011c2d885d71d353a3e74781f88c6f1aa431b4e71899e022c73881968bbf3a4c2ef4e77802a022c73b859a9ddf1a2c3084eed88ca0432775c1e7036e09a2328c63b0ca116962d2808a8b7f16fc0454ee99d820642773c04700e20164772cebf0b713b8e05480fa84770c5411d4ee1885a12dc2434edf80ce08ea314c6c50c513b760238175032203ec76dce930be93b66354860e9daf08f476ac0711da7184434585ba9da314541d7467f8d8a19fa2e2c5c5011519a636286689c2b0abc18c46278c12385414645a78b4e189a767c62f0c8a1a142434ecd806a0182765c08b1cee182a764c6c10c113b1e01b8e1c9d8b022c7478e629d871af43004ec18bea3afe35e85ac9d67012c1098eb29d7b046c0c84ebb8092022c74881029d73184c1494eb78d8e189a75ac60b1d2e0a3a759c02900ad3ac636185b69d5f397c1474ead80ce012c0d98ea3047a17fc755c6c30c153a3e74786009d17012c75145a58b7a1b042da45a38ca2022c2d285c68b3317f430285990b4616a43278e8a9d5317040454e8b9d16016a753c6bd0c953a96302868b0c9d3a8e0d981f49d430d9422a83a49d3f01240138e9d823e3a0a2cfc049043a047c04585bd0b8216642cf85a90ba63a6e02b800301f53a66038828d0b6e3a5e36186149d2b3a440454e8d9d1a022a749c6bd0ba53a462e98e8f8d7a1702746c5c31c2203ea30cc5a30c313a2e00383a09d130b540f44e878d82173a742c0490056046c741c0571cbb022c72e85a89d031aa42f04e679cce17f273fc17b01f539f61a7828c9cf71b042fe4e798d861772323c6c10c8d39de36185be9ceb012c108834f03e606442fe86c10be139ce0c8808b1ce339742f84e6f8156042a736c5d50d52180a735c0fb00ae39a62e78e678d8216a22e5c6c30b9539962d1860483d7181404585a30b89078e0f1801903d5398e0d981f29cc30a3472fc08b0c26397636085bc9cb706d41004e59836a080a72bc5650b2507060df81c10b0d395608382f09ca704fc0b04e5181aa3932727c589072e115a726c2b505a9392e18089668c7b382c01145a78b4e18f2724c66b0885391e14589ba9c8b00f40f24e4381aa390615b82d49c7f134471ec6690d8a1a4271dc42b088538e621484428d6b1ad42bf4e37884215da71ac5eb0cd71afc335467d8cfa1b1c2f34e338cce38c6363867c9c5f121c2bf86810d7e1ad2716c4571c57199c339c6c70ce538a62c38e27803a007c27d4e25838a0932711c429088106e60dc81b70655388619581b70499387e236846901793876116806081c30b4405780e09c370dbc1e84e1986de0f6270bc5fd1c2b1b0430946318d8218c2709c64d1c231aa42ea4e0f875614342c34e0d856e0b4a705c1b90376161a704c0b108791a1e36086869c0f04a4702c0ab01c5380e06781d9004537fe1b48dfe9c030d9c1d54dff87ca0f426fec1bd04951a6e362869a9bf714746fb44318176053a217c42f0862008a6fcc2b106620c5a6fbc1bd040d37d625b842d090937ce20883970775) (q (ReplayFast.packedGroup 6 0x3042ea8d2519fa17fc3018e651d5617dc2d885c5047a09546c7812d01c2055c093805d0326024c2058dde8c6706cc13882db1cd6084c6158c1d069a0c542fe82411d5618ca735c1b304e20b6c2ea85ff0c063aac31b8241062a34d41a681770671038607082ec8c4306442fa8621061d380e2078dc08ba7029c35e45cf81160b6c69f8d9d1b26366c18a82790b9e330c12b823f0c1e18dc1a485fc8b9f34fc6ce817d1b2609e418a8d9b01160b6c0468c4b0b9e345c0478d5d069a0ccc70186350c6633cc3108eab007602ac120823f035a06c412980231b0a174c1648127043a0c22701c1731e5d1026137840890a309e478545d38036174a363c0631d31169603185a483d7012c0f546c580963a3a2d1c3f70b45166602685988d8705d474246c180c63a7a35fc0d71c051af613c8ed48477019c11d441d87e6107235dc2731cd51ae620084c28d6f0fe475046b580c63b9a359c1751e551abe0ba8efe8d5705d477846a987e23c12352c0631e111a8e13b8eac80b7011c02d4057808e015a02cc04700b10176023805c828701940a141f3809607ca03ac06300e908f6033823c828b01940a2414780ca051a1d0c04d074101c60318070878f01a41e3439f809a0e7a1d2c04d07490e8e02683a283ef012c0fb41fb809607ea0fac04b03e907e602581f88207012408140fd809203f207fc04901fd0406024810081f7012407d43c580d20f12039c06300e509060338240879301a41e4423f80ce08fa34ec6bf0d6919de35f86768cab1afc32a45e98d8a17a2310c6bd0c4117ee35e85fa8b9b1af42e646978d823bea2cbc6c10b2d196636086a48c8b1b0432c46438c8a190a317c6450c5d186e322861a8bdf19142f746958d2e1a52341c6970d0519ee34b867a8cdf1a5c33745ed8d2e17b2346c6af0d45195e35786568d171abc34e45a18d8e168231dc63b0d19199631d86648d131a2c35546258d161892313c6a90d11188e35486228bef1aa42fb459b8d86166a2bfc6bb0afd182e35c857e8c131adc2bf45a18d6615fa00ac5a10029166e2cd80148b2f165c00a45b7808e16da2fec31502fa09e41994121808e05cc0908213005205642db45e38ac60cfc12845d580963c522dec0a9009239fa070c04101c10cde1b783a8811717540458d9d1b8e351c6da827100ca06cc19b8d6b0b7a334412b8211069e10222decdc7066e35ac6a38db5011a319c060860b19f91026313823c818306cc03282710242030219bcdb50366351c0328dc704e2398c67e808f19a2095c017815d1dad030675985a90d82182477e408b8baa178c19b85fd04e6022c0608d3f183a32bc6a18d350426018c12b81b3047a3a5c76c40c182fa0304025840918aa331c6af8213004e0d340ad81270b6f3ba402b440980ca09cc18a81b3048210241098eda8b5b119c66a440984e630ac78c8bde818301941398d9318963574661831502b6009c12b8e74811703046a18cc718aa398c67b812502ba364c62a8213009605f4032802904e63acc2d485ab0b5a1b0436186bd0b7a16dc30b808b00e6102479c829288131024308c09d1b810306731827300ce3a8c6738d3f183a32bc01481b30426095c11e860d0c221af434585ad0b763acc03881150182042c00f88509d47019c731827302fa0c5475181b30482183435e8ef49dc72fd40ae8bde9d47019c6618cf304ae029c0ae823f0bc2050a731c1291cdd0cde2f183370bfb35146cd859d9b66019418a827d0366167219bc5e30baa0cdc6a18d9318aa05f40478d5f069a17f467b860b825a39ba300c4f7004517f609081591dd23aca1c9c6a90c460c3a19bc2730bc617540478337022a0e4c3008c1d1a6a084c1a682dd1cc617f4360861d061d18060d9806704e60c542cec2410c1a1af4771439384e6312c69f8d5d02fa0c541a68f2f025a33ca19bcf31066e307469a834d06aa0b7409387c2866f0e4c7378336872709cc03381b3062a090430686bd0c0216b42ce804b014e3b540ac8c2b042600a4751801500b613fc1af8393075635d219bc27300ce06cc18a82410c161b0c319817d19de0d3419b4f3184e6312c69f8d5d02fa0c541a68f2f1cde33ca797c12102b217740c84ef584e63b8e3008e6380960b7479a8e6290a306cc02580670c1a1af42ce85ad0c02005402d8ea3072613fc1d58d4a8bc7178c6a28d9b1b6609f403281b3062a090430586c30c6605f404a82dd1e663bd22f1c5d50bc63b8c6a180951abe0d340468cc702b60d5416e88511e5e04ac0b84f2f8f86048c08580ab19ed3b8e1398067036602540468ee3195e34d412b823d0c161b0c30a82111db13c6612b815b1e153c3e787815b02b23262787ccb902ba33ba785c067062a0904308868b0b763b5400180709db309cc76c4ee38366019c0258273062a090430686bd0c020b747714edb8c1a1af4300804b04e63c3a76cc34d05193b56033817d062a3b640a145e384e6364c69f806702fa0c5404a8d5d011a330c12b815b047e184434585bb0bc63d122eec0670bee17cc35486c30c1e17747854e979d2e182a73aced5047d175679785d51b3a371c6a38db51a4a09c40bd81b31db635ac0468cd102b60b8408e8e749db706cc03282710096023c6688257047a183435e860105c23b8a2eac5d51a8a366c6d98d2100ca05f418a827d03660b8c120860b0d86) (ReplayFast.packedGroup 6 0x30747568ce70126353468b805700ba00b41db8d490c2a352a756c27100963acc2d485af0b621a5c2fb8619032e0a4c049840f1a993a8e7508f41195d3a8603a85bb04220d3c0d9806704b2102268bc06704e2012c68b4e079c0e175274fc2e10b7908fe12d823e9d330abc18b40759a7e01d46c94e9788da0ea2747c02904ee1b0474480569a2f16a42d785b10d2e39fc2fb8619068e345a744c3471cfe16a2742c3671b6b118c1d44cbf8d2e171c2d48651197d005600a8d349a0b382c0f24cbf80b6001c1cf4c7f88aa040a639c62f0afd1a8e22984ca8b9f0fcc63f858f18f916ee03a8211002901e61b383b0802b01d40d9826f002a01e42dd8cb904ae009c11e860d1d7e184402b45bb80f2005403a826f011602742dd8115034639fc2d480571cd6009c0948e028b7706cc13786a3197e31cc2e78257004e08f46da860d1dde3afc2dd805b08261a922e7c04b00ce047c6528e6301560b6c77685d519b23b0c2e74cbf836609bc65f82571a0a3b2411e4d058b5216d412b80270d4a01c46da805b02ba104c68246a3836609bc35185ad0b5239ec76481f3047a0b6c12b8e631c0516b602b805d004e380c66b80ab076e16b408646a3836609bc73585a91cf639fc0f982db0d4539fe0d98e7b1d9239d60f9824105b60c4c1a24e6b9d66015c0138c989adf0dac6abc45107190e6627f835f07320fcc66a8cd919df11b41d84cbf824a3262351c1b300ce0d1c2048cbf04a6095c701810b002e174a03cc01500ea09bc04780790c23019c0928cef022a012c08f8d110156042c0868eed05b6119c6be85d51aea05fc73286c680f3023c00a80750c22355c351836d1a2204b4055803d02160b6c2ea8e650b62015c735802d00f23c746b74e6b80ae00b46b78451071d17860a185e104811a8e047801500ea06cc1378cef0d463aca6e3c10b003a07a26bdcd7b07ea0fcc6bf858f1af936b675f805a8d4716a476482590479184613782550c21005603a81b304de019c00a8dc71b5a1a8c65c4dad836609bc03380950d462f7a639c1b304de019c66b86a384ae08f4204860d1d860bf40f9455b86c20e82095c55b18fd005603a81b304de371c00a8cb91856095c11e860d1dde3b0c2dd81f305b61a8c095836d1cde3442351ccb91e1e36b467740158366012c1378067012a2f7c12b86a3047a13fc3068eef1d263b0c2dd81f305b639ac7318c0b02f602a407e85c508a60e7463983b106be0d9c00a803318d539ae5ef8ee31b5a2fd2703c6030c460c22701c36d194932fe03381d50812095c65f4dad805e01c2095c12b1b59371e047808d185536d61378eb5047936b61b68d108d8f0ff42e245d3803a02d4744436d85c2175473685bc80eb01d46ae85d30d8e0db233dc67b0c15363e74385bc8d8f085c6c286c7022a3b1a363c34f02e609bc0468cc302b606442f98eb11d56095c0388005047917ee18983470689174e03a8d5d0bf6312c2e9804702e609bc033834f024e07546c2803d0d8233cc363802d1b46024c6d586bb00ba16a42d785b10d2e17dc30c8d17832e103c14948519d7e0172363c04704de019c02b85a90b5e16c434b85f70c32065c1498093081e36aa360c17302b200a42db46bb876e369c30ac45106ce0e32308c1b1005608f478380568bf701d46ae808d0ba7330c0ad834f04ae09bc03386c7000a102211fc031036201c4769823c83ab019c12a81b1081101d6045808f00ea02541b640759986095c03a8cf302ba00bc03885b91d7e0254625813b824a015a03accc304ae09bc04a8c4b004e04ec08a80570b5616c4758861900ea152c147413b804e07546c2825704de04ec1a3809d1b56174c68b80ab021a17ec0ab80710b723afc11f805a8bf701040d584a71c0d174e0bd86c1080b0fcc1fa8dad0b1e36ba11fc467076e369a09dc027008e095c1378067051a1b1c30b86150c263afc7588eab00b601d411f813b0d2e101404e8daa83ab095c1378067006206c411e84090c1a3afc2fd81d50606015c04a8c4a86db0874625436b86da0dac2c345cf82fe0fcc754459d80ae39a42de40e184a607a2060c4c70b21022e04585cf018203846e38d451b6633340d9859d1aca056c12e88508b3b371c0d98279062a0b6c120860d1d8607cc04a8f34881b05742e940e18182173c04582db01c216746a18db5198e357c0be834d02b608442068c55004e049c2db440d998e357c6a1815b02fa0194206815b069a084413880051b1d1036108834d04e2012c0f986031cca39ec2fb85c50c2602640ca8e030d7503862e782110116173c2ce8d430182331c6da817d00ca09c4025809518aa009c79c80e11cca39ec2d885c50c26016c149840d0c2103866da8cc705e6315479c827105b607cc0d78d891cd6055c0ae8cf702520382735c02704e2363e12f86c68b3b173c13880c101160b6c0d9859d195e095c6c7823c8b3b06cc138859d1b1f1834761821103e51676120823d062a095c66840c18b9e02340608dc70b3a3512319c11b0b79030604685cf01160b6c0608d431b6a31540be808f1abe0d3435581211a3633dc096812705b636d41a6821304e2363c0f98005035e18cc2db4d8f9b6a0d343018e650bee16c40c88ef70c67055c0708d888bff0a4c2a6828c8183173c138808d0096022c16d80670366023c3198c671a8e35ac10986ab02e6))) (q (q (ReplayFast.packedGroup 6 0x5042cb858f06be35fc2808cef1ae904f610a809104ee019c025809b013e0e5409e80270052335c64c80ab025a3bb42d68cd90b520fcc34b413d836609dc0c9824100ce012c02b85a90b5e39ec34b8e7f0bee3a2c1a38d7b04be064466b813d0732165a1cac2771c06185479e8d10819704ac0658015019a02446a38215195e009c02b85a91cf61032065c12b019a09dc033804b002a024404d809f080a0e546688d6b1bbe009c10a836d0196015c6928cfd0b5202ac0968eed0d2e0fcc6f04395880a09dc0d98315048208540c9c27700ce012c3068eab1d7e3b0c2df805700ba3a2c0168027072a13fc6698e0119a9032e05386c10052056402b85a90b5639ec2e585d505ea032a095c0cd002a064c0958097183904ae13b81b300ce012c04b80910136027c5ef8c2b18f6056c0b985db0412173c2dd85bf0b8a3aac344823d04a60aa42b585730255173e04b809f18f6026c615827700ce012c1a385ce8bb705cc2ed83470b760df22edc17304ee019c02585cf832217c434b85bb87ea173a29ec5630a79101e0b9817b1a210df613b81b300ce012c75485c51d863bbc73a4193819a09dc0d980670096005404b80910136027c60e8c6718562f7c2028c7b062a056c2ee85e104820df40c980031d5616d42df840700e5103616e85d4880b05f40b98d6a819b005469f8d930116312c2ed8cc3004e1b1c066827b1b5e027c6d5840504ba1ad2202c3b9076e368c6d38367047f14441d540cd802a34fc6c9808b1896176c66180cd0b9235740b986c7004e011c032823f1b0a027c6d5840500b216a42d585af0d2e3ac42fb8073080e064a202c027008e0ee41db8da31b4e01141b38405071616d41ed8072880b01942028696819b022c62585db1986009c6c98d3f002a367413c8c5d047e0df42dd8d850b6a16a4104807100e6016412980cd19e6103404f8daa8b93026c00a440d80820ee435d8da2819b0df42e480a7081a032c06681ad05920dfc0f080451b45317669f85db19860054363c15b0136357235ec481028d176e04880148b770df42d480570006001435e437d862a09e42ed8ec901c2003c12040e1862a05f40a1408b812e005203ac0e301d202bc1694015802a366c6a28db3009609dc0328075022a022c62e8f35024e047c0928d651a4233e473180ab05b63bb408685d51baa119c732817f0d8e373a045c1151b3636cc13b808d199a02540708d6480eb00546a28db31b3609dc04585bb18ba3cd41b68d2106fa35940b98075199a1856013815b00ae3a242db407582e6019413b804b0126374c7478cf9015604b4085810d05b601d476245ff8156044a1becdb306da34840d9806504ee012c0478ccd004e015c2d485ab1cf63b2475885cb0baa08f416d825b1cc6363467c80a702ba165c066807306be10fc1ed837d1b960e2602283888b7700546cd8db304ee351404580951aca16ec104820d1b1a00dc04c8dd300c217fc0b9806500963aa47498e9f026234822ffc3f307ea37542c78dd68b77005404a85bb1b6517ce27f83aa8b77366c6a2836d1a4204c46cd8d451aca09dc0468ccd01c3056c070823f1c3a3632090ceb10be5038601a803719f236340ae823e80eb0fc41f98dcf08da375200ac08b00ea012c13880151a86019410880e1022a048462a8127023e04946af8d1b19ee023c73180ab198e0b6c173810d1dda009c2338dc31b7605fc1fe85c50d2e39942d481f300b606bc1da8d891b6e01046b7412986d60e32090c1150422350c0328271009602546af81730246047467b8d1b015604340858eed08ce0b6c6e18dbb07fa171473281f3035e3b1c6c440e180ea00541088d4301c2357c0b9834f025231540908cc704bf009c0ad85b68243012c1388065042205cc1a78f3d1a36048467b825f0126370212fc0ab025a3bb46e183f31ce104a60948d431abe09c4108834f02e6056c0c885f90c32097c14645b98c3217fa094c08d198d03860458075002a08446a18271012a315479e8d1b011e331c094817f1b8604bc07044df86ce0ea2070c21118aa09c479e8d1b01c2005c77640e18422315401380570b56172c75885a91cf609c479e8d1b0b7207cc0d6800f035e36240708cf701563bb2070cc55004e0574065807105920382094c21118aa009c02b85ab1d6216a41388f3d1a36019402586970252137c00b85bb021904a60948cf702ba1736039855300e1137e025827100ca084462a802700ae16a434b8e7b0bb63cf468d85b903e607e400784ff0b76043400f80ab076233dc6dd815d07e20ff40a28dc11b86120426f45bb8b76370c1fe84671b7516ee2368dbb07fe163c6e245b998aa009c02b85b10c3216ac2e582db0216398c0518cf702ba032c1668d8905920b6c17a8f1f1b8d102603880cb0b9a16e200ac07504e2019c0d9801504ae08f43068ec30b76084420482fd0ba916ee03a81b304e2005412b823d0c1a3b0c75f806b00ce16ec10884090baa0d3c16d82e11a6a34247318e6b012a30722ddc075036609c400a8257047a183c2fb85bb02e6056c1a78190802b01d47508caf042218540478015024e023460e461580ea3a84657808b1d4618540ba81791a12353c0468c1d19ce02ac0968eec99cf18540bc8d4f04220d3c1388ce71d6616c430c8293012635342c7856d1aa11856108834f03aa34ec01e8067011a) (ReplayFast.packedGroup 6 0x3cce0d7827d03e53cc611582611e5f06dc0f245a587ea1692795c4f5004501c61b183dd078900c6042815b04b600c40384f23837a093278fc27d05ba1b1278ec12700ad3c6627b83cb0a713c560da82069e2716041138f0f8382080a786c3b319013c2e21584409e1319a434884d49de306bc7784f078936053a782c17519e53bfe16d8c7c9b7f09fc13b8dbe985b309c61683b318513bf61d98c0c9df7084c138869719e616a400180569deb06cc0f54141841e0502778c20b1cfd3ba663d83e117c135b66b683b71ae13b9e3268ea71c223aa400480fc9dc709f47864edb801a0e92656ccad1a66057465b4cad82be05646564d499d0e03ea5f2c17b1a912f465e88be71796056c5f24bd19db62f440ae8c129db7057c0ac8bce9daf10a47694ed5859a13f2769c4e90cf538ae1c184291c56393a765ce3d088d180600980050c013ad62148e4e9d67163c2bb4cff876e0ee467f4bf197e60ecc5f840ed81de03b473b4eb1818e111a2e4c3610b913ab608e8be29d472ff408c8be699b7049c092811f19b539b60fd8e6d02050d6e19f835a9c5738ac2204ea18962038a74ac2b505e13a46623821d1b2d19ee2c4867b1c9d3a3e2148e4f09a219cc3474e8b892a0f42744c5af0c9a0edc1cf800700b1173e0bb85ce9cff09c40f54e75823e3cea2ccc59903e939ce12882bd065139c60d7827f03e936b66d686629cd700e40304e498a2a3542717c177069639ca70ec49902a9384e0e082009c07120c0a34df182f602a40814ded886a0ddc2c34deb8936386a6f0c27703f5377e0c081029baf374c2c34dd58a8a150c5c24b87970e153c5e24dd38a620ddc1e94dcf9b9e374c3bd80c71115374e06180c91011373e3dd8849018a28823cfc79f00de1dd26e5c2b1027e38ba6e3c4871b8b19f40b1444580de11126e1c5650b2137061a085949b770e3c237444582ce38d42224db783b609926d9c35909ba16526d7c0c51c7136ae6d282e11a55369e257847e994f369c65383dd1945369e1ef83e11a55368e250847e834f069c1ae4d9d8c16366e33784409b2719bc3054d8d8c3619c2013c02700ad362628585869b0b10cc264849c9aff18942d84d7d83360d62658c15f02b232c26bdc5630aed35d60858d6f88ea044a6b5c1bd0405359673480fa9abf087c7924d5d836a087c1014d57925e24741c0890c8387070c0e285869aa306d411182029a9f0fdc1b283a51e260f226a6c3fb06ca14041d24d4b8a020e8a6a4c0a919e5351e1e984a307b1351603483f90d2d350e06b82d89a7f0c8c0a64d3b84c234d60db824a9a4b007c66c842f01c5348602281289a370f7c1ee8c948b7716ec1cf4d17813a023c64d45e187e20edc2f083a299eb09c413a8cf48a2f118c1b985910a2e0eaa688c3b70745342624183c499fb14741034cf9814a02a46434cf781720552679c0491d21339e022802299b313cc2c34cd78536335603d826899a715b41494cd18166044a666c463075d330e0ba8e95020131f6191834498cf0c8c1254c5d867a0af41934c5581aa0b52074c0ad02990396074801701c91dc62f48690871f0dbc1d54387870e006c1c7476f856e0b5a3b5c2b505ad1da6123832a8eb719ac31547558d221342384c06500d218442158e490d010a8e151835c8de7076c09e44d98eb61dac379876909b212a43aa44d98ede1bcc3b484d90aee0a7c2a987088edf1bcc3b484a90eaa16442b185450edd1dae3b585630a861dba3b3c0c902c91d6e3b885490ed51d1e14e835c8de71bcc3b54739853a0d6a379c06500d2153c2a185490eaa1dbc3b884a3096212b42b187670de61d6c2c986110d0a17bc31786b30e721d1a60eceb70bcd302e123853a8e730194033832f06360cfc39c4bf5848e0c9a363c247056e0c9a360c29d0aed1aee157831c8d6b0a541ab46b380ca018c30ac18d02c5184621584888c13012c3278ea71cca3aa400581f48a0b1414090c68d0c1101c60c8812100e1183625483d48c030e842f0cf2300b5067e23485970932067c26545dd8092115435b8e130205176e01780490bb61acc74385b48bb7057c03845cf84e60d3419945cd89e214e22e5c273069a171431c83328b9300b41da83a10b773c8c02c45ad816605322cbc4990861103616f80fa880b02e415b814c81971194089408b83c6079415c82d4802b0054065808b012e315404d81271abd097e0218d568117032c04585c904be049c69a425f8b92022c12f84050195101e27c8600880b09dc10a81270c210e661cc83f307fa37aa1cccdf107e237b21cac5170b0d065627d85868117097c06580150b92022c60e8c2b072a027c0b982770366012c033811518f6047460580ab1dda042c0868c7d05b6114c1f984cf0b7e171434b85c31d5639942f886270482175425e8307027e06521cacc2b02462fd212fc0cb0116312c2e481271ab909761b983710b0d08f6328839e8327019c13c83151d9504ae31384c0819b1a7434084848197033400a80cb025608540c98091198e009c02b85ab1d6217320c9cd430122331c0ad809b1abd05060d78ef71cce07ca09ec2b505a504ae0658015012e3152065c0cd002a04ac065813d012232bc10a802704ee06cc02b85a91d92097411e413d842a04f40bf817304ee06cc033804b0122026c2038cb91afa009c02b85a91cf63b24745824109fe)) (q (ReplayFast.packedGroup 6 0x7e2817c3b9005a0162744c6030b5e015c00281f48b77046c74483b71c221abc00880030b752f960328be4a05b00dc31e502b83124082814c4db0b21409e0ed82d2a04b0aec16a502383b63832810c42b018a110c71a8e52a03f026c1ab501d831a134a80dc10905e13fd67fa8f7a8b5739e42d55019833a0d7280bc05f014139560da8e54a02b0ad466c50138866161a808c0b30215403e1b48022a01b0a74136439987f20e62805c37507a1402608682f0a00f080c72a500588aa2f92801c2b50b0d374662f8dcd076a3742800cff50b0d3ffe1788ffd816e161a7fdc0d100453fe615c82bb00453fd615f8ff49fef11842c34ff58582008a77dc04b1df53fce20884d48c0301343004ff191aa22e445e82fd0f0102be05780b10b0d3fbe0d981929fdb0bec4634d279a56301c1db8d269fd710ac2148ba49fd30d0c72b4f639fba0b4a584c42b08522c222abc5571ec53f9e17a8a92926f24dc5144fe58d1a19e2722c1b71c89258e2a889629fc7161c795c4f31e553f865d680229fbf00840f24fdd83ae07740114485878612127edc43519b116d632285b4931f15447d3898e9fb31634156860a9faf0e141c18b389f673ecc5de4fd5860225227e9c4cb0b293f460208f249f9f38f478549b9937215042a385431375235646a830305ea0c043c14fcd962a0c0c4094fcb86061dfa7e4c4b113453f1e0e687809f8b0bd45504fc38606207a7e0c30712353efe17f87ac887b008421e4a95952a3c8a7dec7fd060e24527ddc25d07613ede17a89009f5f155425a85909f5b10d42c34fa5817e393271fc37f082238fc7854a958d0219ac7854937952a0bdc49b46b18d2a1ac27bec2f514f52a265448afc9edb031c71d4f238856121a3aac415082e27ea162cee1096e1d52161c2c3058a008a46acf2305f20c1446a4f238f860bdc3c34e33867e0d62712ce250f9e0c0c5324e2585ea0be43f64327864e38942c34def86860bba6f3c4b70eaa37d2544c2f515112ed615e8bb49baf0af41a18328978f0af41a18326937f0cf41ac445788ae19dc34049b9937e15342a489b8937f2f1c2a889be99ab379c6f783b5190112460c5816082cf059c24884ad07a92ed67d28326975b13d42c34b19849a0caa582c583064d059e7db8167163228942488cd5160a3c8c2938a9116430bdc4994b05960a0f641ba837716223db258ccb1902ce151c7d64b1999aa059c2a2854316dd2c4615e85868c1b0a0c2bb432d857a0cb20b3cdd71f023e742488e19078618341ec83d51efa33542588faf175a059c5908b19162238cc4394bad976a2ef45d68e3311353ebe4e98faf13ed1836248860c9b37366c34f4fa186fe3de26ebcf9d1f6e33547c08fa11bad3ee60e981cf114d3e862a185471f413ede24883d49efb11d47be4fb5870611027d9c54713653e9e2a18fa69de33bc46464f23857a317419e8f2305d9059e2a881669f630ab42c585a09f5f149c17d88ce9f5b150c4d3416785ea25e2035c06b02cd1e8618287a08923128c2484fab860222ca7d4c2a706b93e9e2a3898a92d7375c4b58551148d3e967918f4a9baf150c6eb4fa385ea29da7d0c97505ea262a7cfc03d00fd375e2a38966892312444d1461b8c360b3a4d1cdd713452e0e15e833d0651268e5c185510a9e268a5c1c9b90aa62e0a6ebc5450a86151c4d044918946124424a832b05860f4c00d829f04ce149c0f346158bde190c0c6832b064e04e4197861506a201ac14182688923128c2ca8591063e12446eb4f9d868616527cdc3851c453e665238f978a9e28627b7c36f07a533567b78cd49f2b10ac2148ba299ab0a7c66a4c1d8ece307435d4f9381921c227c8c18d0312205a7abcf5710dd38ce0648e328eab19fc3aa4f8f8036079a7c6c29504d93e2e21a80229f130a7c2bb4f878cde1a7a7b7cf6f09463e16128802107b13e0e17780b3029d38ce6fa8e331c713e0619f85949edf128c7b74f7f9efe0c0417a88e89eff242417b8a6c9efb0dd400f846f1bda0af40854f6f87b20dd41bb8f6e92330c0448c4f7b886e161a7bcc42b0c2238cc2204f77886e04242374f758192031c3bb4f73808a0e327b8c2f515193dbe2c3831f0b293db617a8a909ed7150c533468f9c621a3a7b4c3d91ecf0ddc1ba85869ecb2ca418089529ec70e5c2814f618706388a7afc3a90a3d3c26064818d1e1238e27aec2f515593d6e17a8ab0998701246614897912a152444b4f59947a15245214f5783161fba7aac29d06ad3d4e0c684d50ee205827a8c1bd04a13d3e2a0854311393be62a18894949f293c52385411491293e2a48543149d064e0be81928ba702ac2e94e75842a39d22eec1830bb904ee1388ef8805300a409d4e0382fe380a6a5c3ff1a9510360c0840c847709e411d46b9830a1ae235bc04d0d6d3cc60228f3080e30fbc0384f138a1e3c4a712c5331c4936f6022838a9b7336f46dc83b518ad3d3628085988d77019403386ba9e970af41764f498682164a325c01d002e079a300c64b000200342dd41f78c0207da733c1f91cce015a7a3c2b706513d1610f8e5a9db3095476c4f438a6a15a22ccc6010b313d060d7820d03e537860d98de09bab01040734b899baa2e242a5854917052e266ea8bc70a9e2e226eac5411ba93cf619582611c413cee5028b41019221f279cc3850706242a70ec0bb1c39) (ReplayFast.packedGroup 6 0xdac64a4291822a3bb2095c04d07de01a420a83b30256325464e8039012e324483d8ef11d521a5c2df8ea71d8617c4309865b0cc243b420b834f05260a44108821704a632348698c8a9de305d40b98ef0a18b11948324415809a0fbc0348097192241ec20a8ea902f205d40b98c9d1de3321464380b302623bb2752c56d0d4512fe1758c8c882b0fbc753824f08a60134034907b082a32740bc84cf08aa170c6428627026241946438483097d10561f783651d4e0e841278453082a05dc0ba8173192632146438cd105d6323472fc5010d47163c64f4415a0f60fbc1b28ea7074213fc1278453009a01a434b85bf0be2184c32d86a319163b1c87684cd069e43942658c8d090208441e2841505251a8e026806907de0a0c76181871d4a0d3c10b8e5f11ee327c2c783548cc30fbc0348ec719163bc464b86611d4a13347358c95076601c412784810d453bc666684ff0a2a3bc2330cec719160fbc3308ea51cd6325468d83b308313a961048229218a323464f8ea521df163c649412b80d2025c648907b219e32241f8804d02f21a5c095507b84de09c413a8c8f191a327c0de822920f504ae8678c89099e05e403483b3192a025c648803907e201342f890ed00c23b1c1048229191632340d782711cfe170c1cb812aa1db0454875c34f032d43a612a8c8ea1cf025468b8bcb219e0864015805aa1cb06d41108202a1c709cc64950e1836a40c2867c3b7219b02545e550c5a19a433c5e545bd823a16f277ac0671de91266022817902ee05d40b98c9d1926321464384db08ca02cc2658cd109320b9c70590c4a13b07e43628e7b0002427286fc20b0426322c5e590d91c2f084486e8bcb045a00dc13f850100c202540988c89190a0d3c1708cd31c2e07e286ec27f04260edc65550db87e2436604c8c9a83d709c402581eb0b8a3abc0d681b30d12094c647855918ce092c295831f1631435e2ac83db0a560f4a6b4c17502e6321464384b11ad1435610c8c8aa1a7088479250d19922433e13a8209076e32ac646856d07e2088c645802b00b616c42d986190cca0a3c2a98f26a19b09d42b68209045208b46468c8b0a0239c47618617012a0a4c1a78c88a1934324865c4650221432686381311795431e1da83b7192a326c23284db0196132c00b801f09460e2a862c36b0045430e1698e4d21830104071481b964a2914181881aa17f1e9c85ec55310051e8e2a787a2a177117c2c3446988d20702751c127023e34326d6cdad1d4542e608d8100a06740cc28e80210761414e00d83aa9d470f748294d4f86d20e32699c7c319cb1f3c0c6877490673394419818f031620aa419c901031220ca672c7930f0e06343b94cdb817205324c1c551130522f645e8fb91205264e2a789928247336c0918ea2995b0e0c4e74c51803200841c646b7831a394a2eec42b018a110a11cc13f1a6508de23884ca828b32b467240ed988614bc628406d82f602a41b283f708aa120c2ee86b71a9e19243268e790cb638447018145078a03f411b823900da03b285bceb71c293c8635b8f211c0542d6219849c858f008400f82c6a16713242c842499c1a39040208248a163147c19b8538a15f2a642a48a9ca15b2ebc2a889aca1572a8c2a48aa6a15315444514ee58aa21e72352cee50d49429e2a489cea14b1eac3e480c90ee9428e09782eea1431eec2a787b0a13f126c265509d8b52015a5bac5490a962dd280fc4f10a750926123824903c90c9e19f901e864b0c942cb8326a03f407c719509b89e2159c29d5099852e09b284bc51f1c260b942c3509586ea125c1ec509386821ad27facff5004542461a0908fa03e0d62846c5670b21422e219900aa11305ec0b9817f1a25421e0238049009a30227a6c17b02e62ff2779d07304323bca716c34103460d52698ce23085238b265ac5731e8515862b085cc99570ffc7a6415f82be05740ac8cb482bf32ac0af8d3099cb339464b5085844a41ba841cce302b633aa672cced02b63392840d081139e072c4ba5081839e07344ad5073805641ca83fc02b00b141f61098e88a0f7144c101507984ae09bc14650778386092a779cef3051941d62878586a0e7086402b50718a9a15244cc4cdf876e337a756c2b10631048e091818719b63ab2837c2eb06a932a603380651951397e13a8e5f19a507566488c8b03aa323a836c021003e0b1c1b54f1b82ea3c6c07d506b80ce09bc12a8e60a0d30bec17b89f0a0cf06f4100506581660432831c36f076141860f18f2520bf0ad402082d4a0bb18241d0905b801a004c0f55059811a08c282bc0ab021d415625b84d2a0a70fbc20d5051808a07a2827cff90046033c16a5007818a111a72ac2b51caa401a06ec0dd1c9904860908502a09b01148074f01808e3c02825c5151c0107860f08e410495093e1fb8365073d0716127824b038a14e26b4c0b31e0d31fe0c18c7e9a1735a46b184551a1541262b1853aa08f13a4822c5891b39410e0f885088ca719a4329504189e2302a81fc27d066540f609f8ee09d8306447608058a07703242235039886613242375037855e168281ac4550b752c166058247160940ce28e8202a06339340f34cd384ea334a09dc2e102750e6625a83989f0b14d47c24d2580423492076c04901d93a360248e8c8b9705dc2e54ee780923b9a752c2dd1e6535362808d4d1d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x604024811b222a0eb42d48ebf0c8e3a1c85c80fb08a600240089113193e40cc64b83f10d523d0c27f8d6b191d0eb68178c9506d601641db8c971e26145485d83aca22b06040248001000e000c01580fb191617647498d5d0ca213fc3548c970a3a327c889c3f505023aa284ac21300b53bc61138d6a8ab343ec27f85590c4b1894757c217191518966a882111919156683d856b012a322477884ff07e201343128c8b1d8e04c46a8834f190a323414982e10c2e184c76185588c4b41ec141856b09fe0254644812b19320fc402681c71d5e323c84a8c9f0a02189464650958a6a42540e1826d04993abe03382551d5d3ae6773839e9b6b36d404c836f812e32441b78c9900d2326c1f7907b012a32246668ef10a22145464f8c8d0ada012c34b834f04223ae2888c4a30995065e1a58196a21f0ff464b840107f2327c64c836f047d44360e182508d7b09441ec83130d7943368668c88a2170d241398ef30666094c12a8c8f062637f2884c3af192d441e28a8202a2030ffc64f4f038b523a1c2064bad9ef60ea2324c18701d6324c7a28c9106aa04dc1a682df0f8503d60de8c8f00ce06d46458c852202115464e81ad09fe441c64f83ff0c92326407a8c9b1a2e027c6448c9104321b0a324c1bd037e13d45d6853b212903d61b2804d00563c0c2d1864901ea166a883c51308a600841d88c97220b1154881c58f193944060de8c8f036a322c87fc27b193e09bc6488513169543f610d8c8a8c4b08a46b5430f8c4a0c3a87dc097192143e62898c9ea1ef0b7c64250e184ba0eaa863c6890ab939b6004800b1cd93ff62318c9c9eef05d40bb8edf990a0bac6494ec185d6044c73fc0b51ff933d604f8c9b07de0fc41f98c99192e32741b78e969697025c5e5802b0136322404f8c9b02ea046c5a58c8d19ea0fbc1f884691932325c101820720c6082416d845300ae39a485c4cf5812e2f2c04d8c891696323408d81750056019c73f8c9719ea080c103820905b6015c36185a904f23a1c649810105ca114c7dd4e7f8136322404b8bcb023605d40338047013e326c1db85bb08aa41fc64e85a91d7e1a5c7a1827b0d46324a67ac021075511a61f783f107e6326464b8c9d08d2418a5a5c17504ee39d2428c1150236042c64245fb84de095477985fb1dbd1ae605c8587003e007428c82070756163c7bb46599d0e16f416d82eb190a047c08045bd8a2637da25fce75191911e62958250883f003c0fa441d85b60bac2de8c84866b0b6c189834319260d2c19a41a5883a0ed41db81a5192a326c23c841f070d107664e812f191205e473d8ce705b6045402384bf19260bac646821500ba16cc332841d0ab31a5c00581f2883b43d464d84cf083a152c20c44bf82f218c46738107020a0b6c08a804706960f9473f8697192209f4140809f191a327c64d90f1099e32640cb80710bea33d442843e580ca020c0008c8706663b041bec31306e3055c0a641a5834a04bc6448e7b19ce011c1da83b7072e325464d809f19220dc410e834f19320df41f28c9306aa109473f86f90a4613620d2cc9d19ce011c0d28b4b076e326c68b809f191215646488179193201a46a28e7f04e212fc64941a5993a1a1c26681a5191205e426045598cb21a1c6738b4b076a0edc64a8c9b06d2027c6ff83e5084a15c4648848107a615ac64f852b0d7209d4649855905d614046464b4b820e339c0978c8902f204543008b4b1936027c87a8c91191a0d3c8378ae49697133c5a54cf58412086c645804521c1336602e907f00b208546458025191a06d48074645809e026c09b8ce7020e045404f8c9b00e2137c64b8f03076e19442d9805d20fe01641048215191600948708c8c80e3027c64d809b1912325468d902f077216a42d986450cca01c420c8481099a133c2658c9c86e304546488cf5192e119c1d783a9003e0dc40898cd91cce0ba41388c8c99eb061c02780a119220d3c10e804700d204541fb83650b92325424c85a90b5e191c73d86450bee0e941d084531cfe324c1be8cd1190e431c0b98c9d032e12dc1e4854507890df616d82eb06fa323467a81f89cff05dc13986968933324410e8187009e028408a8f1d20e600940028c8b093239fc64681b5044640c410050f185d6324c1748ce7020a045416d812f191218dc8788c8e8c6f0d2c0bb806704f2170c717863702ae17f41998c8706260532878c1bd0a6a3da424a8e729e87019c13c8ea8872708741a48415072616ba78bc3f107de0fd464b8c99193e14448314ce782622f2c0448107022a0b6c6738c9b07e20fbc1fa8c971932327c26f9063192a13fc28e902f191a16a410a8e7b03f1339e0988bcb0112041c08a8e67192e0ff41fb83ff193a326464f84db19ce132c646849705d2161c6e985310a3210842b44e6785b6137c1d783a9192a13fc12e802d05d2323410a8e6699cf021c044810505b643cc6498ce719120d2c19c86351d7e3b0c78b437d85d632340838115025e04c42c78c89179632741be83fd07f243c21becc9d02f2085487a82db1e860df464c50f584e2027c6484f4380d205e40258d450b8a16a47328f1686fb0b6c04f8c9104e2427427f85711e8615a4647852b1b820df2879c3fd07fe1a8c64e50f1992e439619b8c98a1a73c1c6434ce7825e3bb2330c36b19cd10568398057191600940da802d0046) (ReplayFast.packedGroup 6 0x7c2f9423b8366326405b8c9f02fa0414646804b0166321c032824d003e14041ff823b191205cc2e286891a8e0896295855e836702dc64f817d020a323402580b3190e019412680a3003a0fec1128c970a0208ec64481730b8617140d98ef51d021a2464e8c8f1c0611e42af423b812a345c8678cab1795089600f83a9016e327c1fd8105191a012c0598c8700ca02d412684531c3e32740bf84830b86189c26141b380ca1b1482e82db219102de0be814719260414646804b0166321c03280b7016a0934051801f003a163c2c38c9d02fe446464c83f91a8a120c2e185c50b8e184c74086271cca197c70184c30626114c0d98251191e3bd42ea84ff05b615a41a2856b068e0a9c1498c90836714ac27883c907620d9464b417d816e02d400f817d1c1e325a0bec105191a05f41528c9e82fb05f464780b5016e362400f801d223606520bec01f016602d405b8105191a362412081471926012c6438065049a161c2c78c9d02fe171c32f817d223232620bec365090605f20c9c215179505f629683c8828f051c05b80b51b12007c0a380b3190e0194126817d020a323402580b5016e09042e28eef065e00741ce8225191e06cc11d854703250e76025852b0b0e14cc7f78c8e84830e741208c9c873b33bc64b83f119360e741fb8c98873b0e74210856307a50e762b483958a62161a120c3fd192e0e541d54147993e02cc643817d020a32340258065049a051c12085c51d523994753839d08a6119c64b8501074a004c788439d820a32340598c8700ca05f4120801f0762325c2808f1f054b437c10a8bad1921090605a80b308020ffc1fd8c9d192e326470f9062828f327c0598c8702fa0cbc0828c8d0096019405b80b5049a028c00f801d0b0e13c41128c8f03660c5415282410a5e326416185c31d02051c24083d8858702d4059801f08020ffc64e8c971c3e0ea2152c065049a028c3078eab1d0216fc0a383ff07f6120464b8e19193108961948250820b02cc6438065016e02d412682a505b60bac2c38c9302fa146c64b804d020a12f42788c9f05863d441ff8c8f0b8a18e42fe834906963244084c09b1911041600e82030412146c64b804d0166321c15282eb192605f405a80b70b0e0b6c032824d0d72327c0828c9b07e2171431c810906920d2c6488c891aba08948678c8b179600ac780410982fa093400e85fd0666323c189853304a104160598c87054a0bac649851b192e00741018209009a05f4082810900ca093404e8c890696027c04c906f1796049c3f887e9073a0e5c72e46b9841201340be8065049a00741ff85c50c72186431d8c9b1a2e027c6448c911cfa0d2c2e782530bfa0c4c1258c8e8c7708a45e585d1844e434228dc2a5016a02dc2c38109003e146c1d845198a36161a23cc31308f10a9605b80b5003a41d4103424d8c76327c00e824d054a144c10342a58c76327c126851305820b6c31d8c9f0a32325c152852b049a022400f8017003a080c1048227192209bc1398c8f192614cc29a82eb0b0e3264642842f01760d9464386b917960254644841d0ba2196c04c838d078e346c64d46b9823e16740158d51191518ee152824d003a155413a8c910c76173411382028c7709d4648824d003a16ac152827b191e14dc13a8c910502324c28c8c97049a022404280a3003a0b6c16082eb0b0e321421d80bb190e18ec27f86b9175b025c5e546b9823e172407d8c951c2237fc79885af1936322c1db907e8c77080c6ae8209044a322c5e5802b023e167228cc2a5049a146464c863b0d72327a31dc01f003a33f428e8531058218ea35cc24d003a1ae428a82068d73146464c82a504f6323c29b801f05822eb228cc2a5049a0f0c28c82c11ce6324c17586b9193e09d46488f130a711ae600f851d076210dc35c80bc9ce70b04152824d003e0a0413c8c9f191e1474299863b9ef60ec22f2c323190d14661e182a5049a00741038cfd0b990a96126801d054a327c13a8c910a3216ae11382008a3309341528c9f04f6323c7a88281065b0d0c64942c3858202cc1758328854b093400e82c304a2323c1378c910a2615a415282028587093400f8017003a0b0c19684bd040e15a410182a50686438c64844bd8a32161a196c01f002e0b0c189824d0146007405b843b017632141ec8c8719320cb427f851d192e0ca47909102865b081c1a18e7306590936051801f002e0074646827f04fa09c413b8c9f19263244647809b012e32245e5903506260b0c1918c87097a093479e829f1916163c2b48c9d1b1202dc21d8c8507b2046c64c8ef70b56380a25ecc8d04fa324c13f8c9f2206323413b8c8f04fe327c29a8c990a5609f464990350646321c18982711922026c64490f51936022404280a3003e133c2418e030bca197c31d83c9097a0d9422983a9192d40d664682711922025c5e5827d1926026c64490f5193609dc647827f193e022400f801d04a2092c299829b068a0b047bd858f2236159c64e80b70762321481a8c96a23714cc2c351198a62351a88bc3f52173027c64d45b79912324408d817505b608741a78e9b0c720cd42db80fb1c2216bc8398c8b0a2635422dbc11b02ea028c0018cf906e216da778c1811d7e01247a18c8f0b52191c00480110d2e09f41398c8d192242e45e58ef109fe14743548c96a17308942898d6aa067)) (q (ReplayFast.packedGroup 6 0x321407f8c91013e326c0a38c890b762eb20a3c0ff0136324207fc103192e03c4646850100a2012c642824d21be09040ba8c89012a02745e590dd193501460818c97009632140788c8d020a3274126805102ea06046448c93012a163c5e58c9f013a326c8678215195501460258c8501e2323417080511926041464e82a50d4501460818c97009632140788c8d0092093405182e3054a327c0a58ea90b7e3a3475f8ec3022a0e741cb839b00a23ccc0a383651915014608a80f1191a012c64280490146005c10481ef0b36014407f439d8096321412680a31d1a04540248ea91d863a9c0788c8d0206325c36281fb002606bc1d08c8b00aa0d967638bca854b03c46468103192e012c6428049049a14041528ea90d8a3a9c76190df03f63244009809f0742326c1db8bac854b040c64b80f1191a14042aa8105193a050c643801f00ce01a426c8c8f1932126c1ec85370a3d042608a80ff80c22f2a078c105193a050c64380bb0172012c642824d0146007407880ff193e12f40a5820705b63aec0c090ee81ff03c40848103192e012c64280a3003a0d945e583b7054a13fc1d1864d0ca238442d9839d04020b6c08f80fe873b040c64b83b70096321410482c3823e0172152c3651796040c64b801d073903c60848105193a050c6438103192e012c642824d003a114c16180f1054a327c1b28bcb0236322426e909f1932168c31d84ff04050a960258105193a050c64380bb0172007425e82a5040d0b0e1618bcb06cb050c64380bb003e005c00e82290402080c28790008587040c64b804b190a114c0848105193a0934051801d06ca0b0c0c08c930b1e327c0848143190e02ec05c8103192e00742c3850f073b174410143658206325c1db8105193a050c643801f00d2000464c805909360f442d984cb07b6199426684188587012474685c70b820b6c3288007040e13fc3544109820a32740a18c870206325c0258c8500920934051801f003a326c04e8c8902ea02645e5811b0212114c26d84cb0902126c64c806906ca16fc2e0865b005a00ac1e28c9519160f6c6de4109820a32740a18c870206325c0258c85049a028c679860100d20ed464c8c95093637fa082c143190e12d408282db003a04246468207017602e425e8590820b04246468105009632140c18103192e11540a18c87017602e412680a31d76019c0348c8f19320c8c7a885370b0d04166498103192e028c0258c85020a31fc2ec8651021232340c184550286321c05c824d003a3aec00683a509fe0bbc10341eb89fe3b6a084c1eb0206325c0848c9f0a02012c642818308aa09340518e6d1d7504261618c9102960e74084414b8286321c00f801d00ce01a4647814b19310e760258c850306040c64b8455049a028c20042c3809632140c18103192e115412680a305862f2c04a8c890792327c1ce8401823a33ca1cec01d00ce01a46478c99073a14d412843c9809632140c18103192e1154126850121be09021cec143190e040c64b804b190a028c189832319260b8c63f8f370b9d052e29a825102960f62161c04b190a09340c18e748483182482d83a4828709040a18c8d009632140bd824d012e39d45e54241809632140a18c8d05c232440a18c8d0206325c0258c8504820fc486d8d1717961aac6444241858632420a1c39d193e01940258c8502f609340248139028609042e18e110206325c051801d040e080c16d82c10c763aec63f80bd1936114c64e843b0763136c265439d80ca012c642817b049a01240a182410b8638440818c970146007410382db058231fc64e82a58b1e0bba120c103192e012c642801d07fe0fc464f8c9b013a027c10380990b6e2f2a0a1c103192e00740a1824119220a9410082db21e60b0e0258c8502f6019412680a31d1a167c08e90cc854b0904648804b190a05ec0328103192e01241268513193e08a41ff822317961a5c64585a9023e41ca120c01d0b5601940258c8502f609340a180490206325c04f8c9b07e2170c708841d0211050e025801d028632441138201044b0b0417741438096321427f8c930a26327c08280490206325c1ff817b049a01942e286890482323c0a18313044a3d420a1c103192e012c642806502f6028c1268ebb08aa327474681150092171431c85bf1cf2172c199814319120d1c0ab8f3e8483040c64b804b190a01940bd80a3049a3aec22a8c9d1d1a045402485c50c7216fc73c80e1062a17f40ab85cb068e3cfc64441eb80960b8464241038206012c642817f0a2a07aa11dc215191907ae00f83aa836700b46d6841b19320f6c6f5417f85c23232081c17f1936040c04c8bca820706cc648801f075210dc22983ab009632140518463193a060c0818e11023e13fc0258c85049a41f464685190a3a02e464f8c8708022f920d9d0b902ff007c1d48ffd003e0eac27f83a9086e114c0258c85049a028c0c183f31d7601947368c87191a02e428c4147828e016a0bec213212a051e00281f2820b012c87b40b78a320eaa025c0b3190e007c11d8c97009605fc74b8c9c8097012c6448d17016e327c04d8c910ada0fd40be81471926041464680b3190e019412081ea809702dc64f82c30166321c0b982410366326405b8c9f02fa0414646804b00ca0934051801f003a170c2e28e810d123bd42af8c8f0a561af2120c23b192e) (ReplayFast.packedGroup 6 0x12c0868115022600445e5809f1cce32441d483af21ea09cc279812b1919016e01683b900b509560ba8c88849b14441d742298a02040e0818c9e8417123c0a740fd84de03f20e1cf431d8637820c9c011032506461db805a82ff2144644412b9d82324a07ec255051d01362528154809309340a64011812a32240268c85009205d404c8c9b002208241178229045a32446468c8b023a41ec1a782e11e82180c7618e651c2217dc30b80fb21d60a4c004840f0b89004604c8c9b012a32240268c8502ea012404b8c9120f6064464f8011192e144411f838f00360dbc64c8061193a351426785f121d9004604a8c89009a321408e809919360254644812b19320134642804b0022114c22a8c9d01fa01946438f07093612ac26540fd80220254644804d190a026464d8097192241ec1f8817500923aa475380fd02fe1e241878ec7191a082c645417f812e324483d804d190a012404a8c8902ea026464d83f11d523a4c34b85f10022115464e84530322327c0958c9921da1334265849b0b1e33e42068c9281fb026464d83f1009a32140248095191205d404b8c9120f61a5c2f885c50c32115464e84530256326402583b3192a0da473590ed099a105c1a784cb0526125c10b902d1915004604a8c89009a321404c8c9b012e324483d83f102ea3b9c07e8f051986004416d83a509fe08140bf40fd812e324483d804d190a026464d83f1012a32240ba8ee70322327c0958c9900ce00240068c8f01fa3ae41d285351d260ecc27f85690bea32542ac8e6b193a133c8764191812e32440e18c970132326c0c88c8d21be0a320e1c09919360fd404b8c9120f60254644804d190a05d4024811d069e36d464e84cf21d617e42f886190d2e334c03380090422323c78d8c8d05b6419a026d0d903860254644804b009a05e40bb8173193a324c643846d192e04ac64c8d6909360f440aa83211bd90cd62328c9c862b119c64b404d809a43ea0e1c04b066901360268c970262012c233810c809b0254644812b1932012c18a8c950072403c1f8804d069e04c47638e6b021a322c104846120d6070c64743358262043218ac3f1009a41ec04a8c8900960ecc1b081311d8e04340858c8b08a60b6c1cf864f1d4e3994754834f042e3d0439d86fb210a32320c8c095191204ac64c839103223a9c04b8c91062a325415284ff0c4a0a3218ac04b0072403c0da8eaf05190a961f883b30ab506461528095191204ac64c90fb0bea02546448131190a05d408a83f1009a012c13a834f21da3aa40c884cf00ca055c8698c9c854b08a404a8c89025632641f880971cd601841878c91192a006400d864f1d4e09d42b683b304061a243318f2709fe435a146cc97012a32241528c8d1c2e14046458e711d86185c14642a5812a32242b6827507e2013411482a50c2e1864753830f026232140ba834f0b8a1bf47d486f8861f0fc47358061192a00641d98361040613fc1d042a5812a3224146c34f19a509e60bc8c8884b3060c0c28ede83ab049c16d8047009607546488637222e027c64f8c9b07e20fbc1f98c971932327428e846320c507be10d8c8b0a2635720eac233024e0a0c0ea820903dd093618985ce83ab323c648824d19260964648824d19260d340938f77030e0b6c023804f00960d5431b81d50fae0c54643814d02ae188212cc12705b6012c18982bd0b9e18d475f8414849b0d3c10e81271eee0b6c1758c85061e3a6a0f7cc91069e08740c382db008e013c025832f0c6e0d543c381d599ce04da0a5c09b1912049c0a58227040906b60658c9c82973574645802b0136322404f8c9b008e3ddc10d8057044e3afc1018d6b08d2323c7a18b4b1dbd050e0d685fb191d041616d810a8207027c64885710806345c04c8c891796040c6468105191e04240a1817902ee43bc64e414384e208741a78143192a00b478e81478b7216c20a1c271024e0b6c0a08c8b036e0874023834f00960114807802319320d9c0348c9707ee39842e282530c720cd41254109992232245e58c8d021232140258d74820b027c64884031a2e322404c8bcb0ae2040c6468109190a09c410e8047009604140a182db1add050e04f8c9104e208741a785d51d86185c12c828c82130b84355410580ce012c776810b193a0b6c88781791d89040e648821d1912049c1a785131aa215a4645852b20e607542d48df70c620b6c7bb85b722163b7a07fc12f021903c60238df71e2a323c645806704f200ac74140ef84020bac642811f220e325c10184ff0a26327c88b85c8814709b46334051813e32245e58c9100a232342c785b719260d345e5811b0112192464585131de637dc8744051810e022473a404b803e040c64b8143190e02e405d804b07fe0ff41fb8c9f193a326424d839507b1012e0258c85049a028c02880ff193e052c0778c9b1a2e02646448bcb02363c12077c0ff193e052c028804b190a093405180ef191205d420040ef821203fc64f814b00a203c46468103192e012c6428049049a025404d90cf1796324465f81050c9e194473285b302fa03bc02e41058206325c8678105193a01440a18c87003e093c1cf8c9906c2126c1e883e9192904260788c8d04120424644809501362f2c1098c90821303fc64f814b00a2040c64b804b190a0934051801702ea16ec0848cf281ff01440818c970096))) (q (q (ReplayFast.packedGroup 6 0x3c60038c85192606040088bcb008e012474e405980222f2c01680588093002c6498007190a00445e5804b00ce01a40008009191e32640248c8b036e413464a805b00b216a4743811f081901c617181f280b700445e5820904260804646405980222f2c025805b00ae345c0bf4049992600445e58007190a047c0088bcb0012001c642818105be041a005c007190a324c0c080111796012c16d800b191a01c403380690012323c64c81bd009232548268c8b00b2326c68b809f1912324408d810680b3012c0338c8f037a01a464c904d19160194643800905b6001c64280110806016464880a101e216a47438ddf08a6137c64b8c7f193a137484f40f1a1ce03c2083c0fb1cd241ca02cc007190a00445e5809b029632240fe811b026e086c365404980e2002400082db000e32140c0801117960124648809f0136326c64483b90236359402c404980e20194643800905b6001c642818100222f2c02581071a2e322408d834d01f63b742eb81570c720122083c2db000e32140088bcb020e3a1c08f80fa820f00445e585a9043a016a038c2db000e32140c080111796011c34b8ea90be23a4c0388105800e32140c080111796011c0258c9b1a2e027c6448c910c660d342e58c8706fa3af2038c007190a06040088bcb05b601c42cf8c9081e3412c64b40b7836a1982038c0111796011c0038c8503023aa474982db0096026c0a58c8903fa046c3199033190e0af41b88e2e801b003434b8ea91d1a16a47618003001e40bc02c81fb192a0edc27f8e01192d003604f8c9b000e32140088bcb00ce002464780fb1e62384464a85af205d002e00381ed05e5001e0088bcb000e026c6448127016e03c4646807104120424005827d0659002e0788c8d001a39ec05b82db00e208242ea8c8f000e0424082809b191200445e5804703e6002c34b8f4b02e61792038c0f1191a00445e5821500e1041667a800680e303c464680b705b6003473d8631000e026c64485d5191e04141a38109062601c4649817704fa0cea038c071020e001c04d8c89064605c42398832821303c4646800d1cf602dc16d85d5191e1a1c003809b1912027c64d807108a600445e58d3b191605047998cf5010a09fc6498c9f0b1e327426784c0820b03c4646800d1cf602dc16d85d5191e01c408380070f0e0a6c082846120ed04160788c8d016e0b6c0068631000e026c6448313067a324c0bb903e81e302dc16d800d0c62001c04d8c8900222f2c0a582eb1eee324c1a580f106260ccc14090f881e300445e580070136322405b82eb19260754647834b029607f40ff8071020e092c69d829b1916086c3c340b781e202dc64640f180e20c540068647000e026c644809f193601c422980111796012c1db83f11a96093c1d18c9f193213fc65a8c8f04ee18040bc81ac816f00343238007013e326c038845300222f2c0a58f4509fe322c01580b71c2611ac64b8cf51a2102de0088bcb000e052c27f809f193601c422982090bc20c52006c0070136322404f8c9b00e200445e5804b0b520034646846708c2325c0e083b7016e0804428820900b902de003809f1936026c644807108ca3274267800d191a17c40088bcb05d6049c7bb8197192500362d4801117960854003809b1912027c64d807100222f2c2338c97076e049c02e400780e20c5407880070b5239ec3238c91016e323413880111796084c03884530096119464e83fd001a0e7c1148013014207cc097810481e3001c2d48c91016e3234138807108a600445e583b7193608a4232800d1939001e0088bcb192202dc64682130096001c085811500ba0edc68b8108800f324405b8c8d00e2114c16d833504e200445e5821307fa03c40bc8c891a2e433c0c8817d000e08f430340f180222f2c02382410452326c1db8184816f3244038845300222f2c023804b01e2042c17582e9192609cc10e80b7192e050c2d484150522049c64e8c8907fa096468b90cf030b32fc00081908287324407886310096042c1758c93069209cc16d8eed193a096419c40b7809603c408582e900e211ac12e80b681e301c418a8071020e04546488011179603c42d490730257322c07fc1b504460802078c071020e0454648845301fe3274078827504de327c2de8c8e81e300445e58c91043a3b240788c93001a13fc6a88df7040e050c645400d87fa191c0088bcb008e0e8c1d283b7001a345c13c869681e30ff432380111796011c0c2869703d603c207fc04b019501c60088bcb0096044c08682db022a04ac6488071191a0bac1748393192501c60958071192e012c00881a5045203fc05041a58256324413880111796084c0388c970096044c0868ce7022a0b6c2e4859903f2427464a83b71cf6020468b85a909323222095c071192e012c089810d19ce045416d80111796027c64d83b70256324c1758c8d042a01742d48e7b034a397c0fb412b80e2325c0258113021a339c08a82db00222f2c0958c8d04fa050464581c309fe140464f8573045614a20e1c011179609f40a08c8b013632240bb80470b92325479881c3191d04ae04d8c8902ee01c464b80111796027c64d83b70096044c0868ce7022a0b6c023814b09fe0d2c2e48645192a326466c90f10b523afc64f863107ca444a038c04b02260434673811500222f2c07f84df0256028403890e48257) (ReplayFast.packedGroup 6 0x40547f040b7815a053a059c5530a9e26ba051c3311bf2169c1a840898042092a043c3cd0a79001e27c8006810b007400b81e480f300dc0304071848e09aa028c0db00a101762b1859280b702cc1774059a0be04f2029c2b5027a39341ab82ed0082357a028c1df0edd012e02580c5018e213a025c88d0186289a024c04919c2049460640498232047c5fb40118022344c08f8c2e8023049c08e8c0e801f0e5c284400d85da0bbc1ab8f131fee4192005c29506b90026123853e800f0f3429f400583be037c16b400389062dca000c00505b600246468007190a00040018f45191643fc647822720cd000e008800300160002002c01100060004002800b9922028413a8102800b00246468001000e32140088bcb0096003c6498005191e43fc6458f45036a087c172800c800b003c6498009191a00140038c8500222f2c0018c890236012c0de800b190e1674012802b1916087c13081e0801f027c64d8009191a00140038c8500222f2c0018c890236000404480850502445464f80570b523bc46a440098002012c13e82771926323c0048c8700170c8c0268d3e8013001c64282e1000209dc6478271192200140088bcb0006322408d859d005a00ac64a8f31191500160088bcb047600040088bcb000a324c1398281192207bc64f4005800202240088bcb0016001487e4003800202240088bcb013632441388273191a324c001800b0432001464540038002026c6488273192609bc6478275193e09c46468085000e32140088bcb0006325c00485a9220a1962004cd1700222f2c04d8c910006325c1db800705863212001c00104e6324c1378c8f04ea327c1388c8d010a001c64280111796012c28e8dfb05ca3eec08f8453082a19642d44001800e32140088bcb0002021c004800300b6345a004c05d192200445e5821300123232001c001002201740508049193232240288c97000e32145e5800f191a000c2d48e871cf60cdc1c7845309fe107c3574049800e321400883fb07f20122001cc89001e32340038c8500222f2c08d805d1922014c0008051192e015c02c8003192a380426f84ff08a641f470886ae801f00040288c97001e3924645400f800e32140088bcb02360174648805320e616a42d88ec90c3201c46478ed9001e324a038c0530002014464b85151bed002602e8c91000200445e5800921a901760008087000e32140088bcb013e326c02dc05b097d014e00082db00a6323402e83f3193a014464b84631e2d01760038c8500222f2c64d8d17013e32243558c9080a70b6c0288c97010e001c64280111796014c645805b1936345c04f8c891922046c83985a91d0e04042298ed080b7014464b83f307ea327464f851d1999014e0288e49192d01460038c8500220fc41ff83fd1936345c024cc9f00a23272004c1b50412080c72485132202325a002c1b5041200445e5804b05ca198410e8c9501de3242000c0111796012c0048001191a0014104800b05ca087410d8c91191606d4006c0b701de3252005c209000e32140088bcb0402081472d8c8b0432324404f809b0a2a326c6448c9701ea16ea002c007190a00445e5811f000e32140068255001a01242d886190b52191c0038c85030632740bd8c870012000464680050016324468b805305ca016c64b805d191601c464781bd014501c675280fc80bb345c0088bcb009606d405b8c95054a13fc10190d10d45016e0038c85030632740bd8c87199a067c28c4053801a01242d48ec9000e32140bd8c87001200046468005001632440088bcb0096014c647800f0255014e69f819d18f9003e0d885fa801b00240008c8d000a001c64280111796011c741800300563a3464582db01fd0016025806700d201946478c99190e0c8c24a81548003001c64281930002322c0d780050b5239ec17081f2800b00046458011179600ac0c98007190a047c02b400180222f2c0038c85023e064c0068c91001e0d1c0a3819300222f2c02b804900020012007c00d1922064c0048007190a00445e5800f000a060c0ba8c9d1912345c02485b30cca014c64b90dd0d45014e0038c8502ea322468b8183193a05ec6438193001200445e5804b033e014c02d8c951d4a06ca02dc04506ce18f2029c007190a05d46448d17030632740088bcb07723a1464a4049800e32140ba8c891a2e060c64e8011179640bc02e8c95219e3a1464b4005801a32440c98007190a00445e580470d2e3aa47418efb0b523b0c002845300ba07d41cb84ff2211003e0038c8500222f2c03380650102323c6438eff0c0900360038c8500222f2c04d8c8902ea39d2005c007190a026c6448175013e326c0088bcb008e1a5c74185a9000600b402e8cf3192a0edc22984df192d00260038c8500222f2c0238c930302003c648809f0136326c644811b001232341718141001a322a004c007190a00445e5800f1922026c644811b0016324c7a28c8b00560124361805700123c0a024c01117963d14645802b000e321404d8c890236027c64d8181008e08241009067037e323c7a18ebf0759003e00580111796003c10c821300b6322c0da8c8c801f00445e58047000e3214649818100923aa47618e930d2e17c42d4800b00b232540788c8d05c63b8c362817d00e2041427f8053001e06446ef8c9708a601e2078c00b00222f2c078802b0255)) (q (ReplayFast.packedGroup 6 0x168c57085271216108c23a83070fed108e2b185910a3603ac265821388463e22075c1c5201641da060c0c10a9e2d02066c3070ff103062bf854f018215842cf40c18b3e2d945648aeb16aa158c02e85910a4e0cbc25a851b046635ac06685790b120c5c5a6862d08ea030434a87fd04262d72066c5630b2212d402e832f159210ac1a280eb019a0c5c273862d0a721a0c24240eb896a10ac15582af140a0bc40758465169a116433a86690acb3e94221451b8a7a146c82445619cae159427885611c36402c29190968b47150c59b40cd8d3a033431583c3062e08cc29e459f8a8a2d9a2ced00b0b0d166e14d9018887b007421e457f8ada15fa2cccb550a922d6a2bfcb390a922cd22b6c54b0a9e2da22afc46f08ea042a2adc30303d515660678f628aaf159c82045359c7a4072298c1d71fba13dc1e2452d83e60caa28ec91105f629ca28dc4f707a114661a08d7c8a2b036c7fd44f99cfe04320a1c14317b5137e115816d06b9134e20b8048898b138c1ae44c3876a3692260c4ed0aad12fe08e8c10897b13142c8449b9c8204cc7194499876a35da24ac16d0e8d120e271874688f30adc07e446d9ca604fc85b85e688d7084461b446997fa0ed468744459d46301c20fc11d184d1076278841b8ace147a20cc9bb0aa62e12162c13f05891056022808a881f34f41708d0682e3025c0b88136881b0a6c1c24409a0ee14fa200c55112f90ff66b58f4a846b042c6dd415d977a08d456c415982b205740ad8cf082b300040ac8cba8237046c510837f142901be037800087f7025c1fcc09506b90fde58d8b23096e2c4a1fad03b01920a02110c221006e01e40da8201026a40c21f9c06300d232ba1f8c587092e402a1f4cfad1fe90956032825487cb10b457e43c9874607821e2c587075b10ec21c802287470dd480a4107994e041c65283e31a5d05d607581752112060c69c414b839e186c0a543a188fa21b423a886b08f621a443383a110e2148443a84170746388c334869109a212d4437908d0a8621ca1d0c47510d611ec43488670b120e5c1d688750a4e20ac43783a10706083e274866d0d16195c34684fd077a083c28343ad88fa21b423a886b08f621a44338397082e0dc41d1c38310dd0e86434847510ce3d84435439f80121da424a84310b0d0e765248fc316510e6e7a68c1302ea2fea122c4f9048a14ea1cac24704d10e4e0ed82d887230c8466d438583460d721bec4e9039e13f21bbc0370115029e025877d01921efa017c02f04ae029c0ae840882e30d4c74a8344809b01340b843719c46194c1dd405f80be08c21b7c1410a3d0d9e21684b70cf50d9617b8a5e86c3363471d434d831640821a5c5630b210cee315866b1c750ce634a8335896a4072199cf230d1e4072196c86701861f8a18acf4f11410c3e567854f15b90bce09f842b05df3b3c75642ed86623ab2175ccdb1c520532174c54914350b8e4918549124d09f6171854904f309f413c42e385c624244fc83050fe90b8e171879b06062342171c301060e1efa161ca3d109206344f942bf95aa219406489e4854b2ab42a18ab085272ca4148c54316590a3e147881f0a86208a147c5490a822072113c2271ea20992146c8030a92201a0dec4471b1a06f2140cd8d059d09f613e88cb06061e5213ec30706021eea13cc9f30fde0c1448142758ac642ca0a9c585221902d605a8112817302e40a9417985ee05e2139c3772231098e1318e4484df0a74133425980c632a212ac3fd2009093e1608ffe848309fc6a6423d802e174a105c0410c7907de02081e883e702b40b5820a83d73e642588a4f148e07dc3de81eb13ee0c1c0f941f7909a11d451881f7148207ac4fb8a090a42292c11e84b50482407211ec3970b1216442aa81ef047a1a82120c691047b19a47b0847b144908ee2c6839709d207c42834225854240620f5ca4f03d6291a0f9c527119d07ae1938521149607ac2c4858b1462274c0d8cdc1068211d42328225036107ae52581eb13a607cc7cb42299e9215cc71641f39412278c2568a25070607cc3de847514620e5c69884b51b8107ce0fb8a41047621340c59021094628e20f5c1f3146211d429381eb0f7907ce4f182b1149613a411d884d03ee290411485a10d3a199c340903d1472128c25081f3143108a62148228847712c47cc4229944a10b42508a38843f061c3a3421980ee0282109c18f09a507f62c68397208507e66eb82bd06863e0a0fbc4a91f3107ce7cd8a2483df13a428141ed870a10a4062844483d70bfc467416181920582070c40d0bbe03820f0d04f01ae39320eac5670b99070e8458586837f0b1c12e41bd855e0b3a006c2bd067a00345c141b39b2638e20d8c5271b820d042908eed035f0bbc17982bf040506b678782f0834b081c118419f9ca61dc482a41978a86266a0c9c1ab0245014e1a080528323395409e41859c9a04f406b8f24830322bc29389ac82ff11d43f3417d9dd6078a0bdc4070a7d05e617d8fbe82ef3f5c5a3838116e105ce3cd85490f29052e27485890afd051e2898204828731b41ef8c6a820f329c69441038206041c491414184ba0ea2095c019003a038a08dca05021327ec1c289fc820f355c081837f12290416021812882073ce46ab410189460f641f640ff8ac63d2207ec3450b2903d61fc8d0881e302c47c540ef856a) (ReplayFast.packedGroup 6 0x15e209cc2b71bdd0306211805303c204e45b48a0b0b6603041238bc71ef904e62a4843b03c207b40298b5d10fa281479d818d04521ff41cf85eb02c204e46eb8fa2873f19ac71c85b8845307841818a0483c310ec0f68053056e07845b4888316c608a44008e41019e035c2a18b6b080e0e7c2d94229856e08a42d980c10946091c5ad86150ce217720f0c549087607b40298b5d10fa12740f085650adb11d43fe4565856e0314838854109462d9c5aa82471c761854338449d90fa2d7402982b7169a390405f8e390ce241c42a08615048e2d9a0f6c43b00a612740f68a0b060611f440041ed895211f4400888316d22ce40f6847316a507b60c482b703da26748138fc0893b15242b684a9166910ee258822908751216180890a829313dc7d6405180a20adc1238769094a0524203859d0a7d10ee25881e088471214575440188022baa175c407181509ce2a48b528183150c2a48b6a80a7168c0298423018209cc21984c908ea09d46e18dc105d612742518f6f07a611bc00f810a84e703042118053093e11fc0e1c1a31f5103060608b410846014c2d381c50ac103062d1842300a6128c0608433099209d485985951b860bac24e82731ede0f4c0e1846f003e11d4173810a8183014c21185a30182128c28284a3093e158c02e8591096a122c24685b70a7a41dc14f83450aee100c2dd8401085213442a7869110ee19a4784856513f50bae0a6843b05d516ee2a78b308b6f153c59940c188462bac0608b4d0a4e245423a859f860e1ff2060c05309462cd42cf84230a422d942c480530182168c24f8b5d085221f4575856300ba164425a848d203a14e434884e70cd20d142b28429140a3cec15781b28b47129402945a1855e10a482341c58ac6021c14f8e36810f158c1e681c5010d15862a78b2e8a3b15444c945058a9e168a243c5630979108e2bf84a300a508a62a482288803153c57042298ada2ce20f0c56d1669033610e8c4681832b24029854f09462b02029c0c10846033429384b1090e14840f08053167a2d04486887914de2d0c2b0850480a707840608423019a121c02984010451121e1a08f490ae60d5a200c5270a4210045008a7305ee2442200c4b10952121c28e842b0802141417b8a068a3b10ac29388bf122620b429082f9122e1e24274858b08ea16f46e5448789621704429440185ee2112114c527140a245418282f70ffa08a453b4053896212a42dd840106823d5402944018a42149c847832f080229cc4888b570562162c2438429169211d417f87fa890f13a4258887b0b42199c2a88443132e03142e487fa8803148425484b108022d7c53c887f069a1ffc28e82f2880310ac25484b10a4e13a424385b7027e10042e0ca75069a1f142e485ce8b6f12c4429855105fe20ec2e48778890f20b446b813f08030ac42c585c083c3108c0668ac90a4e23ac200909114a2172417f87d8819b030421181e1167a2b0c5a08ae3090e171c2588879027e149c48682fb14de033459f8e4d0a8602fc5a28f530ac6100c7c440cd8a4e243423e80cc890f27f429383011219078621185e50be6078424385270b6e2b9c2e2ca01060224422dbc527085616dc57589e715d2219c47b852101920abc1a68aed0fc611d40a58ae48b6f149c2e285df027e0d342db83010ba116de3d784750b6d177e2f08a028b8b149c2d5c845060220b22d4c5df1409121e55989d90a4e0bb618088ea83c317942f980c1084616a4176848716aa171429082b50a4e393409e804103b2150c0f08b58890f10ac2d5848715d2219c1a687e308ea2b9481e86810cd6159228ec475096e2d3a243c51d027e10ac2b28e4d0cce19c405f8e310bde150c24386b70bea2d822e8c13f122617c419984750b7b12dc487451d8ba2148415a85271c9a04f402081d90a8622040f0c5631e3207840118203203611fa176c5270a420bb428e8ae685db10ac2d582ed15da296c47b88670a0b13a4158858b03e2372c7d7850485db0bb453c82fb122d0bb621584e90bee04fc1768a75069a1f1423a85bd06650bb6158858b18e60bb22fbc82d05f6214a2d4cac9158a2acc5638861085616a452885650cd21a442a1901d159617d625a834a8b53149c2d445f3895203022f8c82d20561e222f2c4b10181178618089128bb30c0c2ec45df860224522ecc3010f11174e2c182b9049641222e8c5511075173e2a889708b97158c71b45c983461d1a2e3c551132917162a889968b87151c5b345b7866612dc4ff41978aa2065a211c579084603042db8b5b159a12c4254888316c60d34400847516a6423c25b832f06820bcc53d45c18d3a18ac75645bf827e17743ad8eac8b6f030421185b7095212c42a485ba8b7b12dc53845bb96aa21f45ae842b2122423c09f834d14ee0cbc17787fd096e16e623a8b4c8b6f15245644599852a0e4c099835c884715e40608599084516c62d885b38a9215444ce45b1a0e22da22ccc599095212c42d5854915e2220c5b1813f069a200423a8333096e2d4a2d5caeb10fa2d7409f834d0ffa11d419984b71699108e2118ac88b530bec47545798af22d1a2d3c543168915e62a48b40890b152457844238a922b32060c57f0182108c2428b370a862cd22b0c42d167611d417f87f8890b15fc06084230a9e167a211c5630a3603ac109859b096503062bf80c1166a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f841d98bdc8cf731641d98c5a84ab300460b8c4904aa313a076c0ed1895199625180b68c9304741708c228a5f314c638852f18d50ce619c86488cc7047c3308d26883f107c693400398ea31ec60f80031819015e18886230b5e015a330c3b9076a34b2322c3110c4616bc78e80270c8900a601485af0c460c4433080488cb312a41c346518ca2196408c8c0320f23012330c125023e337a32fc043008a0b62014c6410052047c66f80488cb32fb483c8bee8ca32f3408c8000805f317c60f8c57005e2fda327c13505b119365e68bd51d3e2f3a324c59908fd191e6418c7b0a5e315a322ccbb076e32da320c0270052000227acecd00f20b62225c2b71c8213d4225451d827a0ad428e463d8b060de227ac58309e613d231dc09f0c7302741ae463797822ea41cb8b628c6b09dc12a4633816a0b52318c3970241189e5c68ad5207a2e4a312c58f212d18862a189528c370b4c16a80411c0916662cc89b88c03104c30d425f8086097c00f80e28897112c2c342958c020b62113c2950726408c0ed822700e9185e20986168c370dfc06283c10ca6111a30bc37f0c2b0e5c1b844058a922cb2074c40501d1184e2a3854112d9183e2a48b0687cb2c241f2460d816e0caa304c9510a9225620e6c4111435029e7dc88bd039a2572025c0a70096202a303c41716f90a6614c860384ce09b46fb90588ab3180c7c88f5716390fce15b855885cf01941f940b585ce02d2302c44f01c9011e0238e8281c30ad4861406d80d201b2054c0a901c113062c484c08c0721bc3bd818f112908f611e82f08c03010c03a45fda0ae409408745f9a0460a542fc45fb80f64262113c03b006a089c11845f78b0617dc7fc45f983b6099c7a8902703b608c404681531b6d16b61c18a7c89eb13d42d645f7874e147a2fac2b7025204140ee876e87cb0f9457d45f39ff2413c00e8f628ab3156472045f183ba350a2f2c18b09a917861568a588bbf02a47904435856e10d472045dd833a3ea22ecc1a91f5117461c880e981d20b522e7c2d305b2036c7fc45c79ff2145416a45c58f3e1f1a2e1c5c312ea150c4bc45c38a8e1544555455f931e157a2e0c2d305aa16f604290c0832f0ae40cb45bb803e413a2dcc08f04d116de7fc85ad81be0b522d5c2af07e916a61bf8b848b4f151c4dd45a3815e038a2cfc18d1fe50cce09f83328b3b00842bfc01b03c91476830851c8af312942d690b48ac3006c692451d85e20ad408680ab05a9037e06f851c83cf099c0f382688abf3e9c593451d81a6008a200c343080207e2282c54d136d093e1279008850310a40648281088513ee15a8e4d086b1afc1694423886a3f8a19cc1a905420d72177c0ad01c508de1e78008829710b41774051829642440a583270672108c11b80508847108c19c8051095a268c2e9844f05a9079e01e81e68847014419c814b09f608de23d8423046e12b42824237894e12842b182370b2113ee14e8747089e027416c808f0d820764134856304a112167ce8343027243147a34423884629da0a5c4fb02950cb618287e285db0c1c18087ae82970ce4028851d0942148425384af0ac2149c23d84710abe0bb42428ae515ce279c57688f7065a10b4157814a890b17142ef85d913fe1214347903c85db2acc17689d88adb132c07e4561895a15842b2c44f1c991586282834500b9157e2d588668427158c10945318602281228ec3390a4e2454575805108f6167a192c33f1b820c947a4451b854e38da192c32518b913ee19c8051095a128427d851d03da141227dc33900a212842568b350aa615144cc81ed16cd12766e28488890f13242ca40eb81d6146a211c7fd05f22812200c53117690f8e06c8e4c87bb0d141b7c5690b250ce602884ad0afd041e083811f0287050c77483dd07c62f7a114c30505fe270a0a0c2c70281014e2c0858506dd0146029832700a1065e09582d68183132c7c0405180a22b8c5a080c100a6149c48685610962128c0fc82fb14dd01460288aeb0182014c0cb89e70a4e23dc2a18aef00ba0d0c17b8a5a832f014457580c100a6065c4c184a30939065e2008051832e0144060822900a60ce42a885430a4e108c48c81ea8847158c02e8343084215dc14f895f05ea25c219cca05060615b2114c0c10452065c02885270b52128c25883390a862d440f5888116c22d64064818d084638e2242c9ff14020e7c42243398ac607862658590832f030402885270b5207842a7848480a30304114805100a6128c24e8527090e065c258805d068613ec19c85f689f7244c17d8a74890f014c251849d09622d7443e89990b860ce60c68563090e164419c8640893b108415b829f00f609b41ca8f6903be04a41f6405184520304029849d0aca014428e82b7053e148425984c904ea10cc85985951f3a161c7138dd3216a0c8c13381d909f609742af40518a4e12940288fc90492146a028c0510a09159629389150aca12cc02984c91f3a0bec53b45658a4e24540298e430b3d127611480c100a6127428e843b0a09127611480c100a62cd42a98545133210ec5b344878ac6017419783510842183221dc5631816091c2c1853d0656427c2c844239c7a41521cfc18d20a908a6254839f00a603041148aea873f12a402980c104520304293847d1f7908a6282851d090e07b6123851a83c3153c4fd40c18182) (ReplayFast.packedGroup 6 0x398c812810a8873207c1c1880a808b01142184029887200a41da83b91bb910e66ed8c63076e3762217c4f108450c460a28bd1076a057c000831102b6338a211cf7b0846008a1fcccff1a020ed468143df87720edc6e4438b97e22fda188cceb076a33b2133c62508dd000e1fd800304ce12bc255847e84cf066c06a843880ff12b41c5402998ca0ecc6344003800611ec01484f505420fe2014c5990a4e00a42268002805f0c4430f861d0cb63a1c326802f07de0f7c1e340298006169c0018267095a1664292820908f60d1c0ed81dd03ae088c2b2807f085e17f42db84f7059211dc2128587075e0adc168824b00a2112c2d2802902322fc402445998b32000c2d3c44f05b1166600182670b32106c2d3859d094212b4224844f1c820b542c183d10811169e2b186c08b4b112c018802d05c2171434145998b32099c29484f11cb6159c85845998aca000a28ec2e10897349c330844a844f198c1134267800612b413389a2883f30b420f811d08973bf4604441b8aea18e2016c0310cc61a1c0164369806208443438c5b1ba20ecc62c426786d2099a076c68701d9099e16985851c1a0a6c886826686d307641b48407853a1d1c7aa808f013a09a42f1857686d30da42fc852886d30a6c0ec800306ba023c134844b04a1069e256842480070fec001415d879617ca02bc38d06d2007c27b815d0a7d000e0d380030d1e0d72016c3110c4616bc1138057004e00b20aec24b01c63902001c15d000604f416982b9034e0de629281a4834f0a840ae4003800605742f8822b06ba17cc27b81db0a4a069c0eb813305aa39042c283af04960de46a7853e86f3000c27b8379079e0f2c259415d87f61664203851d032e0574001874706ba0b4c70685730496106a28ec51d0b33101c347457f813a35ea28ec40702ba000c3a3835d0ae616f472082d51a76106e2c1853a880f000c0ae840705a60b647068583057204cc1ae87470ae6092c29d440783460d7421c87470ae6010406782019e5e101a0a1c2010a3d0046018801101da050c10688ed11b22484417891d0b7e1e2a0aec52902ba0b4c2c1800308360cdc28885388837057416982b9027a08042c1841b00050576193815c898731bc7868c76893716b4540402d805a0b846514407880e14ea0aec15d03461a3a1bac53f07963fe20aec15d000611fc29484d7211905761ae8d3b000610e4294804105a213c42c3815d1e4a159c029415d89e21afc1ba853e8007000c0ae868e8007000c0ae847f06ba15cc26b859088731a5c1ac415d8006149c0ae43c585a60ae40d2433985c2126a184c0411a09089e10a8e070612188c2d78027198a0ee4664415d8006057411382d884ef12dc727415d82ba0e1212acd97076a36620aec15d04aa390421c8e5b010a147413b42558006089e0998fa882bb1724001406d875e0de2001c3fb000500c626180308007000c0368227137101b62cc80038a520f1423f8db300da0f1416c807500360b4c2c18585027a000c12a406d878a05742e082d1078a0ce423f806d095206a4091857e82bb0f1423f84e302b915fe40e854f10090f164dc83c505b204cc0ae44319fbe0e321e2c3c50cbe14a41c3838d00420794218852f84a2335a1e2c3c5137110e672682b520c204b417843c58a5211f431d83c5211e068c34b43c583be076416880cf02660d740488f2b078910c60ef8e41056e033c09984351e56161c1ae843908623cf228ec11302e1143600f801b01c5131603a82d8878b0f142598f6907d9126e1848e070c3a300c6c78c18882b0adc1e243398bfa0ad430d406d87f60ce4036852886a7087410d82151b0103b661d8c3f076630e2036c0ed0672105423f849b000636ca018c5a518990046343810306a6015a001ce0d05a60ae412885110a260b6403a803b0086009400d813d0bfa11fc27f834705920e442c78051093e06a42548d4706ba027c262814300da00c4008841f0006040c10685a480631e2c1068030898b1a1c0818ea30c89126e16c8075003604f416985830b0a0ce412ace131ebd00c612a8c1718862f540188c2280db2ffc60a8c3b187a2f4c61a806d1881105607682d9026626e40aec29b06b903b60ae847f01da13121a9c11f1a4d03b6847834706721a540ae80ed0a22144c048847f05920d4c14d80850a3a027c2e0811309520ae416884150246014424f83d503ca009424d86890285126e2a1880281db11fc6d9849b0a1a03b4028450d8b82160c15c857f1ebd03b61a9847f01da0b5405a84a90246150440383d78a9e207a076c26103be094c24d835301220b44071861b003e02b41c680ed0a1a02ba076c47f09c212a424f83d701da1a1c1cd449b9cb6143c72680af01c105761c2815d04ef026c1ac415d80a20d1c1c283530d2e035c0678695025a0b4423e811509fe0ce4164809f05363cac7978f2503ca0bc4010838d07523d7c2c7849b0ba209dc2a1815d082e169a0aec52f0b4a26cc551815d05c2300a2d2cc4707663122297c6870a86252213bcdb90a5e130c34382770622188c744452f989a303460f8c750c6a32021cdc5410c4103b68438683073614bc076864702860ecc0198dbf0b4a31e234bc2d5016a04da320c3111afe19021f5c3eb04d11a5619c85288d1f138c23f468980ae1a1e10a84c389860ee41db8da08987130c6d4468397b6)) (q (ReplayFast.packedGroup 6 0x149c4dc40eb8a4614ac14a80ea8a57016437981db052e180a14ac6f30529148e2958523007615fc728847e8aff00ec29580030ad312942b6452b895600ea291c4af00750cc656d8b2306622a9a209c4130c0d00ee01d810f856e148a036c13d056a186c11182f08077000c01d806d0de6043c26480fc821f00ec2388473096501b601d805901d6268a01dc10f007614ac06780d901ae147c81382b9004611f41c3806c8acb1d6c6fc453f95762b640c688628a771264178452f868a164a188c4170826221201dc03b021f149c5c4403b8a46043c16882bb0a5e038c01d90990a46174c02c410f8a5e043c24f847e821f14bc23f852301720e4c29782bb056a043c15c8003040e0b647cf83af045a0e1c02884df09c20c42297c44f0a57149c1c980588623048c18883c70ee9148e813851f8a4e01621f7c12b07dd14767e48e21029e10dc71440bd817a13ce86580fc82bf057c841800089bf137407e40af815e008a25fcbbf0a9e2dfa24cc223027912568048e27049d11a624685908803383415a840088c715242a889bc88a311442a48551130111464bf854d15b910c65df854d136510be1988aa2883f2b64431901d157503ae2b1827501d5106e2b180ea88330cc455640578aa225ea00fc01f00ad103e207854d0aa22ca2207c9910a92262a204c0b316f1101e2a7855113090fbe05b8b1886b330b46b683b90931097e228825e86af15442a489b480230164251801106b20d5a1ecc47d08ee097a1ebc89f113a223476b8890803f007c2a487a6879f30946b183b51ac10f2e2348d0c824f0f2c09384be879735cc6bc83b518610a5629182948533161431e429583b60a62044c4f701120a52135c16f04d50f1e28e803084bb0974568406da04e160c2c2847509660f3c03643c58c5219a418b844715a50e6e16c82d301ae16142c1839a874f07740eb815d074e13dc82743a7849614fa1cdc15d08110e462a890bc851b0a342a583d686f3153c2a48a8486eb0adc7fc808906150d7e289853a86b315342a487a712fe269c4d789b3069a20f2008c011003d0d5e3d4883f130226a44da834d13610c2e2c18374852b0f2c29f41e5973a38ec5db405980b215342a585491341016620c854f0aa2269202bc7a9003f15342a8881e802315342a8889d177e2b745ce834d176d000e1fd8011003e3934001849500b1000e00f82b50006004402c86f300ae3f6c2944059803e016415a80031c9a04f40f283091e4a160411acff705e1079600f80111c9a137c09e401f8022166c00f40578b9e07640ef85c6805f105c542401f803e4064008401f803e1774008401f803e00bc7a280110006015c62a82d501b608ac0f28431013e06ec7fb90bb033a16c4092c44b0062005417087d5021715243e84057803e0aec15b82d104560ae40f2803d00ad01f62d48b9c80eb2e541bf8b7c80af00440ce804c805f12bc008401f8022177400882d30b0a0b6406d85cf00060a8470985290bee0e9c1bc401b87020e0c5b64011800611cc00840158cc6107a008c00308ea11c4008813d1c9a016415a80148023004400d801f0e8e3d54047851b19ae4034016c1b70bc5007e001852708e211d400f800308e211d429385c10576161429082a706ba0d5c092802f0469007e32f84310529006e0018471003611d40088529005a007c32f829503ae015c4dc402d83b617ea00fc003003614a4104847500220c9c84782a106ba0f1404e808f04460fb41c7802c8037000c23884750022006c251807d05aa0b4c082812b03be108c21784f307b2007c1ae809d00e901f600880030036042c0ef807d053609b2133cb970a922e5212eca8b171e222409f840e82871524551410b800614942c28e1300360ae415b85f70ace14ba00dc52508e211d42e085850b060aec847810b0036099a092c42100eb023c1f6402f8b1e146a012c39b0c11007e048809f07d900460018011027a393402c82b508ea11c400ac5a30c360bc4111850f1cb100460088025002a14a4001801b88c614442c840158022009400d800308c6119c2388475084a0d1c16482090a4a08ac0ed81dd04460e1c1c783571f3e0eac00f835f04ba038c15b83911a6a164402885690a5600540178049020e0fbc1e3865d0c3219441dc8125023e3372017c641005d006e001846308e211d416c8075003608fc2c84025800611d4008802502860c2c1ae85651cb611c4212838700a200c4225836905c223a419cc54911c50c2e14d80030a52396c2388475010a17042c285830a3e026c085835882870094001847108ea004421282090456076c111838706ba0d5c7cf8327005b15940018453068e0b2469a85d100a200c4225802d05c20c2c30e8e871cf637c42ea8c18804b000c00880250a520b4c2c1858508ea11c40cb82d90286101c1ae83571cc60ce2203c2d905a616141bcc475013639bc1acc3590673163c237402588e211d40cb82a106f10046001847508e214842938011056a038430d843703590046153800308ea106c293852106ba0d5c2b2801105b20b542c282b9004a0eac203859c804b3acc23740118a42000c293847506ba0814047841b08e200942c1801120a6168a012c12b080e1702008c3570aca0cbc1c38003068e0b242c28583056e0b4423785a30afe13241ea802500220142113c03108960b8411383388acb) (ReplayFast.packedGroup 6 0x146419280510706060451989ad15ae22440e985aa81f7149c07d4181872e16247118d310cda12d434681ef0b2103ee23a854901f5057620f82e281f703ec0ae8177870601420aec17702ba149423d8011171a2e7c5a38a27172e13a42a18ba1083e10bc56a415d88f603ec2a4815d070616ca07dc4750a9210c4292801101f62ea45e08437148503ee008847b086205dc2928181022a082416d8543084e13a402884b105960c345278a330c3a107c2148589072e388c21e8e8713ca34c433382b3097619cc07d845a859713a42a182cb09fa1a7c3378e2320762242165c1c7059a0b2c22386710bde10f45898bb311220efc0c68ad71ca6128c5d2443d88524112213cbb1084e2f243338e31083e12c456f889f207a128c5dc418188ea152400882090aa20e7c2318181086f13a421485891c460c3e336866f0d160c3a218c17708f614940f2854900222e7c5a38a27172e13a42a18ba1083e11d456a8b8d085f0abc1b384a317250c3e27e82cb0c1505de23d81770a3e11ec00885490a9e0ba45c48b71083e11d4292830f16ee16845c344279762388c5cf441f857a0d0c5fa440583a63f1a200c5430f310ff62a187f281570bc40559008830b00440c243f78d3619a422084470af63b520f7c55503dd0fce48d8383126905de2a4817687470e8c2e642d3856a0b4c30d83f19cb20bc21f7c38307022bca1efc08f04d90f762a1840487af0d0c7a5432b80423e3a18cc32b06310f162a888a6877f01ec03843ad89d23ec21d3c4170bc90e7e2a4855112d90e6e1238cd6845f390411782b70c190e4e2a181ea87230abc2f043758aa225921abc2e906ad0dbe2a8854f12c10d5e524854b14290d462a789ce8677004427a43318022396a0b8ce4102e10c961928b828657032419d43178a9e286a187c549061d0ba62a782e884ef0ab415788d280130f4400440758702014200dc01b00e909ae13b826a86130b1c7b342efa17e0e443d142e386860dba15cc34307fa2f1a14cc33f00b90a56514813f108d0a0e1978e98804f1a9401342778a9e1544455426b9166154c49141918022064212fc2f1025a3932077c3ad01dd070621e81c084970044184423f8ae608fa124c56308d214f2120d08d092e075211fc571014108f627890b0845f004412441959c160652116c4bf0a962df2113c5491205088e2a5854915e9022604488e28403159c23481d483bb132c84641db8a9a152445941d789d613b44a741258a922a4a075c0eb0249049e2a48934824b254c2a58922800b001416981d90b6d03ae2a782e2817b240c05bc54f11f102262a788d880db021410040118a4a004201dc4f1211a0fc40ea4011807612c4008405b812202f2008c01100b6004403682b71c1a075c72081dd01e2161c14a90270a4e11cc229803b000608241038051045608b42fa84750a2e39bc07582ef08de02dc19584b50b1e14dc044840e817b00541e387c2811306ac0488403003e049c01a818f09a20f2c34982fd023e195461583bf0482308a01ac35708610046036847108ea022400886f3056a00d40ee8223047a038a01ac13d002301b423884750a4e11cc01a81db0021024605c834f06b100d6036847508e2022409582071cde143412f800308e606ac0288527006a180c087822f013e08fc092403580da11d42388089025602441038e6f0a1a097c00184730356014401d82090592128c1d58151098a00d41258231013e00541e3835919ca089a044ce4d0726149c4dc82d903ba0e4c03684750076000c04484a302a23f741ba84370179028e2a487f480db01b4051805b890a394402d40a380da0adc8138527014626e212ec5431785028e0368e410bfe38341158051075e149c05f81c7056e409c01d8003096212a425184ad08fe3f4c1f9813309ee3c642c3858f084e103c05184430cda199c334868b0ce61a4412e838309fa13a4231425d84ba15345db889d175e0e7c5df425d935e26ac4db82771365028e05181e58a9205762a889a88147222c5ca8b8b173a269c0c682891a1501b601d84b100da028c0ae82b51c9a079423f812d0a75079615a847b09321252036c15d08ee11f4036415d8146000c29383dc814700ec05186f304d60a541cd40b99ba20f7c33d40a38076000c29383af00a20e9c0ed9027095a128c1c984a905560ae415d80b908fe02fc06b8135025a081c0ae830b004608c414c823305060dec0f280a307ca152458983f71da62caa051c52f0aaa014412e85490662028c22386670ce23adc321831706a2063443240a3911a2a4c56a818d01450cc65e08aa7172e18dc274858b1fd6048212ec32f0b2a12d42a4833107ae407434886690cfe111c31341e58a5e15540f28b2916022c745868b25082e18520f2c25d065e0f1431f86ad06a214fc18b862b0cd60794223856f082e2e5212ec595096a0fbc1e286910d5a107c18b862b0cd60794223856f082e09721f7c3ef0802106620b84d10d6215ba200c41915b90fbe2178ad8874f00ec25484ad073711fc1d3839a80b704f40ee86f3056e0d0c6eb805b0801065e123860c81d70adc01d80eb09461472075c2b70ede065c28680eb07dd02de25180b71e8d10ce71a8dae852b12b401d426b895200ea087c0030a5d02460468091034903ae21981948077043c075803b052a076c813839305720944135429581d6))) (q (q (ReplayFast.packedGroup 6 0x16242148f6107060c3a093c1611259029e028817f2122049c01d800508ea148405b80a307060ae411f828313b6150c2a781eb141e158c2588591014e12d4514829515290a0e2908f610a860acc33481eb13ea1a442b185910a9e12d450b901d0962212a11fc52101460ae41c18475039e0c0411f8b0f156e0df4157869f07ea19bc1d08fb5094a0f9211fc3830a420acc55e854f055e2bdc1fa84b1074105fe84881270076001423a80b7010e08fc141817f0a9e28341c982cb853e172a0bfc52101460ae41808b03156a13a42a782af15e60d9c2518afc824f014400280b70076148423a9091024e028c0bf82cb065a2312165c543070611d405183f70d220b2c49f85630a9e164448f84b50962407441842cb8a86148415989550ac6153c2c88925096a12c480e883682ff241415988fc824f028c461890d125224c42a784e9123a0ae447782af06ce128c49540f18a8624ca01dc00508ea02dc04380a30596424401d84050a9205fa01dc12701e2152417684071ec2150c3348691061a27e40f5908d0ace08f425a859305ca407401d84b1109d0c367b0866d0d160e0c0e7830109fa153c2be8af9050212c443a42ed96260c0451940f1824e1524078428393fa0c04571423f943a0c0457d41278146049c028854911a225047b085430cce256475b85672136107c2c98233050623d2093c0a3024d05fe59183011485058650f830115fd03c65138301160d02de23d80058146021c00280b701a30cec09e81d903be393415a847f01e20fa40b082d3035a14a40688eed02da05bc11f859082c33f8c287901a816f42440b08521010e001423f80a305da02dc0bf8185061a0c1c2a789e906de0ae44eb436f894612c44f7834d10850c368488161010e001423f80a305da02dc0bf829f0a8607ac2a785cb0f6105fe290830506021f8c0bf87f107060df434f866f088e3c2c7ba84a50fd502de29080a3016e230c3c0854f11820ae425888bb104e128c1a688c6816f028c14f8543061a0c0c48385cb016d0c363cc85cb067906f62a788c082c3028c0b0827c830b27ac18387b282c30014051800d02c206f42a48184837b028c0068161037a00342a48a270f7e279417484a3096228ec1a6884e837b0c140e78549101620043f08383037a012c0e2c4b10519058620281610a9223420b0c30d0a9224d41f988f5018e111c07586710962128c2f78839128e062c09f8160800b021c05181c5056a3934002802106de0ad4238852107150dbe0e280dd010e0ad40028e4d0146158429441c5814642440e2836f073e0c1c1ee439f8a9e12b43d8436f860a0c041e2434380f602820e2c1c50a9e12b446041c5838a0c0c2a784ad11f10716256833c830b20641828a42800f26e40038058814f07141e681d50a51021e0538185010d0b5e1cb825f841e3d820c2c2b5030a097a043c0a321220b5c053839f0a4211d4213842f0602150c0f5856300ba16441a184cb010e0dba217d09105ae029c1cf852108ea01442a88987131a0acc4c4442780a20bbe2a882ee873f028c1cf8352880f282c1808af0873f103c180839e87f323ec1c188f6865b0acc46642ef915e22d415988ac85af11ec053412b856a036c09582d7010a06ee72c900881b70ad409e8e4d01b603447929008814f0cb405180a708fe0ad42e082b5027a39342ce80db0a2a3c940dd8234814f029c1fc8427080e0c1c25682ee880f42442568406884f148405184270aa209ac45488ad0efe22d41c184e909fa12c434f88250cde401a213c0a3095a09aa202c54912990fe684880a306a6103c183801e865b424419683bf8aa20efa1eec54f095a27a21e2c54f095a1f921dfc3bf060e0c043ce43bf8f4225721b6ce1506da3a62196c0a3078a15447e588a285db0bb4196830706021ee2196c9f1060a1fb2176c79311920c0c48042cd85da0cb44f340a7838e04f484880a3014e0b341818307215104ae095838b840602aa1a9c5490aa222da19ec54f0f150c362a4879a85b70b6c18643259aa60854610430d86a611ac61942db842e083410d8c44859b10143bf81cf0f390b2e0518528858312a428f428f8582406a11cc3f90715043627c8e270219028e84880a282a3132c6e040fb8b1218c2051c0fb0a4e028c00883dd0606293a07dc52701f60a3c051c527002205442398471014608e42a482cd05b60b2c58d854f064a103c20f84b1157e0d3418642cb860628ec174839f083e12c44f2902b061908e600880a30a4e128c2a4854f0649028e238847300a2149c07d8239014603ec00885491032202c21c88151e16007c1468671083e12c42f787e100961adc3be423989460a320c0c54f070628320a8c54903020144292852700220b2c1df8151094e0acc16d41518022149c0288525075e060416583bf067a0044166839701f6153c192842713f20e7c51d818f083e12c44f281ab02a208e4186442789d20c0c2078b1b083e0d9c1578abe877f28cc1818b12867b03ec6d1432595f20c0c50d430d909e0c0c43a418181f601442928527061a15241c1882103022042186c5490a4e03ec40580fb0a4e0b8e256828c85b72c1c1818a26859b290c1818b2285972cac1818a4c857b152452642b38706060207dc47d01f507be15e833d214626fa0f2c1d3050103ee293847501f6424c07d847b002214940f2854908c6) (ReplayFast.packedGroup 6 0x84c13c81af096211ec00d84a500fa12dc09c8589072e34c41bf810302360c0457a4139929e04e4522412782be05141d9810d82b2043469b4121882e3a3a086c159196233a207dc90511f6185447e40ed81f63352053c0a701d903ee26183b707723792043c00f021a0014093909104f2148423d8475047e06bc04383af02420a7c00d8429042603ec0cb819f058614fc18082af164a21bc5938589019213b40d9419f833e29141cb8d63042e08446aa8d511ab5067e1808b2510de2aec1cb82af1ac6085c14041978ac635ec2c88403096a3a3c12d40fb8852240c46588351e12100c6bd85770aaa03ea090c00f021a021c002827908f6006c23a81af085208fc290812f0136023c04e8d7b0aee15540cb80fb060229140f58589072e13b409082ab05e235ac6a8826481f7232c4798951129e0abc0eb80fa832f2c944f98abb164e16241cb820e824f003c002812702c3424423a827882730c04592412b81d6088c1808356824f003c00290910a5204ac09381d509e2159c1208337212e164a095c00503ba049e11b8541004a293c1808b2680fb250c58a83011469006e0cf892e801f149c00784732122006c007847504ad006e848800f08e211d400284b1024e086c1ce85591b9e014425184170256135471e8e3a801f149c007847d0271003e007800502c2006c5df8baf16d22e1403e8b9d1c4619b432b85251be62f1200dc01b02c2003c5ba8005045a149400280510826152c2528b8116de2de425b8e8e80370584007810d000a006c5df8baf16d2292444e8b85173a104478490931651006e0b0800f084a001484880510a4a0ebc5ba8413032e2eec5ca801b0c29065e1c3825b072e378c08d854b0446221c7848b6e801f04e423e84b1000a424409c811504120584292800f177e2ebc5ce8b69178a2ca40cb84a3176d003e0028051001e2e9c5868b8b145a223c20b818d0192135434886690886128c7ca400f800a043413e8a3d112a2e545dd80c9085216241cb84430cda199c3468eb70ce6130475a845b177a12d420f85910b2a2b642aa832f06da003a13ec41704b6150413e8b9b11362c9c78481ea84fb107c13e425b9732096c592427d894609f474784b711262c547848a3484fb222c569825d858a2e4212dc8991e1229120b0c47b0273001484881610271095e0028139873a152c09c41618952369c0e59091035600141ce81610ab21494212805110360ebc20983971aed072e256847e821b04340e5824fa122001423e82788437202458083031441083e15784ed0241072e160810c830b032471d410d80a206148488005021a084a0cfca2106022c02086c24f033e04340c29091039611d423d800503c608dc0d789f3041e28842908285075e29142c48397043615cc2c884cb096a34c4251811a8437362c10d820d18b636640468d6b1996096c6d841cb860211d423d800503c608dc0d7898b160214840e583af164a16241cb82571b16026c2ba80971aaa364461d84cf077234c212bc211043a360c61d8d6b011a361c12b8cbc849f043423d8185033e424423a8005046e06bc4978521129e16241cb824f0ae6164425a84cb1a62128c081424f9166151c13585cb12a108fe48a853115d508de7b28a48842728f47ea8b1c841f3eac4b3419f800a42440c2819e835f28b458683011275067e2b5840f03b615347254185821a4244002852708f611d42928051030a2efc5d78b29173a2f140cb8bb70946147a0cbc4b71c7e3ad45c286770d264074258889c830b149c0028525006a14140cb818502fd065e2a689aa830b014420b839706e20dfc74784b7030a153425189a0830b15344d7417f8a9a269a095cfcd146904360029091025604320b0ca2d161a0c0c4074139900628541818af4825700142938278824f28f458e8303102d0436207801f0606259c2a68a4881ff13c46fe835e81630c94106821b1845029e1068030814713dc11b8196810f3fa415c406b830e01aa01dc50b0a26093a002c005093e001423b847308fa028c01d852101c202c404380a701fe049c1c185430882120c109866d03d61a2c086412789060b32086c30506020df43f840ff88fa11cc05184770a42038407f83be810f028c002847d08e611dc01d852101c202c40438483024d03fe290847308fa0d0407f810d035d049e4b183050aa21e92070c2b5025639341c581d9027902c6002803b0a4211dc239847d014601442a182ef04264244200855b120d029e215842914520c144064087830a0c1418087e68077001405185290076393425582b508ee11f4070861b016241d4178403b800a028c23e909104f90086010803b060a0c043f5403b93de0c1c3db40218f2223fc18188c6800b021c05180050076393409e81390042393409e813909f60ad409682f1014e1524093825c8273148405b41278a260e8a010c0870076001409e84fb0042393406b80cf017e0f8c72882b5014611d409682f1014e03bc093854902723fac22186690d220f2428981d50b220cd418a4139911a2e345c9818d0272067c56a4127814604f405380030a92150c1e481d5165902de09680a7856a0fc201dc005010e028c05b803b0a4211d405385c9024e05840bf8a0306022ba20bfc38302fe28ac51f8f61072e1624107417f87060c0458f8b0b06fa3e1c7b04161929624e4464891309d2)) (q (ReplayFast.packedGroup 6 0x34ac6b8811d0fa507d66f183971c4619b433486570d220f0434384d1129503ee002852100a2000c2c885731b9a0d3c6b8809501fa0adc7208257026605b40d540138a4233342b580111bc600141028da5002637a42c785731bb60d246e6401387fe09fc280855d0d4e3a9c76183a5002607ec17d81f4807700ec07d427380221484265848b1e1e123c028829f0006163c2b88f47221a09a42dc808d06d2024405e426f8a9e12c453f426785ea001454f42658fba099c137827304ca1f7a139c52702f205643eb800505f61f02137c7db0a9e1f72133c5490fc109962a187dc84b70dfc028425788e613842718fbb01210916002836484470b6c0bcc17902e609140b9802d09621dcc84884a3095a1e0c3c8878d055a05cc0168327211e1e14197813f063105ce0bc84b102e505e619e879482e705cc290879700a2000c3c3817304461e343b9879502f21e4c23982b30f1d05e63ca854305661e643c782750ac61e442c8842b096a05e2111c0050f2a088c3c1800300a211c4290878f0f2e0e5c253820502220ebc0d588331a1e0b846ad4233800600b2111c549010d077e23d8521001d02fe02888fb12060acc4824087800a23a404388d1017e0be423d879a828308dc29440d9810e08fc46840bf817e0364484825b0c4225644a08935010e234441c80c91c72199c33980510282159c4ab82b312a505064a080510b223d2425a8eb50282255a06cc08711a20d1c11f40bf88ea028e3cd8005044623a2043c00511d2000c484825704b6021c47a82b71c82254c0518352810f077c05f80d9010e24d2075c59f06fe3b2a043c051010e2534001890904b620e40c689530706111c07586710bde128c729894683bf000c4848051000a23a416c82d508f624d4075895307060d4c01281df09460c2c4a382330aca3c2a12dc4b101d5095e17e879a810f11f4043424f800a2a22122c0051fe108a6002822884830014712423f800a3dfa11ec00511a9013e0278662845b047c32440878f36021c48482fd0459021e043847d0f3508d60618490810f021c116c00511d1021e17c808684470bf417c8909010f000c468407980f2021a10bc223148608b429388c92122273410b8223148608b42908a3f0a4e23245019091139a28f42c582350a9e12b4509421788ea085a11bc5670aae14ba116c22d1eb108d60b7838305ae28aa116c5270425088e2a48a3c842f0bfc0164213842600144708fb71191084e002906914ca0c044e64149858e0522107c20f042627740028216842700444788003000a084a10dc0791d9a1daa10bca5505ea2ae2109cab905f62952107c20f0a4e084a107c005041d084e56d854915b1083e478800313ba0bdc52a41d791aa3fc40eb82ff138100b63dd8549005a42820ffcbf908aa2f8a0f7ce391d620dfc07740b58b2a02d42c341e9817204b4048844b03cf001479641e1a10222e445281d311c5075e1838ff083ab163c19441bb91d200444ea41b9800a297c18388da8367001411488d6805f104401741af800a29741818307138a004446c419f8a921f520adc3830fa102b67068e411c4202b40ad406f92b627147cf806e832f152454c4191955e1524554418f800a2294182895a82f7031406189c682570014095411982322fca09cc1390fa905e629a8fb4805b1efc00287ab005a05e42938780805b1eec016829d1dc900b63dd851b0aa21e747aa8cd700f600b4136406d85d601b2051c43501460092095c8d5025501fe03f8f7282df099c293816f000a2a2a0b7c92d02f605bc0018afe82f70bdc50f416f800a2a2c17a82fb143e00444964161864609420adc0e501c60104706407382b601ca021c04308ea3a82057c5670aae164c057834482bf105c6f341598ac6146a0a2c1410a5103d600287cb0f1e03d417d80030fd104e63df82f50fe903d607a82f705fe1ed207ac8c505f21e3a039c36307c203d42da807280bf0a8402f400d83de0032077c13901de27fa09ccb4d0272243c2938272807b091c14e826f072a079c325832b007a06e40bd839b1d15050680f9067047904e600282f714e103be0028011121e000c57282fb14e102be2788e4d048a0e8c09e8041015d02de05b80ee82571eac3c082fb0f5903be5948903050e262a070c099012e15da06fc903031e252206ec1470a5d036e0a083a881a70c8467b40d185c23562043c08d053e09b203ecf6707a100ee1fc890280470ec407e401b803a005c0f440058036001415a803b1fb6021c03e804101a2076401184230a1e0a3a068c005002200ec00d82b500fa021c02080851e4a3cac11a403b803600140c8801b000a004403e847308e200ec068801b000a0ad41788461051e0044043859d041500ee002801b002201f42388d6b00760b4c09e816f1aba09a201dc00500223f44043401b8036001415a803b00fa035c067847d025a0bc40ff851301de078205bc0b7050a391a05bc8b30512254a01dc005002200ec06e80db09560342055c103088900ee002801b056a00ec03e80ab016e1584287847f0b0e12f470440b78036001415a80ab03fe158406f4087827a001203ece4d0009006e002800f0022393405b813c801f0ad400880e11c9a034c0dd813c800b0014007824e800b006c007800502c1006e00d8087001e00148488521046e12c4095401b810e003c002909100a2) (ReplayFast.packedGroup 6 0xd3446f400f8006148400780170076010c763847b026a0344720808b01f9010e007864f0676003a01dc011056a0bc4098821a802f00441018205044200643b5813500c1003e2908011001e080c10281b50279003e0028003002e11d401d800f0ae6095c2c88e411c1a0a7c22e824a807713cc7378e40801f010c2588003002e129400784031af60f5423a84af070e148402880110076016c870806d05b60b4409180fb019a0bec024406d870e02ac0bc403b8022023c01d8ccd08f2438201dc369078e05e408381ae802f010c257806d09620e1c00784030a42014400183af08fe00ec00b8e4304ae041404880f5010901b625580438a420044036804300fe081403a407f83be02b203ac06d00fe000c12b844d001e100c6bd806d00ea004406882db01e224ba021c06d00fe1484001801108e611c405680d1040a095c16d804280db148405382b721c2029c2908e0d1aa20f5c7208075001e100c0288003002201b42ff83c701be038423d801711b5037e008847d094e06e43e440a780ea003c201852100a2000c00880a7000a081412b810509e6016c26f80de820b003c201805100221484002820506d211ec01d88db012203d609783c681bf001427981ab00b501b6239847108ea01b2053c0750a42000c00883af0a2e119c1d5845f08e611c423a90030a1a06ac09181730fce0bec3e440758a4201440018011087e01d41d78e010a2e333423383ab08be43842398475200616442868f0f056e06ac12b8563024605cc07d80cd05f6056a03ac43f0a42000c008807500fe02b412b80d1040a0b6c053847d08e604441ec84df024605e2068c00f0806000c03f80ad04ae35ec1c38011008a348405fc15307d502b615a81051a421daa021cf29070e004423a8043000a02b2053c43f00ea0e1c794807f0006004400280a708ea010c056c4f3032605e2053c43f070e029c2518fd2814f00141a24075801e100c2908051000600440028205006201d423a8017010a0f1c16e812d005239041a2401788fa11d40088521001e100c0288005040a000c00b407580ea0044290800f080601440028205087e01b42398111078e021418380f50fa60acc3e840858022238c47282b311b9005600280111c1a029c2798179002a137c0d5407580221484007840300a20014102843f000600ec036800508e604441e38a6714d20acc530406d80221484007840300a200141028003035611fc1ac883306d215cc2c990b3068a0adc117829f015900ee0088521001e100c0288005040a000c23a847d0026005e1b480a70ae6164c2c88017068a098415b852d1c81005e00880850b3a132c0898171068a035c168820b00da124c7104013817e23f2007c005001e11d400985710b2600ec00b812d0c6500ee04c8012802f004c2b8800f08f611d42c883b10006027400b80110a42081426d8ccd096a15d402880df007607ec0668049893601d41bf8a8c80770344081803b00920d3c6cb82e11a39034606880cd819a316410a8d96819b084406640d185f603441f78211043a2c9458683971891037e00780130ae2164423a84a30761034602782e1180a0ed468f404f84aa3112024c0d10795005e2518386801f004c2b885910b261484001800f002e01fc1a2400f80220ad4007845d08ca06b200bc013002202642b88591013a136c2908ccd00a2081486580170092111417f804f045a0f2a027c0510006004406f883307060e0425784b1123901260088099000614842ba805102e60124027816d07060bec3f3416d85f61fba027c2fb0fe207c47484017802615c42c884db096a014400b87d10f9e012423f87c9099213441c18fcf0f9901262b8859108e212841d840178ae2164486580110132000c04e80510246005c2228383089e06e200bca67060e238a009c52100a2000c008804902da33340028205002e432c0f484c708e207cc1e38013009e00540dc8c6d03560dfc258849a802714840b68ccd00a2012400280172196004410281f3078e07a42388003002507ce00b833a83d3005c19d8051009214840b68ccd000a005c8658011040a000c1e380e1094e137400a80138f921f443e183830025038623f84af035600546998358802f00442908051009205b46668005040a12d408a847b08ea11f407081e903e6044c00e80170b7507ce01880050ad60f1c22581fb0d0e0da463a8c1f0ae63a7c64185d707fe09fc28090c683d3038423e847508f600442908051009205b46668005040a12d466883c703f60da42b9859303e605c2070c04902da022e09a847d08ea1484666801105b2038401b808b0996158c25182728153367c6ca8d19015235020b6c0050b2215cc024852100a2000c008820504ca0adc72090e102da04d409981e9006105b6737833b00b605b427181aa84cb1654001834481f70ff43f740498006012403f800501f901fe15b8e0d0cbe0dac03f404989ae12d41bd80030022001413e8e6b219603ec22683871e5211fc25884c90086390402482650fce1ddc3f5813f152909f626b827988f611d40fa42578ae614ba0fdc8db11c2237474788e483eb44441c340fb800a135c25a80111cd6432c22683871e5211fc25884c900863904024817904ca0bec3e487cf0eea0ccc3e640138a4201440088005040a03ec25a8ccd0026378c229839703ea11f408884dd1b56)))) (q (q (q (ReplayFast.packedGroup 6 0x148419c80a2802f0144024852700a6022c25680168093014c2748049002e11dc0278045000a09dc470847111ba153c1b3806e80a7005c022800511c6149c02984ad1501005e027805509fe0124022800500a2005c239807f11a6236c46e80611b5e10a4333903709d2238a03fc52700fe11cc002854914ae2a645468589072e36bc21486670ce6116c08f811d0c024084017ca8109462a7a00bc051022a01540ab80e5009e012400280170a4e42ac061818b005e128c04c83a70d2215242f48a571ca62a7a04cca5915260d34550402f805e10941c38d0100a6126a00bc04f00aa055c022800511c2026400b404f80920c0c08a8005064e08f4293804e8133128c044408b800a0de203fc473000a2ab454e847705662a4a037c8d90946237a02ac045000a015404888290b360114002818f0aa2238a02ac0050a4e015442d854910bd0156293804906060014112804f80fe29b2024c045000a22e429390a703750116104809107f60c14104804505fe00141a884b11389011617f8305022a0014420808b008a048c1148055022211c4239804f042e062c5f3404585fe06cc045811505fe0c14002805500de085c0248471009e011404e89d5082e2fda022c115000a0bfc048808b060a0154037804908e2013c2908205008a2fac14e821117dd012602a811505fe0c1404880050222272405380990a420a7410289d1075e01241cb811880df210408a847308ee137408889c9138e013c6d781ff0cda195c65683bc808b015417f8005060a21040458115015211cc23b84dd09ca04444e489c7009e36bc5f581ff0ce208345f985ef17d20cdc035806f008a0fb2054c0550116001417f8115014e11c40278beb041a078c5f440a780aa045417f8305000a04444e480990a4227440f081e3072e0ebc61d4099860a085c17f8005013a134c4ea4091800a04540eb408b822a1812042c007029101d614e85b90e8d01ce30981ea80db13242bc903880c316242c688e480a7152c2a78aac809f42940bd8855018e210201bc26d006e05f2026ca910a9e12b45414043949a15245224041944e1524510403b946600ce2a48a2c804f0bdc0434023819212c4414885d10ae005442983970706097a00ac9cf0192216a007c4cb1f39001e0028007004e138c0198023002a0104003847d00223b34001804308e60444253800f0a1a168c0718f290a5201441d4850b2052016a019c023002a0b440038003093e003c00882a904c212ac30684d701f90056003847d0022008c7668003008611cc2538e0d095200cc04f83450b2609342558051070e0052019c0070952000c70684df08fa00440118ecd008611cc08884a705b601b2013c4ab000d008e16c800708fa11cc08880031c82137c7638123001e12a414640078022018408a8475000602140118187004e001c04681350262390401980430076025c12982d905aa01440488099009a076415d814d04a20d1429780fd0996128c1268127062202a4027834f042220aa027cd2319f6333c17085da80770184003813505b201840088007026a0dda019c03b04421daa003c00500c2003c048800709462e22003c061000e00a623a84ca800f01840018043004e008c23a847b001e00442c8824d0052035c13282b70a52014404881290a16009470682b7019e035c0088033082a06dc0ec800680673da40a7860d1e7a098c066804f042208746258bd5189e00cc60b404f819a013c10a8f3517b2306c6308033806601ca026c47b015e0e1a014c0031c8203f2013c023030e018423a8e5118aa0354026808a804701840118e510006390c23a8568804701440428061000611d40078011015602b401182d90266009c1268359013e024c1368074804f00140118e0d021d008e05680ab00c2000c002804308ea045400780110a52024427f8029025a035c09980cf05a2008c7f180530b2209341ac83cb084a027c04983e707b60f3c33283131c4205d412980a7043a009c09d8cb2814f304c6148c2f0bbe30aa029c59703aa014a011c061000611d400783450b2609341ac84250946008a03ac3cf0a9202da014c00f00220184294800500063904014807501f900a60308003000a010c0088345014e04bc04d809d089602e401880290692079a056c0ab00c2000c0028043010a11d423d81150022025404681350262025c72082d901320d14297856d049a02441bb81d904a2128c0748127062202a46b88d670422040a055c00500c2000c23a847b015604d472081f501f902ae055806100060014021847508f602b405883871a42128c15b856c815b001405640af88f600440228d2101220adc05f40ad80c2003c0088091004902ae0308003000a04cc72080fd04f20182053c5110a5d0216002808500c2003c4dc8091801e004429484750ace0512042c00f000600440428529165202bc14840858006003c0088529015e0214043408b826e01d42c285830169021617d82a480eb0b5409b82bb0195013662a82bb01aa390c04a808d009901860028003001e0044030807502f2089c00882fd067101d6007800500060044030807505fe0c1c03fc54914cd01d600280030022003c03080750a921fba03ac2fb02150186043806105fe0c1c53640618faa0bec3fa40498092084410a8c048093300410e8d148087004406e83311c19005e41488d311b6) (ReplayFast.packedGroup 6 0x14c037847100ca018c03f87430e7e12dc2168dc70316002203fc007001a0124029806f08e201f4032806900c601fc3b0842d093a062423d86dc80ff019403480630d6606342f3849d1d6e10b435d8733001e0bd4394407d80ca01a403187190e1e085c38b818d085a1272037c053000e0124000800d00ca01a4031806f0e321c3c3708217010210ac0c6849c80df001c024806f00fa01fc0038f93015101f6002806f00a60124006847500fa3e4c033874080fb1d640b7873d013219f4359406f80a60124000800d00ca01a437386ef0dd6184404586850d9218bc35d86e500c211d40074053894e019403480530bce38c475b806f0c22122421684730ead01be0038049000200343a087190d761cd417a81f90e55014e00380530002003403280630dce1c3c3b3873c80a7001c000806500c611f4037816300a6062436b406f800e005c364406785ea1caa024c06700920034003870d0e1e128c03e87130e16152c38e82fb0a4e1bda033c00d00ca018c033806f05f2020c36984a10e7a1d9c06485eb0cd638e423a873e81070bd4037c049093e01bc107807d0e5901be250804900de019c00684a300fa1c843928727019203ac39140678092000437280670dc601f66eb848f1f39019e006800105ea1b9a030c2f50dc50126000804900ce001c37082f500c1019e250806700ca018c003849f042e30740b740678092019403386b30bce3adc18d832f00f90206003871480fb1acc2f78699066a1652024c48100020034032806300921b9c003870f0d7618b42f68767046a1cf4004c47b0da5000600684ab095e001400384a500120004038807d08ea12c404080830e0e154c3a8408380ca01a405380830aa61c147d0870281070bd4392408180ca01a43b1816f0e963e843a9407d8d9a12c42a986d480e3001c00b400980021c042a88744800301a4031806700ee1294000800900e2331c17385950b220554069801d0176446c12840718012129403b807d04b212c4038859480fb002400084a51f0a1642004c4a5000201dc258800907aa0f44265800501090026034806300ce331c173815519ee387400e858704a214cc002852e800312c403b806300d200240338cc70486091c17381610002129423a8fd280131294004824707a90026252807704b201c400483d480e3034c03e4001894a01dc00083d500fa091c004832104b100260388395160a1b1c6e98009052e0caa000c07700c6020400084a500d2019c66382e70646091c173806900c63f4c2ca81691972020c36a85450dbd020e0348063022e11946524081810201dc0b582e68103129403b80810106018c03383d507a2402c0388395048e13dc5888f45012e09645eb9011198239d46504091802e00b2006c00d09560034001847d0122028c01686e1018a127c3848718814711cc23e84a90146127c05586c91f261b6a055c06500c6031c38481ef0dde19c42f787668147019403186e90daa1d3c21987668123003423e8477000601fe00b86d680a70194031876702ca0314016400d80a602440018065014602ac03f80ad002e1b5c23886d900a210b425b8ee10d021a1433b862f1c9e1aec26c86d10a4a003436582f70d9d02b603280690e2a11c438b8711085a12dc77086810cee393c26c852102be1c7203fc70900fe00b406286e1015a12c438940ad80d201947bc837f0e2101fe03480650c221a043358f790e123db406486c9096201fa055c0a30153005c36d40a388ea11ec05187190ebe1d243ac8429064e1cd435d862b0cd63ed43b240a388f611d4053847508f60264342862f0d760c9c05140a781321a0433587170e221c542168fb50e35028e04c86810cd61cc4397842b1f6a1cda04cc06500d218446fa87568123014c3b180910ec210b403280690006122410b86850c5e1aec193820e8123000c2388475042e05bc36e808b818e1c2203fc25b0da9014e0038053094a1b8403f86ff2122128c385871301160c9c386408b80ca018c03382b1063a18b42f6854b02c6087c38e407f800e154c251871280df001438f4061800a1b8a029c4a500a6424425186e30dd20be436481c30a961bd2029c4a100ca018c030816500a617aa030c0c301921b5c25181c30e9a152c3ae40538cd6019403181650bce3adc35d8053000e005c19386d080a711d419387311c721cca024c741093e1d0a022c27500ba07b41a24017802e149c0224017802e0be417e804f002e0be40298a49062e005c17c8053064e279402484b1109e018451984710946289c1a68a3a80c30124266811508a6072a029c01705f201142928549148a01242668005022a014420b805308fe0ebc0888a2d01e60e5c0d38d2c80a7005c17c8549064e277c022804908e228841128849069a0d5c2518a34808b005c17c804500a6232c00b82f9008a06f400b82f90122150c0ac81ea80a7011400b82f91196011408a85490145012600b82f9008a04540248053119a148405180558a92232a029c01705f2085c23980450092231423b88c3085201442c680f3072e116c33a86691b5e12ac413404f93f215244f940498092005c17c84a9042d012600b82f9042e11dc024852700a211cc0278a49145a288430b8a14809f005c17c852705d1012600b82f90a4a291429382bc802f005c00280490a4e14940c84049822a011400b800511ca)) (q (ReplayFast.packedGroup 6 0x4403ec009128501ee20480b30aa2267a03cc009010d01ce02b821680df01f403c807300de149c5ce4073800e11f4039406f82fe01ec569800700de0104510856b001224bc292815d1ee101ee03c847500f501f6004892e80f705bc028807900de01045c584170a962dbc258888b031a1354348867f207a128c5c84079800e01ce00b880880df152c2a4806f16de12c4445406f88ea0c9c0b780510a92105c2a58ad317162dbc251825c8027001c009805100de002400b81790a9211d4043893f0a420acc4aa406f800e005c2a485270a4a2f2441182b308ea2eca009c013000e07ac8488a910a922e842938b208027001c0f58549000a004c7ad829280d312dc090805080c70704103406180c2001c00b81a30a4e0a32030c1a3000e014e004801702f100560c18014809f121c80983211b09011e004893d0a4e2ec42a48baa80832c0430780090a4e23ea000c001008d00f60008e76802b0004746400f81920d8416740098012001c01e801505f6013c1048005001e012400a82ff0012001c0168205081a0cfc07f801505fe0024003802d081a00f4039400f802a0bfc004800f009a0184029800f008200f4002833f0412036c20e852880c3014c01e800900e6005417f800900a600b4206800e80af01443aa81cc80a7000c007c007001d013623a823280830824024400f807a00240078014807b001c00a82ff05f60024016803d13e6148423a805108f627d403489ec807b005417f8009038600b2011c181021100560288005002a0024003801713aa00b4290847b08ea018200ac009000a001c85340098412012417b830506020b24002801514ce1f4419f847508f6002452b8a99151a0abc252885b05021034840401580a20bdc1808209000a005411e847b08ea091453082b300c61544534823712dd00560e7805104120bdc1828005002a070c011854f095a1f1a011c00500920cfc3e082af0f920e0c1fa85dd0ee9005617b8005002a15242068056802b0bdc1828005033d0026029800508ea11ec23e8009002a2a8c10b816f14ea2a5c0e783831ec209bc33688590d16010200ac0050046014485784b7007a01345468aad082e38fc2688a810d2219a425880151c75013609281cf0a920e0c7b0854f0cda2a14258868b10be010627e857d050100f685389d4804700142908041096e008c4e389d1138638ac4e7402380a2001429080410412008c5478a8d09d20d9c1578a530aa2150c4b9803d0099008e0028521008212dc104806f155216241cb8eb51a6219d41bf849b0cd2008c71d406f800a0e0c7b0866d0cd21544345869120aa0df40c3874712ed01060778a991536272454381cf070613a42158d9b09f9002623e847b08ea014c10482f70082148400480ef145a28bc50e83830a8613a42c5842b1b3a07ac15889db007a0dd2004c52105ee085c028858d096e10b417b806f00f229140f883970012393c1e186790d1a07f4283855509ce13b429c81ea80f3163417b83831a620e5c2a885c912d101be5108a2304763f94727404185ee11ec020847505ee11f410b80510076014c104852900de29242a181dd03d501be2c684b7085a105c2a48e3f09a22854349867708b20b7c024833f13be0bcc258884880a701bc17b8021146a000c029406f80a600140378a9e80a700140298a630602001c4e5405385f60bdc00389ee8043001c0108053000a272a029c007004201bc4f780791fd90086010847500a200840298527000a001c03d806f126e11ec159824e8043001c029806f004101ee03e8007146e01bc58b807906022512037c06f1f52014a037c1a900a6149c03e800700de078c03d8205012a026c16d8551116101f6290805280f706c40a840798a4e014a037c05300de00de003852700f20a7c210834300f600da03cc29f000e023c21085cb095a09b41958f73020101be03e806f0906014a03ac54f124101be037807d018201d203bc08d006d01be0408471096611d4029852700f20a7c03b80a1033a01ba040c08100ea01f2040c09d013e0d6c03e407f88fa11d426585710b2101f6029807d0ae216441d8847500dd01f6029807d03da35ec002825680fb014c009c5210a4e004c028407580a60a742ec859b0e8e01d4259809d089235ec886406f80a6001c010c5270041019e23e805300cb01c44094053800e014c2a48a3b000a3f12029c0070a9228ec58d909115420bdc0038a3b21222a84156805100ca2e4c1c180870a4a2ee4274858b00a611d47f58d9c80a7001c02940658a92001c23d8053802e2052024c007002e00142c981470092395c028857300ba004c7aa835503c602540d182228027001c00b812b08f611d400940498b2615542ca84b5000e005c002908f025611f4109805100920364012814103b50126002804900a5004e032801303d6019c17d89ed13e627d4034c2b313d5019e2a188ca80270bdc17a801280cb0014030806311c6150c4734063800a0c047b58a6a80c3001c4e489cf138e0acc4e8405380a608fc4ea4053883215241458a6680930bdc007c2fb009d00362468166801312dc6fa842d0b120e5c22b4001800200340348049000e014c037847100121b9c37786f10dc21bb46fa86850c5e1aec372800f00c10026037847100a6001c024800d00fa00243b187410d66179c75b86bb0e6a003c0334009801a) (ReplayFast.packedGroup 6 0xc00c801d01cd000601580450016007c0098003064e00340008007000a005c1c8800f08ea1ea440f880b02ee074c1fa400f803e003400183270016004c00789a90aa201ba007c001000a0e44007898115ae079456e400fa15a00040648009010e14940028281085238e433686670cde1a3475b8673001e26ec3b68aad178a07440e4858d1fb200dc22d84ef01f20b8416f80f7007a142413d8e98801f074c4de83ad12f5002e00f800d00160f6c03080248017007c00680012122003c0088061150a002c013400f8076007c000800d064e42441c88029002638ec0078671038e17bc00480871f1a01ac005403b8052007c0098003064e003456a804700f100a600f8001002600ac0018327001a008c003804b057e032423a8b8d16e24244847801115260cbc09f84b7029500960058078803f0004009802b0006009400a8071003e002c0c3806109aa004434886690a920614037401f805600540098327001a15242a6845100b2007c23a89ab058a0042012c05b001a001c00480530a5211d401480248027008c0038009002e004c01d8549106900ee0158023000e005c0098525007615243bd889908ea223c2a580690022221a009c00d0efa11d444e889100060034446842908a6016c00081770a86388c0098667212200a442f83ad113d00ee00180358a9201ba015c00100b6000c193820f004605bc006802b0076032402380348077016c00688968057016c015800d000e014c23a80290a5100ae02d80030056004c5de402b8056016c0018327041e05bc000800900760324026804780161ad41978046809b000c02d800500020c9c107816f000e014c4708475127210a4221858d0cce40dc2758948808f00040c3806108da004201dc05b00463be2015c05b1f66000c03240238046066c0068007002e0712011c35d0536003425880588003013400380470a4e00ec003802b08fa085c00080470a4e015c29280030046013c5068049142d013e003802b08fa085c0318023008e1494001854b144e012452640478012000400388c10a9e232a011c001000e000c011811a800312c402680070002148402d8029149d00060008007001a2924026805b064e001c10b8011009e000400a80511096011c16289e080a3013402d8007042e00440348a2c809f00040038003144100ae0038090800300342a4800700e200b423e804d0a8607ac0148007005a11f410b8003144e05dc0268a3308521104336868d0cae1a2c2948a4d0412162401b84e91a62013c281850709fa12e425d802b04fe0002026c007002e0132001c0510a4e000c00b847b05c5019e0d190168093388c32980370091017646588e305ea240a028c47b00f5013e1de805080930eec02840458816014201bc39700a100c60028017027100a610081dc802b105c028400d802a149c003800d053e01da006c00d094a01f403f829f0332086200ac527001a12c4004826a801b002400684a3002a00a4018854f000e149c4654031800e149c4604015801a128c00a8527017900a6002800d0946149c17a8088801b00140148563000e003400a808080531644003852700b600a40294015800a0c9c02e400d800a003402d805d08760a641658044801b149c01b8049001a001402e807500b601b42598521000e0a7c03b804f070e005414f8521000e15c4049859104d209b4245831f0656065200ac05106b202e4004834f01790036002805d00ea001c02d806d0966003429082050356026c08a85b904860124033831f02c2027404a832b0c960e246ea90e1032a36140288113017200c411c848b089609c407683c7014a0e6400a4075867e018439c40658a86004a027c3af07560e3c1b9804e80bb01d402d806500ba15b2041c007010501d6003847500e90196032852700db001c036406580ca146c2b9838500f9020e836838c80fb001c03ac52700a5019603a805d00b60a7420d8fc90965017602e859300ca0a9c1a2406580ba164c251807506890176250805b0a420174251808300ca11fc293857300fa0e1407e4065800e0192041c00706120f4a040c55f12d60bd42e1407d8b1e012202ec56306960174246853880bb01742c0824920ee0d1414f84a300eb01841ae406d88f6014a033c09b07bd019603681bf0755018e208805080b711f400380530952016c28f405f8fa20bd43f7405b80be11f476384e100be11cc02d83af000e0ea4292832a80b7138c23e800700b61494029405b80be127c239847700a211f40038659000a014c00580630456044402d405f800e019414b805e80cb09b40328473011a129c24f80050a4a018c1184065800e017e23e805280430084589854916190086004852711f9004625180210022020a010c05f004201942a58bb680cb0084032405f80ea017c23e81a100ce0a8c03d407580ea12c402f407580ea2dec2a48b7880eb01d423a852700f7000c029407580ea017c23f819b0e8e12c403d4075895e017a008c011010200440428a348023017c00484b100ea017c25880850022153c508405f800e01f402f80858042099a02fc05f0107008458a405f800a001c02f807d804228d202fc05f00422edc032c0090a4e250a02fc02100ca11d45d1802100be149403e405f80ca11ec23a80630ad600840418a9f112614a41568281038e017a041c47b1721019601080648103))) (q (q (ReplayFast.packedGroup 4 0x29340098a328037001c005800f08ea006c002803305ea065a00dc00f000e0024002801b0a4a0ce417a80548037002c23d8035001e001c00d8549000a2aa417a8a448037003c003800b08f611d400d804900d205dc12d801d05ea004450a401d800a00ba00dc00100b60014109821702de149417a8aa515462a5c009c1770091003e000800b08f611d423e80410042003c00d8013163e01240bb8b1c803700040058475001e11ec020802108520034002800713f229b459582ad0b1a2ca427481771b39004e000800b08ea003c23d80410042004c00cc0010a922c92009c001009201a40bb825b00222bd2007c0010012001429289030aa2150c4538237120d002e00380530a4e00040388007005a002c2a4803080170004002805e80070004006800700823f9c51340018c76003c00f800d0012021c2928003064e002c00280010026008c00380191e5231440419051040e00fc01c8231013605340864019801e007c0068009010e001c00b80010046006401282a10016023423a800f003e003400480870a4a0014003808f026e044c00e801b03490096011800d003e000400380170012021c00780190542019a00cc0070006012c40f880b02ee3402007c01f001a002404385250006002c00280070046039409a800f03ee0a840d2400f800e) (ReplayFast.packedGroup 3 0x3402d801b08f6007e012802280370034015801b004e00a400a800a803710a400384e902ee1524711801f1f62199a009c01b001a152400940098a4a000600380090002152400680868003002400040258a920092018c2f5005f00540a1400f954e0bd4007402d80422a7417a8a32802f005c018802d002a00ba000c00100b900c60008030805f0004120402180020082015c001008100a60008b28804f000458e402580021fba011c0010fe9007e00089f8803b0004595401b8002299a009c00114d9003e0008b228017003c0058009000a001c006847b08ea006c00180870a4a007417a8aaf155a004c54e401d9492)) (q (ReplayFast.packedGroup 2 0x34004800100b6001c2c480370016005c23d8013001e000c008400f800e085c018800e800700340038015096e000c69881771eba2922009c00700e60bd4017800f00c62a12004c0010012003400982f50321004e00380428003000400980210a4e11d4038801e802701c40098009001a006c00c801c8037) (ReplayFast.packedGroup 0 0xa002c02d8003001a0004003801708ea00b400a800e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28115 : (runProg 6 (evenMask 217) (s28115,get4 s28115 0) p28115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h72 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s28115 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4846 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u67 67) u87 87),(R Z5355 u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u7 Z1997 7),Z6751,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3501⟩,⟨⟨(R u7 Z308 7),(R Z4998 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5458 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z6875,Z2295,Z2295⟩,Z3737⟩,⟨⟨Z518,Z5120,Z518,Z518⟩,⟨(R u28 Z1405 28),(R Z5611 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2632,Z7147,Z2632,Z2632⟩,Z4203⟩,⟨⟨(R u7 Z722 7),Z5232,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R Z5738 u114 114),Z1724,Z1724⟩,⟨(R u121 Z2961 121),Z7490,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4752⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,(R Z5376 u114 114),Z999,Z999⟩,⟨(R u72 Z2072 72),Z6779,(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z3583⟩,⟨⟨(R u72 Z386 72),Z5051,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1225 72),Z5485,(R u72 Z1225 72),(R u72 Z1225 72)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6905,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3786⟩,⟨⟨Z557,Z5140,Z557,Z557⟩,⟨Z1485,Z5634,Z1485,Z1485⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7242,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z4319⟩,⟨⟨Z800,(R Z5262 u114 114),Z800,Z800⟩,⟨Z1788,Z5783,Z1788,Z1788⟩,⟨Z3325,Z7605,Z3325,Z3325⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4937,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,Z5399,Z1049,Z1049⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6803,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3618⟩,⟨⟨Z441,Z5077,Z441,Z441⟩,⟨(R u121 Z1277 121),(R Z5521 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2426 u63 63),Z6959,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3866⟩,⟨⟨Z611,Z5162,Z611,Z611⟩,⟨(R u127 Z1586 127),(R (R Z5666 u100 100) u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7327,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4439⟩,⟨⟨(R u65 Z853 65),Z5314,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5844,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3385,Z7673,Z3385,Z3385⟩,Z4799⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4967 u100 100),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1103,Z5434,Z1103,Z1103⟩,⟨(R u108 Z2219 108),Z6836,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3689⟩,⟨⟨Z487,Z5095,Z487,Z487⟩,⟨(R u28 Z1349 28),(R Z5587 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u110 (R u108 Z2491 108) 110),Z7048,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z4059⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5197,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5689 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2852,Z7436,Z2852,Z2852⟩,Z4595⟩,⟨⟨Z911,Z5335,Z911,Z911⟩,⟨Z1931,Z6726,Z1931,Z1931⟩,⟨Z3446,Z7784,Z3446,Z3446⟩,Z4823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4862 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z5359 u100 100),Z970,Z970⟩,⟨Z2033,Z6757,Z2033,Z2033⟩,Z3517⟩,⟨⟨(R u7 Z316 7),Z5014,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,Z5465,Z1197,Z1197⟩,⟨(R (R Z2320 u46 46) u61 61),Z6886,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3754⟩,⟨⟨Z535,Z5124,Z535,Z535⟩,⟨(R u28 Z1415 28),Z5617,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R Z2638 u52 52),Z7182,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4235⟩,⟨⟨Z770,Z5238,Z770,Z770⟩,⟨(R Z1760 u100 100),Z5747,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3032 57),Z7506,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4756 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4906,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1006 116),Z5382,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u57 Z2086 57),Z6786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591⟩,⟨⟨(R u1 Z398 1),(R Z5061 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u87 87),(R Z5494 u114 114),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6920,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3823⟩,⟨⟨Z573,Z5148,Z573,Z573⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5640 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z7266,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,Z4335⟩,⟨⟨(R u72 Z804 72),Z5274,(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5799,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z3351,Z7613,Z3351,Z3351⟩,Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R Z5405 u114 114),Z1067,Z1067⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6811,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,Z3644⟩,⟨⟨Z459,Z5081,Z459,Z459⟩,⟨Z1288,(R (R Z5526 u100 100) u114 114),Z1288,Z1288⟩,⟨(R u127 Z2439 127),Z6977,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3975⟩,⟨⟨Z631,(R Z5172 u114 114),Z631,Z631⟩,⟨(R u28 Z1611 28),(R Z5672 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7371,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4483 u100 100)⟩,⟨⟨Z869,Z5318,Z869,Z869⟩,⟨Z1897,Z5863,Z1897,Z1897⟩,⟨Z3412,Z7705,Z3412,Z3412⟩,Z4803⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4981,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5438,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2226,Z6851,Z2226,Z2226⟩,Z3708⟩,⟨⟨Z492,Z5099,Z492,Z492⟩,⟨Z1381,(R Z5591 u100 100),Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z7063,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4079⟩,⟨⟨(R u110 Z682 110),Z5203,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u65 Z1692 65),(R (R Z5695 u100 100) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7441,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z4655⟩,⟨⟨(R Z915 u114 114),Z5341,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u110 Z1955 110),Z6734,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3452,Z7811,Z3452,Z3452⟩,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z975 28),Z5365,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2041,Z6763,Z2041,Z2041⟩,Z3524⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z5026,(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R Z1206 u8 8),Z5469,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u110 Z2326 110),Z6890,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3759⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5130 u100 100),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R u28 Z1420 28) u60 60),Z5621,(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R u116 Z2645 116),Z7196,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4267 u100 100)⟩,⟨⟨(R Z779 u8 8),Z5244,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1765,(R Z5762 u114 114),Z1765,Z1765⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7547,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,Z4760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4912,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1017 u92 92),Z5386,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2119 121),Z6792,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3606⟩,⟨⟨(R u65 Z422 65),Z5065,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5503,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6927,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3831⟩,⟨⟨(R u108 Z581 108),Z5152,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1554,(R Z5654 u100 100),Z1554,Z1554⟩,⟨Z2757,Z7299,Z2757,Z2757⟩,Z4383⟩,⟨⟨(R u1 Z817 1),Z5289,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5808,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z3357,Z7636,Z3357,Z3357⟩,Z4788⟩⟩,⟨⟨⟨Z155,Z4953,Z155,Z155⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5419 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u108 Z2177 108),Z6817,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3651⟩,⟨⟨Z472,Z5085,Z472,Z472⟩,⟨Z1322,Z5544,Z1322,Z1322⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7003,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3995⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5179 u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5676 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7387,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4523⟩,⟨⟨Z881,Z5322,Z881,Z881⟩,⟨(R (R Z1919 u69 69) u103 103),Z6716,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3424,Z7713,Z3424,Z3424⟩,(R Z4807 u114 114)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4986,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1135 7),(R Z5445 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6862,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3715⟩,⟨⟨Z500,Z5108,Z500,Z500⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5595 u100 100),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u121 Z2544 121),Z7077,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4095⟩,⟨⟨(R Z699 u94 94),(R Z5210 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),Z5714,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2910 116),Z7463,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4699⟩,⟨⟨Z926,Z5345,Z926,Z926⟩,⟨(R u7 Z1984 7),Z6740,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3469,Z7834,Z3469,Z3469⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z5369,Z982,Z982⟩,⟨(R Z2052 u8 8),Z6767,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3550⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z5042 u114 114),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1221,(R Z5475 u114 114),Z1221,Z1221⟩,⟨Z2334,Z6895,Z2334,Z2334⟩,Z3764⟩,⟨⟨(R u28 Z549 28),(R Z5134 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5628,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2652,Z7222,Z2652,Z2652⟩,Z4283⟩,⟨⟨(R u72 Z795 72),(R (R Z5252 u100 100) u114 114),(R u72 Z795 72),(R u72 Z795 72)⟩,⟨Z1777,(R Z5774 u114 114),Z1777,Z1777⟩,⟨Z3318,Z7581,Z3318,Z3318⟩,Z4764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4918,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z5393,Z1041,Z1041⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3611⟩,⟨⟨(R u65 Z430 65),Z5073,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5514,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2406,Z6940,Z2406,Z2406⟩,Z3840⟩,⟨⟨Z599,Z5158,Z599,Z599⟩,⟨(R Z1578 u63 63),(R Z5660 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7304,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4403⟩,⟨⟨(R u65 Z845 65),(R Z5299 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z5829,Z1831,Z1831⟩,⟨Z3375,Z7662,Z3375,Z3375⟩,Z4792⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4959,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u54 Z1080 54),Z5428,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2212 u44 44),Z6831,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3661⟩,⟨⟨Z482,Z5091,Z482,Z482⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5566 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u110 Z2482 110),Z7024,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z4015⟩,⟨⟨Z653,Z5187,Z653,Z653⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5683 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2848,Z7415,Z2848,Z2848⟩,Z4559⟩,⟨⟨Z895,(R Z5328 u100 100),Z895,Z895⟩,⟨(R (R Z1923 u69 69) u103 103),Z6720,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z3430,Z7769,Z3430,Z3430⟩,(R Z4814 u100 100)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4992 u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u7 Z1143 7),(R Z5449 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2281 108),Z6868,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3721⟩,⟨⟨Z512,Z5116,Z512,Z512⟩,⟨(R u28 Z1397 28),Z5605,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u121 Z2551 121),Z7122,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4139⟩,⟨⟨(R u7 Z714 7),Z5218,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z5726 u114 114),Z1706,Z1706⟩,⟨(R u57 Z2941 57),Z7473,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4739 u100 100)⟩,⟨⟨Z942,Z5349,Z942,Z942⟩,⟨(R u7 Z1992 7),Z6745,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3473,(R Z4839 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4853 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u67 67) u87 87),(R Z5356 u100 100),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2030,Z6752,Z2030,Z2030⟩,Z3503⟩,⟨⟨(R u7 Z309 7),(R Z4999 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5460,Z1182,Z1182⟩,⟨Z2310,Z6877,Z2310,Z2310⟩,Z3739⟩,⟨⟨Z519,(R Z5121 u114 114),Z519,Z519⟩,⟨(R u28 Z1406 28),Z5612,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2634 u52 52),Z7153,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4207 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5235 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5739 u114 114),Z1726,Z1726⟩,⟨(R u121 Z2962 121),Z7494,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4753⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4898,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u116 Z1000 116),Z5377,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u72 Z2076 72),Z6780,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z3585⟩,⟨⟨Z387,Z5057,Z387,Z387⟩,⟨Z1226,(R Z5488 u114 114),Z1226,Z1226⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6909,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3789⟩,⟨⟨(R u28 Z558 28),(R Z5142 u114 114),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1487,Z5635,Z1487,Z1487⟩,⟨(R u116 Z2699 116),Z7243,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R Z4323 u100 100)⟩,⟨⟨(R u72 Z801 72),Z5264,(R u72 Z801 72),(R u72 Z801 72)⟩,⟨Z1790,(R Z5790 u114 114),Z1790,Z1790⟩,⟨Z3326,Z7606,Z3326,Z3326⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z5400,Z1054,Z1054⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6806,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3619⟩,⟨⟨Z452,Z5078,Z452,Z452⟩,⟨(R u121 Z1279 121),(R Z5522 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2427 u63 63),Z6965,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3868⟩,⟨⟨Z620,(R Z5166 u114 114),Z620,Z620⟩,⟨(R u127 Z1592 127),(R Z5667 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7337,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4443⟩,⟨⟨(R u65 Z854 65),(R Z5315 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5847,Z1871,Z1871⟩,⟨Z3386,Z7675,Z3386,Z3386⟩,Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4973 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5435,Z1108,Z1108⟩,⟨(R u108 Z2220 108),Z6848,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3691⟩,⟨⟨Z488,(R Z5096 u114 114),Z488,Z488⟩,⟨Z1358,(R Z5588 u100 100),Z1358,Z1358⟩,⟨(R u110 (R u108 Z2493 108) 110),Z7060,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z4063⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5198,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5690 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2853 127),Z7437,(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4623⟩,⟨⟨(R Z912 u114 114),Z5336,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1937,Z6731,Z1937,Z1937⟩,⟨Z3447,Z7798,Z3447,Z3447⟩,(R Z4826 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4865,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5360 u100 100),Z971,Z971⟩,⟨Z2035,Z6758,Z2035,Z2035⟩,Z3519⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z5015 u114 114),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1200,Z5466,Z1200,Z1200⟩,⟨(R u110 Z2322 110),Z6887,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3756⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5127 u100 100),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R u28 Z1416 28) u60 60),Z5618,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨(R u116 Z2640 116),Z7191,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4255⟩,⟨⟨Z771,(R Z5241 u114 114),Z771,Z771⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5755 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z3033 57),Z7515,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4908,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1009 116),Z5383,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u57 Z2089 57),Z6787,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3593⟩,⟨⟨(R u65 Z415 65),Z5062,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5495 u114 114),Z1235,Z1235⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6924,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3824⟩,⟨⟨Z574,Z5149,Z574,Z574⟩,⟨(R (R Z1498 u94 94) u125 125),Z5644,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2719,Z7267,Z2719,Z2719⟩,Z4339⟩,⟨⟨(R Z807 u79 79),(R Z5279 u114 114),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5802 u114 114),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩,Z4784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5408,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u108 Z2166 108),Z6812,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3645⟩,⟨⟨Z461,(R Z5082 u114 114),Z461,Z461⟩,⟨(R u28 Z1290 28),(R Z5528 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6985,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3979⟩,⟨⟨Z644,Z5173,Z644,Z644⟩,⟨(R u28 Z1612 28),(R Z5673 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7377,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z4487 u100 100)⟩,⟨⟨Z875,Z5319,Z875,Z875⟩,⟨Z1903,Z6713,Z1903,Z1903⟩,⟨Z3413,Z7706,Z3413,Z3413⟩,Z4804⟩⟩,⟨⟨⟨Z247,Z4982,Z247,Z247⟩,⟨(R (R Z1127 u94 94) u118 118),Z5439,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2230,Z6857,Z2230,Z2230⟩,Z3710⟩,⟨⟨Z493,(R Z5103 u100 100),Z493,Z493⟩,⟨Z1384,(R (R Z5592 u100 100) u114 114),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z7074,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4083⟩,⟨⟨(R u110 Z685 110),Z5204,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1694 65),(R Z5702 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2878,Z7455,Z2878,Z2878⟩,(R Z4675 u114 114)⟩,⟨⟨(R Z916 u114 114),Z5342,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u110 Z1968 110),Z6735,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3454,Z7818,Z3454,Z3454⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4877 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z5366,Z976,Z976⟩,⟨Z2042,Z6764,Z2042,Z2042⟩,Z3545⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z5030 u114 114),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R Z1207 u8 8),Z5470,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u110 Z2328 110),Z6892,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3760⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5131 u100 100),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1447,Z5622,Z1447,Z1447⟩,⟨(R u116 Z2646 116),Z7199,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4271⟩,⟨⟨(R Z780 u8 8),(R Z5247 u100 100),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1768,Z5765,Z1768,Z1768⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7572,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,Z4761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4914,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5387,Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z6793,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3608⟩,⟨⟨(R u65 Z424 65),(R Z5067 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R Z5509 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 Z2396 110),Z6933,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3833⟩,⟨⟨(R u108 Z585 108),Z5153,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1574,(R Z5656 u100 100),Z1574,Z1574⟩,⟨Z2758,Z7300,Z2758,Z2758⟩,Z4387⟩,⟨⟨(R u1 Z823 1),(R Z5292 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5811,Z1819,Z1819⟩,⟨Z3359,Z7637,Z3359,Z3359⟩,Z4789⟩⟩,⟨⟨⟨Z156,(R Z4954 u100 100),Z156,Z156⟩,⟨Z1076,Z5421,Z1076,Z1076⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,Z3653⟩,⟨⟨Z476,Z5088,Z476,Z476⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5545 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7010,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3999⟩,⟨⟨(R Z650 u69 69),(R Z5180 u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1640,(R Z5677 u100 100),Z1640,Z1640⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7398,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4527⟩,⟨⟨Z882,Z5323,Z882,Z882⟩,⟨(R (R Z1920 u69 69) u103 103),Z6717,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z3425,Z7718,Z3425,Z3425⟩,Z4808⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4987,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1137 7),(R Z5446 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6863,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3716⟩,⟨⟨Z503,(R Z5109 u114 114),Z503,Z503⟩,⟨(R (R Z1392 u92 92) u123 123),Z5598,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u121 Z2547 121),Z7101,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4103⟩,⟨⟨(R u7 Z707 7),Z5212,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5717,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2911 116),Z7467,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4733⟩,⟨⟨Z938,(R Z5346 u114 114),Z938,Z938⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3470,Z4834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4889 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z984 28),Z5370,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2053 u8 8),Z6768,(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z3570⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z5043 u114 114),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u72 Z1222 72),Z5476,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,Z3776⟩,⟨⟨Z551,(R Z5135 u100 100),Z551,Z551⟩,⟨(R (R Z1471 u30 30) u61 61),Z5629,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2655,Z7232,Z2655,Z2655⟩,(R Z4291 u114 114)⟩,⟨⟨Z796,(R Z5254 u100 100),Z796,Z796⟩,⟨Z1779,(R Z5775 u114 114),Z1779,Z1779⟩,⟨Z3319,Z7582,Z3319,Z3319⟩,Z4765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4925 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5394,Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z6799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3613⟩,⟨⟨(R u65 Z431 65),Z5074,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5515 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2408,Z6941,Z2408,Z2408⟩,Z3841⟩,⟨⟨Z602,(R Z5159 u114 114),Z602,Z602⟩,⟨(R Z1579 u63 63),(R Z5663 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7314,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4423 u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z5300 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5838 u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3378,Z7667,Z3378,Z3378⟩,(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4960 u114 114),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1082,(R Z5431 u100 100),Z1082,Z1082⟩,⟨(R Z2213 u44 44),Z6832,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3663⟩,⟨⟨Z483,Z5092,Z483,Z483⟩,⟨Z1341,Z5569,Z1341,Z1341⟩,⟨(R u108 Z2485 108),Z7038,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4019⟩,⟨⟨Z654,Z5193,Z654,Z654⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5684 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2849 u63 63),Z7416,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z4571⟩,⟨⟨Z901,Z5331,Z901,Z901⟩,⟨Z1924,Z6723,Z1924,Z1924⟩,⟨Z3441,Z7771,Z3441,Z3441⟩,Z4815⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4994 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u7 Z1145 7),(R Z5451 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6869,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3722⟩,⟨⟨Z514,Z5117,Z514,Z514⟩,⟨(R u28 Z1399 28),Z5608,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2556 u114 114),Z7123,(R Z2556 u114 114),(R Z2556 u114 114)⟩,(R Z4143 u100 100)⟩,⟨⟨(R u7 Z716 7),Z5219,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5729,Z1712,Z1712⟩,⟨(R u57 Z2945 57),Z7474,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4745 u114 114)⟩,⟨⟨Z943,(R Z5352 u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),Z6748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3491,(R Z4841 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4855,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u87 87),(R (R Z5357 u100 100) u114 114),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2031,Z6753,Z2031,Z2031⟩,Z3505⟩,⟨⟨(R u7 Z314 7),Z5005,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1193,Z5461,Z1193,Z1193⟩,⟨(R (R Z2316 u46 46) u61 61),Z6884,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3741⟩,⟨⟨Z522,Z5122,Z522,Z522⟩,⟨(R u28 Z1408 28),Z5613,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2635 u52 52),Z7158,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4215⟩,⟨⟨(R u7 Z725 7),Z5236,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5740 u114 114),Z1729,Z1729⟩,⟨(R u121 Z2963 121),Z7495,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4754⟩⟩,⟨⟨⟨Z35,Z4904,Z35,Z35⟩,⟨Z1002,Z5378,Z1002,Z1002⟩,⟨(R (R Z2077 u100 100) u103 103),Z6782,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3586⟩,⟨⟨(R u1 Z389 1),Z5058,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u72 Z1227 72),Z5489,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6911,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3818⟩,⟨⟨(R u28 Z560 28),Z5143,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1490,(R Z5638 u114 114),Z1490,Z1490⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7259,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z4327⟩,⟨⟨(R u72 Z802 72),Z5265,(R u72 Z802 72),(R u72 Z802 72)⟩,⟨Z1791,Z5793,Z1791,Z1791⟩,⟨Z3328,Z7607,Z3328,Z3328⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4940 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R Z5403 u114 114),Z1056,Z1056⟩,⟨(R (R Z2161 u46 46) u58 58),Z6807,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3620⟩,⟨⟨Z453,Z5079,Z453,Z453⟩,⟨(R u121 Z1280 121),(R Z5524 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2430 127),Z6974,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3875⟩,⟨⟨Z621,Z5167,Z621,Z621⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5668 u100 100),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7347,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4447 u114 114)⟩,⟨⟨(R u65 Z856 65),Z5316,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5854 u114 114),Z1893,Z1893⟩,⟨Z3388,Z7677,Z3388,Z3388⟩,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4976,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),Z5436,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2222 108),Z6849,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3696⟩,⟨⟨Z489,Z5097,Z489,Z489⟩,⟨Z1378,(R Z5589 u100 100),Z1378,Z1378⟩,⟨(R u108 Z2498 108),Z7061,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z4067⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5199,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5693 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2856 127),Z7438,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4627 u114 114)⟩,⟨⟨(R Z913 u114 114),Z5337,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1951,Z6732,Z1951,Z1951⟩,⟨Z3449,Z7800,Z3449,Z3449⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z972 28),Z5363,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2036,Z6759,Z2036,Z2036⟩,Z3521⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z5018,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R Z1203 u8 8),(R Z5467 u114 114),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u110 Z2323 110),Z6888,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3757⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5128 u100 100),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5619 u114 114),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u116 Z2642 116),Z7194,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4259⟩,⟨⟨Z774,Z5242,Z774,Z774⟩,⟨(R (R Z1762 u100 100) u114 114),Z5758,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z3034 57),Z7516,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4909 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1012 116),(R Z5384 u114 114),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u57 Z2095 57),Z6788,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3595⟩,⟨⟨(R u65 Z418 65),Z5063,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5496 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6925,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3827⟩,⟨⟨(R u108 Z576 108),Z5150,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1499 u125 125),Z5647,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u54 Z2729 54),Z7273,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4343⟩,⟨⟨Z811,Z5282,Z811,Z811⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5803 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z3353,Z7620,Z3353,Z3353⟩,Z4786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5409,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6813,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,Z3647⟩,⟨⟨Z462,Z5083,Z462,Z462⟩,⟨(R u28 Z1302 28),(R Z5529 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3983⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5175,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1614,(R (R Z5674 u100 100) u114 114),Z1614,Z1614⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7383,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4515⟩,⟨⟨Z877,Z5320,Z877,Z877⟩,⟨Z1905,Z6714,Z1905,Z1905⟩,⟨Z3415,Z7707,Z3415,Z3415⟩,Z4805⟩⟩,⟨⟨⟨Z265,Z4984,Z265,Z265⟩,⟨(R (R Z1128 u94 94) u118 118),Z5440,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2233,Z6858,Z2233,Z2233⟩,Z3712⟩,⟨⟨Z496,Z5104,Z496,Z496⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5593 u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u57 Z2518 57),Z7075,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4087⟩,⟨⟨(R u110 Z691 110),Z5205,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1695 65),Z5710,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2888,Z7461,Z2888,Z2888⟩,(R Z4681 u114 114)⟩,⟨⟨Z917,Z5343,Z917,Z917⟩,⟨(R Z1973 u118 118),Z6736,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3456,Z7820,Z3456,Z3456⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z978 28),(R Z5367 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2044,Z6765,Z2044,Z2044⟩,Z3546⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z5036 u114 114),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1219,Z5473,Z1219,Z1219⟩,⟨(R u110 Z2330 110),Z6893,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3762⟩,⟨⟨Z546,(R (R Z5132 u100 100) u114 114),Z546,Z546⟩,⟨Z1461,(R Z5626 u114 114),Z1461,Z1461⟩,⟨(R u116 Z2649 116),Z7216,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4275⟩,⟨⟨(R Z782 u8 8),(R Z5248 u100 100),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1771,(R Z5768 u114 114),Z1771,Z1771⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7573,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,(R Z4762 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4915 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5391 u114 114),Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6794,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3609⟩,⟨⟨(R u65 Z427 65),Z5068,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5511,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,Z6938,Z2401,Z2401⟩,Z3837⟩,⟨⟨(R u108 Z587 108),Z5154,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1576 u63 63),(R (R Z5657 u100 100) u114 114),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2761,Z7301,Z2761,Z2761⟩,Z4391⟩,⟨⟨(R u65 Z840 65),Z5295,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5824 u114 114),Z1822,Z1822⟩,⟨Z3372,Z7654,Z3372,Z3372⟩,Z4790⟩⟩,⟨⟨⟨Z161,Z4956,Z161,Z161⟩,⟨Z1077,Z5424,Z1077,Z1077⟩,⟨Z2207,Z6823,Z2207,Z2207⟩,Z3654⟩,⟨⟨Z478,Z5089,Z478,Z478⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5548,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7016,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z4007⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5183,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5681 u100 100) u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2825,Z7404,Z2825,Z2825⟩,Z4535⟩,⟨⟨Z885,Z5324,Z885,Z885⟩,⟨(R (R Z1921 u69 69) u103 103),Z6718,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3427,Z7720,Z3427,Z3427⟩,Z4810⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4988,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u7 Z1139 7),(R Z5447 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6864,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3718⟩,⟨⟨Z506,Z5112,Z506,Z506⟩,⟨(R u28 Z1395 28),(R Z5602 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u121 Z2548 121),Z7106,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4111⟩,⟨⟨(R u7 Z710 7),(R Z5216 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5719 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2923 116),Z7468,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4736⟩,⟨⟨Z940,Z5347,Z940,Z940⟩,⟨(R u7 Z1987 7),Z6742,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3471,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4890 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),Z5373,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2055 u8 8),Z6773,(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z3581⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z5044 u114 114),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1223,Z5478,Z1223,Z1223⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3780⟩,⟨⟨(R u28 Z552 28),Z5138,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5632 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2658,Z7240,Z2658,Z2658⟩,Z4303⟩,⟨⟨(R u72 Z798 72),(R Z5255 u100 100),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1782,(R Z5776 u114 114),Z1782,Z1782⟩,⟨Z3321,Z7599,Z3321,Z3321⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4931 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5397 u114 114),Z1046,Z1046⟩,⟨Z2131,Z6800,Z2131,Z2131⟩,Z3614⟩,⟨⟨Z436,Z5075,Z436,Z436⟩,⟨(R u121 Z1274 121),Z5516,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2423,Z6952,Z2423,Z2423⟩,Z3854⟩,⟨⟨Z605,Z5160,Z605,Z605⟩,⟨Z1580,(R Z5664 u100 100),Z1580,Z1580⟩,⟨(R (R Z2769 u118 118) u125 125),Z7323,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4431⟩,⟨⟨(R u65 Z849 65),Z5304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5839 u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3382,Z7668,Z3382,Z3382⟩,Z4795⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4961,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u54 Z1086 54),Z5432,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 Z2216 108),Z6833,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3668⟩,⟨⟨Z485,Z5093,Z485,Z485⟩,⟨(R u28 Z1346 28),(R Z5574 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u108 Z2487 108),Z7045,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4023⟩,⟨⟨Z657,Z5195,Z657,Z657⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5687 u100 100) u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2850 u63 63),Z7417,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4579⟩,⟨⟨Z904,Z5333,Z904,Z904⟩,⟨Z1925,Z6724,Z1925,Z1925⟩,⟨Z3443,Z7777,Z3443,Z3443⟩,(R Z4820 u114 114)⟩⟩,⟨⟨⟨Z292,(R (R Z4996 u100 100) u114 114),Z292,Z292⟩,⟨(R u7 Z1146 7),Z5454,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6871,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3733⟩,⟨⟨Z515,Z5118,Z515,Z515⟩,⟨(R u28 Z1400 28),Z5609,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7139,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4179⟩,⟨⟨(R u7 Z719 7),(R Z5223 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,(R Z5732 u114 114),Z1717,Z1717⟩,⟨(R u57 Z2946 57),Z7476,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4748⟩,⟨⟨Z952,(R Z5353 u100 100),Z952,Z952⟩,⟨(R u7 Z1995 7),Z6749,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3498,(R (R Z4843 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4856,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5358 u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2032,Z6756,Z2032,Z2032⟩,Z3506⟩,⟨⟨(R u7 Z315 7),(R Z5006 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,Z5464,Z1195,Z1195⟩,⟨(R (R Z2318 u46 46) u61 61),Z6885,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3750⟩,⟨⟨Z529,Z5123,Z529,Z529⟩,⟨(R u28 Z1411 28),Z5614,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2637 u52 52),Z7179,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4223⟩,⟨⟨Z758,Z5237,Z758,Z758⟩,⟨(R (R Z1759 u100 100) u114 114),Z5744,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7505,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,Z4755⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4905,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1003 116),Z5379,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,Z3589⟩,⟨⟨(R u1 Z392 1),Z5060,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u72 Z1228 72),Z5491,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6912,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3821⟩,⟨⟨(R u28 Z563 28),Z5145,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5639 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7265,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z4331⟩,⟨⟨Z803,(R Z5271 u114 114),Z803,Z803⟩,⟨Z1805,(R Z5796 u114 114),Z1805,Z1805⟩,⟨Z3341,Z7612,Z3341,Z3341⟩,(R Z4778 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4943,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5404 u114 114),Z1058,Z1058⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6810,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3642⟩,⟨⟨Z456,Z5080,Z456,Z456⟩,⟨Z1282,(R Z5525 u100 100),Z1282,Z1282⟩,⟨(R u127 Z2433 127),Z6976,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3881⟩,⟨⟨Z625,Z5169,Z625,Z625⟩,⟨Z1606,(R Z5669 u100 100),Z1606,Z1606⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7364,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4451⟩,⟨⟨Z864,Z5317,Z864,Z864⟩,⟨Z1894,(R Z5857 u114 114),Z1894,Z1894⟩,⟨Z3390,Z7699,Z3390,Z3390⟩,Z4802⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5437 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u108 Z2224 108),Z6850,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3707⟩,⟨⟨Z491,Z5098,Z491,Z491⟩,⟨Z1379,(R Z5590 u100 100),Z1379,Z1379⟩,⟨Z2507,Z7062,Z2507,Z2507⟩,Z4071⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5202 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5694 u100 100) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2862 127),Z7439,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4631⟩,⟨⟨(R Z914 u114 114),(R Z5340 u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u110 Z1952 110),Z6733,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3451,Z7809,Z3451,Z3451⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4870 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z5364,Z973,Z973⟩,⟨Z2038,Z6761,Z2038,Z2038⟩,Z3522⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z5023 u114 114),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z1205 u8 8),Z5468,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u110 Z2325 110),Z6889,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3758⟩,⟨⟨(R Z543 u67 67),(R Z5129 u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R u28 Z1419 28) u60 60),Z5620,(R (R u28 Z1419 28) u60 60),(R (R u28 Z1419 28) u60 60)⟩,⟨(R u116 Z2643 116),Z7195,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4263⟩,⟨⟨Z777,Z5243,Z777,Z777⟩,⟨(R (R Z1764 u100 100) u114 114),Z5761,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u127 Z3257 127),Z7533,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4910,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1015 116),Z5385,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u121 Z2117 121),Z6790,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3596⟩,⟨⟨(R u65 Z421 65),Z5064,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5500,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6926,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3830⟩,⟨⟨(R u108 Z579 108),(R Z5151 u114 114),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1553,(R Z5653 u100 100),Z1553,Z1553⟩,⟨Z2735,Z7278,Z2735,Z2735⟩,(R Z4375 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5286 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5804 u114 114),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z3355,Z7622,Z3355,Z3355⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨Z141,Z4949,Z141,Z141⟩,⟨(R (R Z1073 u69 69) u87 87),Z5412,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6815,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,Z3649⟩,⟨⟨Z469,Z5084,Z469,Z469⟩,⟨(R (R Z1313 u30 30) u58 58),Z5539,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2463,Z6987,Z2463,Z2463⟩,Z3991⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5178 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u28 Z1623 28),(R Z5675 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7385,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4519⟩,⟨⟨Z879,(R Z5321 u114 114),Z879,Z879⟩,⟨Z1914,Z6715,Z1914,Z1914⟩,⟨Z3422,Z7712,Z3422,Z3422⟩,Z4806⟩⟩,⟨⟨⟨Z267,(R Z4985 u114 114),Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5444 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2241 u123 123),Z6860,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3713⟩,⟨⟨Z499,Z5105,Z499,Z499⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5594 u100 100),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u57 Z2521 57),Z7076,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4091⟩,⟨⟨(R u110 Z696 110),Z5209,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1698 65),(R Z5711 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7462,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4695⟩,⟨⟨Z921,Z5344,Z921,Z921⟩,⟨(R u7 Z1981 7),Z6737,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3458,Z7824,Z3458,Z3458⟩,(R Z4832 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4883 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z981 28),Z5368,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2047,Z6766,Z2047,Z2047⟩,Z3547⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z5039,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R u72 Z1220 72),Z5474,(R u72 Z1220 72),(R u72 Z1220 72)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,Z3763⟩,⟨⟨Z547,(R Z5133 u100 100),Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),Z5627,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2651,Z7221,Z2651,Z2651⟩,Z4279⟩,⟨⟨(R Z783 u8 8),(R Z5250 u100 100),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1773,Z5771,Z1773,Z1773⟩,⟨Z3317,Z7580,Z3317,Z3317⟩,Z4763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4916,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5392,Z1038,Z1038⟩,⟨(R u121 Z2125 121),Z6795,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3610⟩,⟨⟨(R u65 Z428 65),Z5070,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5512,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2402,Z6939,Z2402,Z2402⟩,Z3839⟩,⟨⟨(R Z593 u92 92),Z5157,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1577 u63 63),(R Z5659 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2764,Z7302,Z2764,Z2764⟩,(R Z4399 u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z5298 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R Z5825 u114 114),Z1825,Z1825⟩,⟨Z3373,Z7661,Z3373,Z3373⟩,Z4791⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4957,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1079,(R Z5425 u114 114),Z1079,Z1079⟩,⟨(R Z2210 u44 44),Z6824,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3656⟩,⟨⟨Z480,(R Z5090 u100 100),Z480,Z480⟩,⟨(R (R Z1339 u94 94) u122 122),Z5556,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u110 (R u108 Z2481 108) 110),Z7022,(R u110 (R u108 Z2481 108) 110),(R u110 (R u108 Z2481 108) 110)⟩,Z4011⟩,⟨⟨Z652,Z5184,Z652,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5682 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2826,Z7405,Z2826,Z2826⟩,Z4555⟩,⟨⟨Z892,Z5327,Z892,Z892⟩,⟨(R Z1922 u69 69),Z6719,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3428,Z7722,Z3428,Z3428⟩,Z4813⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4991 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u7 Z1141 7),(R (R Z5448 u100 100) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6866,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3719⟩,⟨⟨Z509,(R Z5115 u100 100),Z509,Z509⟩,⟨(R u28 Z1396 28),Z5603,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u121 Z2550 121),Z7112,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4127⟩,⟨⟨(R u7 Z713 7),Z5217,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5722,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7469,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4738⟩,⟨⟨Z941,Z5348,Z941,Z941⟩,⟨(R u7 Z1990 7),Z6743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3472,(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4891 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z5375,Z997,Z997⟩,⟨(R u72 Z2071 72),Z6774,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3582⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z5048,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u72 Z1224 72),(R Z5482 u114 114),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6900,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3782⟩,⟨⟨(R u28 Z554 28),Z5139,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1484,Z5633,Z1484,Z1484⟩,⟨(R Z2665 u123 123),Z7241,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4315⟩,⟨⟨(R u72 Z799 72),Z5260,(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1787,Z5780,Z1787,Z1787⟩,⟨Z3322,Z7600,Z3322,Z3322⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4934,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,Z5398,Z1047,Z1047⟩,⟨Z2136,Z6801,Z2136,Z2136⟩,Z3615⟩,⟨⟨Z440,(R Z5076 u100 100),Z440,Z440⟩,⟨(R u121 Z1276 121),Z5518,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2425 u63 63),Z6953,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3861⟩,⟨⟨Z609,Z5161,Z609,Z609⟩,⟨(R u127 Z1583 127),(R Z5665 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7326,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4435⟩,⟨⟨(R u65 Z851 65),Z5307,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5840 u114 114),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3384,Z7672,Z3384,Z3384⟩,Z4796⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4963,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u54 Z1092 54),Z5433,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u108 Z2217 108),Z6834,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3670⟩,⟨⟨Z486,Z5094,Z486,Z486⟩,⟨(R u28 Z1347 28),Z5578,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2489,Z7046,Z2489,Z2489⟩,Z4035⟩,⟨⟨Z663,(R Z5196 u100 100),Z663,Z663⟩,⟨Z1659,(R Z5688 u100 100),Z1659,Z1659⟩,⟨(R Z2851 u63 63),Z7428,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4591⟩,⟨⟨Z907,(R Z5334 u114 114),Z907,Z907⟩,⟨Z1928,Z6725,Z1928,Z1928⟩,⟨Z3445,Z7782,Z3445,Z3445⟩,Z4822⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4997 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1148 7),Z5457,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6873,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3735⟩,⟨⟨Z517,Z5119,Z517,Z517⟩,⟨(R u28 Z1402 28),Z5610,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2613,Z7145,Z2613,Z2613⟩,Z4191⟩,⟨⟨(R u7 Z720 7),(R Z5229 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5735,Z1723,Z1723⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7478,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4751⟩,⟨⟨Z958,(R Z5354 u100 100),Z958,Z958⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3500,(R Z4844 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28115 ok28115)
