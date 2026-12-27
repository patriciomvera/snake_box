import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s29460 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053936877918584843) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 116556688949288) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 119855224127578) (lf 14027399305) (lf 14027399305)) (lf 69826438324327)) (node (node (lf 1155085) (lf 126452293746699) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8043744281021662281772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 941365585509941392) (lf 7969714097152671875092) (lf 941365585509941392) (lf 941365585509941392)) (lf 3383707)) (node (node (lf 1269907) (lf 963853891194765336) (lf 1269907) (lf 1269907)) (node (lf 1499191) (lf 119855223881780) (lf 1499191) (lf 1499191)) (lf 103972048106303450790821912) (lf 3211591)) (node (node (lf 102815008792731) (lf 1035913684256079900) (lf 102815008792731) (lf 102815008792731)) (node (lf 1728707) (lf 954873080219074632) (lf 1728707) (lf 1728707)) (lf 15369789605) (lf 3506547))) (node (node (node (lf 1335435) (lf 9329049652) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1053968763756265512) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 8456700016) (lf 129207314768067) (lf 129207314768067)) (lf 7584211025)) (node (node (lf 7527046280383705464964) (lf 837753097467265048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 1035922480349102124) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134467) (lf 7969759139746015428640) (lf 14430134467) (lf 14430134467)) (lf 3260687)) (node (node (lf 117108525703317) (lf 900805692213231644) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 900819988549009462) (lf 12416639129) (lf 12416639129)) (lf 122610245066907) (lf 3244369)) (node (node (lf 1946378261) (lf 94566456066088) (lf 1946378261) (lf 1946378261)) (node (lf 15369674953) (lf 7896161338824648720460) (lf 15369674953) (lf 15369674953)) (lf 1108016365720846502) (lf 3473791))) (node (node (node (lf 10000375941) (lf 109960491827272) (lf 10000375941) (lf 10000375941)) (node (lf 100067236438178) (lf 7527091331768779194412) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027432077) (lf 7674737322161552801800) (lf 14027432077) (lf 14027432077)) (lf 1728691)) (node (node (lf 1695919) (lf 900803493190074392) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 102262098051124) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856315822150) (lf 972878685722574886) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3162407)) (node (node (lf 14429905055) (lf 774704905868115996) (lf 14429905055) (lf 14429905055)) (node (lf 483373) (lf 100063612108854) (lf 483373) (lf 483373)) (lf 105785658223678075989245982) (lf 3440987)) (node (node (lf 4228128799) (lf 1026920777309929512) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 8412697198885266473044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584129097) (lf 900805696709787676))) (node (node (node (lf 110511187370117) (lf 1035947767908483083) (lf 110511187370117) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 900814491527741484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 7969660049559096819724) (lf 16040730831) (lf 16040730831)) (lf 135805122822326)) (node (node (lf 14026940557) (lf 8633977029991542095896) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 963886874261880884) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401685) (lf 1071971072872398928) (lf 5973401685) (lf 5973401685)) (lf 3375413)) (node (node (lf 12416458905) (lf 900805695434719260) (lf 12416458905) (lf 12416458905)) (node (lf 860289795624386718) (lf 963872582355566650) (lf 860289795624386718) (lf 860289795624386718)) (lf 193519952724000) (lf 3391851)) (node (node (lf 2214846489) (lf 963880277192015912) (lf 2214846489) (lf 2214846489)) (node (lf 5436416071) (lf 1026938371241181270) (lf 5436416071) (lf 5436416071)) (lf 1630361895557480490) (lf 116553870016523)))) (node (node (node (node (lf 155655) (lf 94566053412875) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 117655797940264) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1053967664647323748) (lf 58829979623499) (lf 58829979623499)) (lf 110621361578709332567834702)) (node (node (lf 81000834017446539126980612) (lf 128650914381835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 963864886713696300) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912656949392) (lf 936849887495585812) (lf 114912656949392) (lf 114912656949392)) (lf 3260681)) (node (node (lf 14161240211) (lf 1026904285441196056) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 125352379449396) (lf 101717107957927) (lf 101717107957927)) (lf 119311307448473) (lf 3342663)) (node (node (lf 120409073885339) (lf 94561490010152) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 981894677446475848) (lf 15235342531) (lf 15235342531)) (lf 7449927719) (lf 3424633))) (node (node (node (lf 1597603) (lf 1026920777309929483) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 128650377510952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058123378647646346) (lf 6125057697579801018376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1657386792661942320)) (node (node (lf 647199) (lf 981868287690604568) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1053936879261270060) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 828753601907441700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195157)) (node (node (lf 7822122132367603810436) (lf 1026906483658653724) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 8412679167994082541622) (lf 34638576050203) (lf 34638576050203)) (lf 122060489244826) (lf 3391829)) (node (node (lf 10477894764999764770828) (lf 116553870114856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295867525) (lf 1026932873280389196) (lf 14295867525) (lf 14295867525)) (lf 9076870067985174806694) (lf 1026904287253135384))) (node (node (node (lf 1220741) (lf 1053954470104891403) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652258) (lf 819749698637578284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465223) (lf 8191327221019652587528) (lf 5436465223) (lf 5436465223)) (lf 8121147495)) (node (node (lf 2214731789) (lf 83571339853848) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 963880277192015924) (lf 12819226795) (lf 12819226795)) (node (lf 14967054551) (lf 8781559997477323096102) (lf 14967054551) (lf 14967054551)) (lf 3309863)) (node (node (lf 117659959279768) (lf 981870486713958428) (lf 117659959279768) (lf 117659959279768)) (node (lf 368669) (lf 8043681238323460374586) (lf 368669) (lf 368669)) (lf 1004422578034032798) (lf 3318163)) (node (node (lf 6375858207) (lf 900822184887795752) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 1026937271729553492) (lf 127007083520195) (lf 127007083520195)) (lf 6778593321) (lf 1035913683047514123))) (node (node (node (lf 109960827576452) (lf 119856096542810) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816082665643) (lf 8043699245025388494892) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 7969687071156861091852) (lf 14966972615) (lf 14966972615)) (lf 1720444884563640382)) (node (node (lf 11879587985) (lf 7896125281440327368728) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 116555749425204) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 8781560015069509140550) (lf 8120901719) (lf 8120901719)) (lf 3522869)) (node (node (lf 14564139161) (lf 954848890426392604) (lf 14564139161) (lf 14564139161)) (node (lf 12819243169) (lf 1026922977138868282) (lf 12819243169) (lf 12819243169)) (lf 15504023779) (lf 3162479)) (node (node (lf 10625473221738958618640) (lf 1053952271081603112) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4899528713) (lf 1053959968602800214) (lf 4899528713) (lf 4899528713)) (lf 130857656139978) (lf 126450682626059)))) (node (node (node (node (lf 548883) (lf 102258474123275) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 119854284357672) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 125352782266468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110621361574202983892762670)) (node (node (lf 95118293082253) (lf 8456634379) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 981879284283686956) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8191327227616722354196) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 46732801155093) (lf 1035911485232824344) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639143) (lf 126452293746740) (lf 12416639143) (lf 12416639143)) (lf 119311240331416) (lf 3260747)) (node (node (lf 8043492070650799079562) (lf 918828887084204072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295834819) (lf 1026930674257133640) (lf 14295834819) (lf 14295834819)) (lf 131407143526599) (lf 3539321))) (node (node (node (lf 1409359877) (lf 918836583665713163) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8456699944) (lf 1368103) (lf 1368103)) (node (lf 182524299550794) (lf 6494001586253917896712) (lf 182524299550794) (lf 182524299550794)) (lf 811059)) (node (node (lf 1302673) (lf 83570400231448) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 963870381587218484) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647124) (lf 972878685588357156) (lf 186922681647124) (lf 186922681647124)) (lf 3195163)) (node (node (lf 954848893111279748) (lf 85770363011100) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015911211163) (lf 1026920778115612726) (lf 105015911211163) (lf 105015911211163)) (lf 1826911) (lf 3539285)) (node (node (lf 88521223348365) (lf 126450682724392) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284611940484) (lf 1053954471044661324) (lf 954875284611940484) (lf 954875284611940484)) (lf 6913040425) (lf 83570936971275))) (node (node (node (lf 581639) (lf 112158642372619) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 837764096207568940) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (lf 8523800663)) (node (node (lf 3288473609) (lf 837753101091291160) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 109958679560244) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 972878686393663536) (lf 14967038163) (lf 14967038163)) (lf 3244331)) (node (node (lf 48930482233365) (lf 85769960456220) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216672815) (lf 900822188109135930) (lf 69823216672815) (lf 69823216672815)) (lf 1004422578034032798) (lf 3490145)) (node (node (lf 14966595743) (lf 981886979388424232) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 116556286525524) (lf 127008023044291) (lf 127008023044291)) (lf 8120770601) (lf 85769960259595))) (node (node (node (lf 106507) (lf 125353654616164) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 918828890439909420) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448841) (lf 828753600296828940) (lf 5436448841) (lf 5436448841)) (lf 3187075)) (node (node (lf 1204243) (lf 7896161310237346398232) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1026938369496236084) (lf 12282388643) (lf 12282388643)) (node (lf 5973385289) (lf 7969930299621600002122) (lf 5973385289) (lf 5973385289)) (lf 3391803)) (node (node (lf 119307817394313) (lf 981870488190664732) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515697) (lf 1035930176930496570) (lf 1515697) (lf 1515697)) (lf 15772475619) (lf 3309935)) (node (node (lf 88521223381137) (lf 1035940071326973992) (lf 88521223381137) (lf 88521223381137)) (node (lf 5973286921) (lf 1026940569324912730) (lf 5973286921) (lf 5973286921)) (lf 1071985919098699946) (lf 9329049640)))) (node (node (node (node (lf 1204357) (lf 119856096297012) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1053967664244621352) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206375243971) (lf 126452293828710) (lf 129206375243971) (lf 129206375243971)) (lf 131407344877742)) (node (node (lf 112710479093893) (lf 702645112269930520) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 1026915280557473836) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 828753601236353050) (lf 14698586323) (lf 14698586323)) (lf 3326221)) (node (node (lf 86321931657363) (lf 774704900767809564) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388647) (lf 8053981236) (lf 12282388647) (lf 12282388647)) (lf 1558297154224275482) (lf 3440973)) (node (node (lf 18143888236565) (lf 1026915279751708712) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674947) (lf 1053952272021405768) (lf 15369674947) (lf 15369674947)) (lf 135805726941351) (lf 3359103))) (node (node (node (lf 9463472261) (lf 102263910432826) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 1026915279751774252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 182524299550732) (lf 891813890416492552) (lf 182524299550732) (lf 182524299550732)) (lf 2023635)) (node (node (lf 1433739) (lf 7895981166252251250712) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 100064014286900) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708308) (lf 855785095410728998) (lf 118761551708308) (lf 118761551708308)) (lf 3178785)) (node (node (lf 14429708441) (lf 8043555121041219354652) (lf 14429708441) (lf 14429708441)) (node (lf 104466155389082) (lf 1035927977907241014) (lf 104466155389082) (lf 104466155389082)) (lf 8523604047) (lf 3490135)) (node (node (lf 86321998758028) (lf 8456142888) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276964864132) (lf 8486466160781729382484) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 8121016393) (lf 774704900767711243))) (node (node (node (lf 79790579942186610048679940) (lf 116557561659476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670245) (lf 7896107278036934131756) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (lf 7986667575)) (node (node (lf 5436219409) (lf 7822320290746845429784) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 1053954470104891444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577716439) (lf 936857586492899398) (lf 16577716439) (lf 16577716439)) (lf 3211569)) (node (node (lf 10268876937) (lf 8412553052910864777244) (lf 10268876937) (lf 10268876937)) (node (lf 12819325103) (lf 7896161328929044070458) (lf 12819325103) (lf 12819325103)) (lf 5973352481) (lf 3424613)) (node (node (lf 1564831) (lf 102262098051112) (lf 1564831) (lf 1564831)) (node (lf 1035945575462789314) (lf 981902374027870294) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 58830516477995) (lf 9328558120))) (node (node (node (lf 1155211) (lf 126451354222603) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 8634031084182186917932) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901283135817486237712) (lf 972878683977744396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3449251)) (node (node (lf 1220755) (lf 954846691940007960) (lf 1220755) (lf 1220755)) (node (lf 837769598262853778) (lf 1026940568519524404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865689) (lf 8781623070961850581072) (lf 66526426865689) (lf 66526426865689)) (lf 3309887)) (node (node (lf 50031738740763) (lf 1026906484464451612) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 102263038083130) (lf 1597507) (lf 1597507)) (lf 15772442787) (lf 3482023)) (node (node (lf 725166411895472272) (lf 1026937269984591912) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119311039013063) (lf 1035947769116541018) (lf 119311039013063) (lf 119311039013063)) (lf 69826572574823) (lf 918828887084204043))))) (node (node (node (node (node (lf 155653) (lf 94565516541959) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 981902372551442472) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 1035953266137808996) (lf 14564270217) (lf 14564270217)) (lf 61030076833839)) (node (node (lf 42334217805837) (lf 126453166358630) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 8412679162496524402732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 941365585509941392) (lf 8191075026037589147668) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178761)) (node (node (lf 1466515) (lf 963853891597418520) (lf 1466515) (lf 1466515)) (node (lf 11437512784544503578662) (lf 1035953265466703924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 119311441764553) (lf 3227975)) (node (node (lf 120407194837147) (lf 1053928082765594652) (lf 120407194837147) (lf 120407194837147)) (node (lf 1859779) (lf 8634040106774604464200) (lf 1859779) (lf 1859779)) (lf 15369781412) (lf 3252619))) (node (node (node (lf 1597579) (lf 8053489675) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 126451354222632) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 5460866824533992112136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584210993)) (node (node (lf 253969) (lf 900803493189976088) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 1035922480751755308) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134419) (lf 7969786161343779700768) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 117108257235077) (lf 954848888546983964) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416630936) (lf 900819989085880374) (lf 12416630936) (lf 12416630936)) (lf 122610245001371) (lf 3293521)) (node (node (lf 1946378253) (lf 102258474123304) (lf 1946378253) (lf 1946378253)) (node (lf 14295834757) (lf 954875279242330188) (lf 14295834757) (lf 14295834757)) (lf 1071983720075411622) (lf 3506559))) (node (node (node (lf 11074117765) (lf 109960491892808) (lf 11074117765) (lf 11074117765)) (node (lf 126455515504802) (lf 8043600165833586163756) (lf 126455515504802) (lf 126455515504802)) (node (lf 114362968260748) (lf 7969885227341442498568) (lf 114362968260748) (lf 114362968260748)) (lf 135255098540210)) (node (node (lf 927837191354318986) (lf 1026904284635496472) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819243183) (lf 102262634922036) (lf 12819243183) (lf 12819243183)) (node (lf 119311441748167) (lf 999900283486847014) (lf 119311441748167) (lf 119311441748167)) (lf 3211559)) (node (node (lf 100066162573458) (lf 774704906270769180) (lf 100066162573458) (lf 100066162573458)) (node (lf 483357) (lf 100064014762038) (lf 483357) (lf 483357)) (lf 122610245099727) (lf 3473755)) (node (node (lf 6375612447) (lf 1035927976698888232) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 981901275053113428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584129065) (lf 981870490002604060))) (node (node (node (lf 110511187435657) (lf 119854284357643) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 900814491930394668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 8191020978444014092300) (lf 13893198023) (lf 13893198023)) (lf 206716307161176)) (node (node (lf 10805715081) (lf 900803495874592792) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 981901273039798324) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 999917876880851032) (lf 66526426882133) (lf 66526426882133)) (lf 3391797)) (node (node (lf 14563942553) (lf 8412634117704157593628) (lf 14563942553) (lf 14563942553)) (node (lf 12819308721) (lf 963872582892437562) (lf 12819308721) (lf 12819308721)) (lf 1859683) (lf 3441003)) (node (node (lf 2214830105) (lf 981894675969933352) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453641) (lf 1035945569556414550) (lf 44535120453641) (lf 44535120453641)) (lf 131407411962059) (lf 119856096297000)))) (node (node (node (node (lf 286731) (lf 94567329103916) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 1026940568519524392) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1053967665184194660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110620845065368920025317422)) (node (node (lf 86321394720901) (lf 128652189565034) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020251173) (lf 8412697176895033917484) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 972878684514615316) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 1220629) (lf 1026904285978066968) (lf 1220629) (lf 1220629)) (node (lf 12416639155) (lf 125352782102580) (lf 12416639155) (lf 12416639155)) (lf 119311374647496) (lf 3162443)) (node (node (lf 120409073901723) (lf 819749693805658152) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 981894677983346760) (lf 14161633475) (lf 14161633475)) (lf 6912794663) (lf 3449251))) (node (node (node (lf 873787397950750852) (lf 1035927979182309430) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125355399856260) (lf 128650914381864) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 6493992579054663139336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947)) (node (node (lf 647215) (lf 1026904284635398168) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 94566053969964) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 8781397866791225835556) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 954848893111279762) (lf 1035913683047612444) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11584834533905444192282) (lf 963870383332311094) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122060489179290) (lf 3424597)) (node (node (lf 88521223397525) (lf 117653515960360) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369609349) (lf 1026932873683042380) (lf 15369609349) (lf 15369609349)) (lf 7584145509) (lf 1035911484024225803))) (node (node (node (lf 1351813) (lf 112157702848523) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 7379535393577343860780) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (lf 8121147479)) (node (node (lf 3288473613) (lf 819738703118647320) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 981894675969933364) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 7969930279830390702118) (lf 135804250415303) (lf 135804250415303)) (lf 3326247)) (node (node (lf 117659959279762) (lf 1026906483658752028) (lf 117659959279762) (lf 117659959279762)) (node (lf 1564735) (lf 8412616119798322495546) (lf 1564735) (lf 1564735)) (lf 122610177982622) (lf 3375457)) (node (node (lf 10805829787) (lf 918836583665713192) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 1035944470044786772) (lf 118211393167559) (lf 118211393167559)) (lf 8121098313) (lf 1053928081825431563))) (node (node (node (lf 109961364447364) (lf 1035953265466703883) (lf 109961364447364) (lf 109961364447364)) (node (lf 129204361732267) (lf 8633995055385167888428) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 8781343810401557757964) (lf 16040714439) (lf 16040714439)) (lf 1720444884563509310)) (node (node (lf 14027071633) (lf 8412634115505134338072) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 116556286296116) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 7969930297422576746566) (lf 5973401625) (lf 5973401625)) (lf 3359031)) (node (node (lf 88520954912905) (lf 954848890963263516) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564849) (lf 1026922977675739194) (lf 1564849) (lf 1564849)) (lf 15772459235) (lf 3244399)) (node (node (lf 88521357631641) (lf 109958679560232) (lf 88521357631641) (lf 88521357631641)) (node (lf 5973352521) (lf 117655798153302) (lf 5973352521) (lf 5973352521)) (lf 130857656139946) (lf 126453166161960)))) (node (node (node (node (lf 548899) (lf 102263909990452) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 119854821228584) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1053968764158951526) (lf 120410416455883) (lf 120410416455883)) (lf 131407411994831)) (node (node (lf 112710479126669) (lf 8456699915) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702989) (lf 981879284820557868) (lf 3288702989) (lf 3288702989)) (node (lf 5839151123) (lf 8781623037976501747732) (lf 5839151123) (lf 5839151123)) (lf 3244301)) (node (node (lf 46732801187861) (lf 1053925883742339096) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405111) (lf 128650377510964) (lf 16577405111) (lf 16577405111)) (lf 1794139) (lf 3342667)) (node (node (lf 8043618172539944263818) (lf 954857684640038952) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369576643) (lf 1026930674659786824) (lf 15369576643) (lf 15369576643)) (lf 131407143526567) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1026922976333217803) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 837764092583641132) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 828753600028393480) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 679987)) (node (node (lf 1433745) (lf 83570937102360) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1026920777309929524) (lf 3154468903) (lf 3154468903)) (node (lf 186922882998292) (lf 8781650068370359042084) (lf 186922882998292) (lf 186922882998292)) (lf 3277083)) (node (node (lf 12282175635) (lf 774704901304713244) (lf 12282175635) (lf 12282175635)) (node (lf 102816351084699) (lf 1026920778652483638) (lf 102816351084699) (lf 102816351084699)) (lf 6376087639) (lf 3359063)) (node (node (lf 720662262378037388) (lf 128649974415400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026932878649868420) (lf 112158240014412) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 8121098343) (lf 83572212826136))) (node (node (node (lf 1122313) (lf 1035944469373550603) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 837764096744439852) (lf 3288670247) (lf 3288670247)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (lf 8523800631)) (node (node (lf 5435957257) (lf 837753101628162072) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 109959216431156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134471) (lf 1071957878195994672) (lf 14430134471) (lf 14430134471)) (lf 3260715)) (node (node (lf 48929945329673) (lf 819740901605031964) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732412989545260630046) (lf 900822188511789114) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6376071249) (lf 3514795)) (node (node (lf 1302683) (lf 1026922976333217832) (lf 1302683) (lf 1302683)) (node (lf 127008023109831) (lf 116556689244244) (lf 127008023109831) (lf 127008023109831)) (lf 1925227) (lf 85771236081692))) (node (node (node (lf 221195) (lf 125353654681700) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 7896161321232462676012) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843418185) (lf 7969759128750899150860) (lf 62127843418185) (lf 62127843418185)) (lf 3195139)) (node (node (lf 1812111379) (lf 8412670144302153367576) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 117655261069364) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 8191291228506517274698) (lf 8120901717) (lf 8120901717)) (lf 3162431)) (node (node (lf 119309428007049) (lf 981870488727535644) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515681) (lf 1035930177333149754) (lf 1515681) (lf 1515681)) (lf 15504007363) (lf 3342703)) (node (node (lf 10805813401) (lf 112158239719464) (lf 10805813401) (lf 10805813401)) (node (lf 14027399367) (lf 1026940569861783642) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 9329115176)))) (node (node (node (node (lf 1335429) (lf 125351036878859) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 125351842578472) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 126452293894246) (lf 129207314784459) (lf 129207314784459)) (lf 1076488969238724782)) (node (node (lf 112711552835717) (lf 702645112806801432) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1026915281094344748) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 972878684917268506) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 117108257235091) (lf 85765396955164) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292327) (lf 8456634420) (lf 12819292327) (lf 12819292327)) (lf 1558297154224209946) (lf 3457357)) (node (node (lf 18143888236557) (lf 1035922479140667432) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867593) (lf 109959216758856) (lf 14295867593) (lf 14295867593)) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 10000343173) (lf 102262634921995) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1053936877918650412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432139) (lf 936849886690279432) (lf 14027432139) (lf 14027432139)) (lf 2023603)) (node (node (lf 1695883) (lf 8043555118842196099096) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 900822184887795764) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 891813892429758502) (lf 1761367) (lf 1761367)) (lf 3211553)) (node (node (lf 14429905049) (lf 8412490002516081475612) (lf 14429905049) (lf 14429905049)) (node (lf 102816283967642) (lf 1035927978309894198) (lf 102816283967642) (lf 102816283967642)) (lf 8523603999) (lf 3277145)) (node (node (lf 87971467526284) (lf 900819985864507432) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 8634040113371674230868) (lf 1630279) (lf 1630279)) (lf 8121016361) (lf 85771235524636))) (node (node (node (lf 79791760533807327459983364) (lf 1035945568885194763) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751766537) (lf 8043681230626878980140) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 7305577262904345001996) (lf 14027448523) (lf 14027448523)) (lf 16577781975)) (node (node (lf 9731940489) (lf 7896107267041817853976) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 112157702848564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577650887) (lf 1071965575314260038) (lf 16577650887) (lf 16577650887)) (lf 3244337)) (node (node (lf 12416393365) (lf 837755300114546716) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 954865383100809274) (lf 12819325087) (lf 12819325087)) (lf 193520355442768) (lf 3457381)) (node (node (lf 1826975) (lf 102262634922024) (lf 1826975) (lf 1826975)) (node (lf 1035945575865442498) (lf 981902374564741206) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1630363545429098570) (lf 102263909990440))) (node (node (node (lf 1269899) (lf 126453166243942) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 954857686519414828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858317001) (lf 5903651739295679725588) (lf 114912858317001) (lf 114912858317001)) (lf 3482023)) (node (node (lf 10403094675) (lf 8043744270026546003992) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 1053962166686400564) (lf 3557187605) (lf 3557187605)) (node (lf 8120901705) (lf 8781650092559614853200) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 1026906485001322524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 918844283200045128) (lf 5033746499) (lf 5033746499)) (lf 8634112179769926238370) (lf 3359091)) (node (node (lf 1335331) (lf 1035944469373550632) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 1053962167626055770) (lf 114912455614601) (lf 114912455614601)) (lf 62129856897071) (lf 981879282806915083))))) (node (node (node (node (node (lf 286725) (lf 94565516541963) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1026938369496236072) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211819656) (lf 1035953266674679908) (lf 972891882211819656) (lf 972891882211819656)) (lf 69826438324303)) (node (node (lf 80999653353768227677749252) (lf 128650377510923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 963864885774172204) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 6494001592850987663380) (lf 114912791199888) (lf 114912791199888)) (lf 3211529)) (node (node (lf 1728659) (lf 981868289704280088) (lf 1728659) (lf 1728659)) (node (lf 1396180759832092722) (lf 1053967664244621364) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 119311441764505) (lf 3260743)) (node (node (lf 102814874558611) (lf 85769960947740) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 963880278936961096) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3375481))) (node (node (node (lf 1335443) (lf 9329115188) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 126451891093544) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634004080183119200394) (lf 6124985639985762959368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849)) (node (node (lf 647185) (lf 918817891967893528) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 1053936878321745964) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 972878685319921696) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 117108525670533) (lf 963856087935942684) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 918834387595395126) (lf 1531963) (lf 1531963)) (lf 120410684874907) (lf 3342673)) (node (node (lf 18143888187405) (lf 109955995041832) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369576581) (lf 963882478497087564) (lf 15369576581) (lf 15369576581)) (lf 1108012517094375590) (lf 774702708119928856))) (node (node (node (lf 1155205) (lf 1026932871938015243) (lf 1155205) (lf 1155205)) (node (lf 126456052375714) (lf 819749697698054188) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695823) (lf 7969930263337716285448) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 1187857) (lf 83570400329752) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 918844280247222324) (lf 16040468655) (lf 16040468655)) (node (lf 14564384979) (lf 1071957877524906022) (lf 14564384979) (lf 14564384979)) (lf 3227943)) (node (node (lf 117658348617874) (lf 837755296490618908) (lf 117658348617874) (lf 117658348617874)) (node (lf 434221) (lf 100064014827574) (lf 434221) (lf 434221)) (lf 122610245099679) (lf 3490139)) (node (node (lf 4228112411) (lf 100063074762792) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1026937270790029396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121000009) (lf 1026906483658555403))) (node (node (node (lf 83572548509828) (lf 119856096477274) (lf 83572548509828) (lf 83572548509828)) (node (lf 90068884532267570048622602) (lf 7822338316140471222316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 8781316788803793485836) (lf 14966972619) (lf 14966972619)) (lf 69826438225983)) (node (node (lf 11879456905) (lf 900803496411463704) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1026937269984591924) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603545) (lf 1071975470918910040) (lf 48934106603545) (lf 48934106603545)) (lf 3473717)) (node (node (lf 12416393353) (lf 918820093944234012) (lf 12416393353) (lf 12416393353)) (node (lf 12819308705) (lf 981886980865081402) (lf 12819308705) (lf 12819308705)) (lf 7181475939) (lf 3457387)) (node (node (lf 2214830097) (lf 1026930672914726952) (lf 2214830097) (lf 2214830097)) (node (lf 5973286983) (lf 1035945570093285462) (lf 5973286983) (lf 5973286983)) (lf 131407411962027) (lf 125351036780555)))) (node (node (node (node (lf 548875) (lf 94566456066059) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1035947767908483112) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 125352379547748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110621361578709332567638062)) (node (node (lf 95117487743109) (lf 8053981195) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 8486484153190006341676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1071957876316946452) (lf 5839167571) (lf 5839167571)) (lf 3326217)) (node (node (lf 29139004497941) (lf 1026904286380720152) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 126451354222644) (lf 105015777091751) (lf 105015777091751)) (lf 119311374647448) (lf 3195211)) (node (node (lf 120409073868947) (lf 837764092583575592) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 8486529204579442917448) (lf 15235375299) (lf 15235375299)) (lf 61029808365639) (lf 3473785))) (node (node (node (lf 1089541) (lf 100063611633675) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8053981224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 828752500516749320) (lf 1679437) (lf 1679437)) (lf 974931)) (node (node (lf 81605370723245044590002182) (lf 1035911484024356888) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 94566456623148) (lf 3288719399) (lf 3288719399)) (node (lf 186922882998354) (lf 828759099465662500) (lf 186922882998354) (lf 186922882998354)) (lf 3277077)) (node (node (lf 954846693886673028) (lf 85769423487004) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 963870383869182006) (lf 105015911276715) (lf 105015911276715)) (lf 120410617757850) (lf 3473749)) (node (node (lf 88521223397517) (lf 119852807651368) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674885) (lf 1035940071998275660) (lf 15369674885) (lf 15369674885)) (lf 8121016421) (lf 1053925885017407512))) (node (node (node (lf 73735) (lf 112158239719435) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 8412553061706957799468) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 5435957261) (lf 7822257240352062128152) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1026930672914726964) (lf 12819226791) (lf 12819226791)) (node (lf 14564384967) (lf 972878685991010346) (lf 14564384967) (lf 14564384967)) (lf 3162411)) (node (node (lf 1253401) (lf 1053928081825628188) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 8633977048683239768122) (lf 69823216705591) (lf 69823216705591)) (lf 122610177917086) (lf 3408225)) (node (node (lf 1319071) (lf 954865381221548072) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 1035944470581657684) (lf 127007486189767) (lf 127007486189767)) (lf 8121098281) (lf 85769423388683))) (node (node (node (lf 109961364504713) (lf 1053967664244621323) (lf 109961364504713) (lf 109961364504713)) (node (lf 102815948431523) (lf 918828889500385324) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 1720444884026638398)) (node (node (lf 14027202705) (lf 918817894384107544) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 116556688949300) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 8781587036667273412678) (lf 66526426882121) (lf 66526426882121)) (lf 3424567)) (node (node (lf 101715094446217) (lf 963856089681149980) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564833) (lf 1026922978078392378) (lf 1564833) (lf 1564833)) (lf 15369789635) (lf 3260783)) (node (node (lf 10805829789) (lf 109959216431144) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852041) (lf 117656200872022) (lf 48933703852041) (lf 48933703852041)) (lf 130857655943338) (lf 7516520455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995041803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 119855223881768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 1053968764695822438) (lf 129206509478091) (lf 129206509478091)) (lf 131407411994799)) (node (node (lf 112711552868493) (lf 9329164408) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020201997) (lf 981879285223211052) (lf 3020201997) (lf 3020201997)) (node (lf 6107586579) (lf 7453205266386399789082) (lf 6107586579) (lf 6107586579)) (lf 3260685)) (node (node (lf 83417800140907063963435012) (lf 83570937692184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 128650914381876) (lf 105015642841255) (lf 105015642841255)) (lf 52232909840411) (lf 3375437)) (node (node (lf 8043618172539877081226) (lf 963864884028997672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14295867587) (lf 1035937872975020104) (lf 14295867587) (lf 14295867587)) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1035930175722176523) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 900814488306352172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 8781397851398063046664) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1666396739890462770)) (node (node (lf 1695889) (lf 83571339755544) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 100063074762804) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 828755801064947750) (lf 14295916693) (lf 14295916693)) (lf 3293467)) (node (node (lf 14429659283) (lf 6862963500321660567580) (lf 14429659283) (lf 14429659283)) (node (lf 104466155454634) (lf 1026920779055136822) (lf 104466155454634) (lf 104466155454634)) (lf 8523604059) (lf 3408215)) (node (node (lf 87971467575444) (lf 7516618792) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026937276696379524) (lf 112158642733132) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 7584145481) (lf 85764591550471))) (node (node (node (lf 22541129293829) (lf 116555749425163) (lf 22541129293829) (lf 22541129293829)) (node (lf 2751782921) (lf 7527172396562072010796) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (lf 7986798679)) (node (node (lf 3288604689) (lf 837753102030815256) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 109959619084340) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 7969930285327948841008) (lf 135804653068487) (lf 135804653068487)) (lf 3309867)) (node (node (lf 48930482233353) (lf 819740902141902876) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 918836586081779770) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 6376071201) (lf 3375461)) (node (node (lf 12819095707) (lf 1035930175722176552) (lf 12819095707) (lf 12819095707)) (node (lf 963883583378350274) (lf 8412697199984778100822) (lf 963883583378350274) (lf 963883583378350274)) (lf 61030076801099) (lf 85770362912779))) (node (node (node (lf 352267) (lf 125352782102539) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 8043735273822407524396) (lf 129204361715875) (lf 129204361715875)) (node (lf 7583965261) (lf 8191120057635816423436) (lf 7583965261) (lf 7583965261)) (lf 3252619)) (node (node (lf 3422724115) (lf 8486457120597125791768) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 117655797940276) (lf 12550824099) (lf 12550824099)) (node (lf 5973385241) (lf 8781587038866296668234) (lf 5973385241) (lf 5973385241)) (lf 3244351)) (node (node (lf 7969822190145161560200) (lf 8486529180390187106332) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1450145) (lf 1053944575440011322) (lf 1450145) (lf 1450145)) (lf 15504007331) (lf 3375473)) (node (node (lf 10805813393) (lf 963886874261880872) (lf 10805813393) (lf 10805813393)) (node (lf 14564270279) (lf 1026940570264436826) (lf 14564270279) (lf 14564270279)) (lf 62129856929895) (lf 94567328546860)))) (node (node (node (node (lf 1597573) (lf 126450682724363) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 125352379449384) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416439491) (lf 128650914431082) (lf 120410416439491) (lf 120410416439491)) (lf 131407344681134)) (node (node (lf 112711552966797) (lf 774702701744554008) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 1026915281496997932) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 828753601639006240) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 117108525670547) (lf 819740897712603164) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577454263) (lf 8456699956) (lf 16577454263) (lf 16577454263)) (lf 1558295504352788506) (lf 3490125)) (node (node (lf 2214830107) (lf 94565516541992) (lf 2214830107) (lf 2214830107)) (node (lf 15369609417) (lf 109959619412040) (lf 15369609417) (lf 15369609417)) (lf 135805189808295) (lf 3408255))) (node (node (node (lf 11074084997) (lf 102263910498362) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 94565516607532) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 972878683709308936) (lf 114912724082829) (lf 114912724082829)) (lf 1859795)) (node (node (lf 1433759) (lf 8412490000317058220056) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 981886979388424244) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 909828290939273254) (lf 52232775721031) (lf 52232775721031)) (lf 3244321)) (node (node (lf 12282224787) (lf 8633850931400998748188) (lf 12282224787) (lf 12282224787)) (node (lf 855786745484361882) (lf 1053942376416755766) (lf 855786745484361882) (lf 855786745484361882)) (lf 69825364451415) (lf 3359067)) (node (node (lf 1302559) (lf 954863182198259752) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 963886876006727764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 6912811049) (lf 837755296490422283))) (node (node (node (lf 79791760605864921497911300) (lf 117655261069323) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 8633977040986658373676) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 7453151215494289850380) (lf 14027448519) (lf 14027448519)) (lf 16577781943)) (node (node (lf 10805715085) (lf 8043681219631762702360) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 112158239719476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571270) (lf 972891881070067792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309873)) (node (node (lf 14563877013) (lf 837755300651417628) (lf 14563877013) (lf 14563877013)) (node (lf 12819292335) (lf 954865383637680186) (lf 12819292335) (lf 12819292335)) (lf 193520355442720) (lf 3506533)) (node (node (lf 14966841503) (lf 102263037575208) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 1026938370301657174) (lf 1646665) (lf 1646665)) (lf 1630363545429098538) (lf 109960491499560))) (node (node (node (lf 1400971) (lf 126451891093515) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 954857687056285740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724066449) (lf 7969687075554907602964) (lf 114912724066449) (lf 114912724066449)) (lf 3514795)) (node (node (lf 12013707411) (lf 8412679151501408124952) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 119854284357684) (lf 3557072917) (lf 3557072917)) (lf 5973286937) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 1026906485403975708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630403) (lf 7896161336625625464904) (lf 1630403) (lf 1630403)) (lf 1876069) (lf 3391859)) (node (node (lf 2617548835) (lf 116555749425192) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 119854821408858) (lf 119310502125705) (lf 119310502125705)) (lf 69826572574799) (lf 981879286095626284))))) (node (node (node (node (node (lf 548869) (lf 94567329038380) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 117655261069352) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1035953267077333092) (lf 1663051) (lf 1663051)) (lf 69826438324271)) (node (node (lf 81000833945388945089052676) (lf 128650914381831) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 963864886311043116) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791167120) (lf 828753600833699860) (lf 114912791167120) (lf 114912791167120)) (lf 3227913)) (node (node (lf 12013756563) (lf 981868290106933272) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289702) (lf 125351842578484) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 119311441666201) (lf 3293511)) (node (node (lf 120407060603027) (lf 85770363666460) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 963880279473832008) (lf 14161600707) (lf 14161600707)) (lf 7449927751) (lf 3408249))) (node (node (node (lf 1597587) (lf 8456142859) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 126452293746728) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478226456714) (lf 6493920521460625080328) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7583965233)) (node (node (lf 385055) (lf 954846689523728408) (lf 385055) (lf 385055)) (node (lf 96768634421388) (lf 1053936878858616876) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569875) (lf 6494001601647080685604) (lf 14698569875) (lf 14698569875)) (lf 3178773)) (node (node (lf 702645114753925252) (lf 981870486713860124) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959775259) (lf 954863184614424630) (lf 3959775259) (lf 3959775259)) (lf 122060489244874) (lf 3375445)) (node (node (lf 1946329101) (lf 112155286732840) (lf 1946329101) (lf 1946329101)) (node (lf 15369674957) (lf 1026932872743518284) (lf 15369674957) (lf 15369674957)) (lf 1108016365720617126) (lf 900803497686532120))) (node (node (node (lf 11074183301) (lf 1035940071326973963) (lf 11074183301) (lf 11074183301)) (node (lf 126456052433063) (lf 819749698234925100) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465227) (lf 8781587002582412951560) (lf 5436465227) (lf 5436465227)) (lf 8523817079)) (node (node (lf 1140957193) (lf 83570937200664) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 954873077803057204) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881991) (lf 7453376409769309945894) (lf 122610110881991) (lf 122610110881991)) (lf 3260711)) (node (node (lf 117659959230610) (lf 900805692213329948) (lf 117659959230610) (lf 117659959230610)) (node (lf 434205) (lf 7527172404258653405242) (lf 434205) (lf 434205)) (lf 122610177982670) (lf 3277151)) (node (node (lf 6375596059) (lf 100063611633704) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 1026937271326900308) (lf 118210990497987) (lf 118210990497987)) (lf 8120999977) (lf 1026906486276390940))) (node (node (node (lf 900803498022609028) (lf 119854821228555) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532267569981440010) (lf 7896125292435443646508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 6272586616372495335436) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640414)) (node (node (lf 14026940553) (lf 900803496814116888) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 1053958868151468084) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401673) (lf 1071978769453793374) (lf 5973401673) (lf 5973401673)) (lf 3506485)) (node (node (lf 14563877001) (lf 8412670146501176623132) (lf 14563877001) (lf 14563877001)) (node (lf 1564857) (lf 981886981401952314) (lf 1564857) (lf 1564857)) (lf 7181492323) (lf 3506539)) (node (node (lf 2214797329) (lf 1035937872303685672) (lf 2214797329) (lf 2214797329)) (node (lf 48933166964745) (lf 1035945570495938646) (lf 48933166964745) (lf 48933166964745)) (lf 131407411765419) (lf 125353654517800)))) (node (node (node (node (lf 286739) (lf 100059182432267) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1053962166686400552) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 125352782200932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 110621361578709332299202606)) (node (node (lf 112709673787525) (lf 9329115248) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020251149) (lf 8634058105779951190060) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 8191264177221939052564) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 46731190542357) (lf 1035911484695953432) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308727) (lf 126451891093556) (lf 12819308727) (lf 12819308727)) (lf 119311374549144) (lf 3244363)) (node (node (lf 6862900449933387776138) (lf 900814488306286632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13758963907) (lf 1026930673720262728) (lf 13758963907) (lf 13758963907)) (lf 61029808136231) (lf 3506553))) (node (node (node (lf 872488965) (lf 100064014286859) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 8456634408) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921869) (lf 8781388844198808289288) (lf 44535388921869) (lf 44535388921869)) (lf 811091)) (node (node (lf 1187979) (lf 1053925882802274328) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 94566456688684) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 936849888569327652) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162395)) (node (node (lf 954848892909928580) (lf 85769960357916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 963870384271835190) (lf 105015911276699) (lf 105015911276699)) (lf 999919527894007962) (lf 3490133)) (node (node (lf 86322065875085) (lf 125351036878888) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964864194) (lf 1035940072535146572) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 6913040457) (lf 83570400100363))) (node (node (node (lf 319495) (lf 112159515148364) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 8633913990591875072044) (lf 2751782949) (lf 2751782949)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (lf 8523800679)) (node (node (lf 2214731785) (lf 8486340027006813945880) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1053952271081603124) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 936849889374634032) (lf 122609976631495) (lf 122609976631495)) (lf 3195179)) (node (node (lf 18143619751945) (lf 85769423585308) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705567) (lf 900822187572265018) (lf 69823216705567) (lf 69823216705567)) (lf 122609909481630) (lf 3440993)) (node (node (lf 12819112095) (lf 963872580610506792) (lf 12819112095) (lf 12819112095)) (node (lf 127008023060679) (lf 1053958869091172436) (lf 127008023060679) (lf 127008023060679)) (lf 7583899689) (lf 85771236016156))) (node (node (node (lf 1138699) (lf 125351842578443) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 918828890037256236) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 7969714092754625363980) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 918817894920978456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 981902372551442484) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 8191327255104513048646) (lf 66526426882073) (lf 66526426882073)) (lf 3522871)) (node (node (lf 101715631349897) (lf 963856090218020892) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416589985) (lf 1035930176393625658) (lf 12416589985) (lf 12416589985)) (lf 15369789603) (lf 3285391)) (node (node (lf 10805829785) (lf 1026932871938015272) (lf 10805829785) (lf 10805829785)) (node (lf 5436416009) (lf 8634103167064992415834) (lf 5436416009) (lf 5436416009)) (lf 129207784521898) (lf 7516520459)))) (node (node (node (node (lf 1138821) (lf 112155286732811) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1035953265466703912) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 126451891175526) (lf 120410282221763) (lf 120410282221763)) (lf 131407344877774)) (node (node (lf 95118293049477) (lf 702645107438092312) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 8634103141776224976940) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 7969714100451206758426) (lf 14430150867) (lf 14430150867)) (lf 3293453)) (node (node (lf 83418980732527781374738436) (lf 83571340410904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292339) (lf 128651317035060) (lf 12819292339) (lf 12819292339)) (lf 1558297154224275530) (lf 3391821)) (node (node (lf 1286173) (lf 981879282806915112) (lf 1286173) (lf 1286173)) (node (lf 15369609411) (lf 1035937873511891016) (lf 15369609411) (lf 15369609411)) (lf 135805726941383) (lf 3416479))) (node (node (node (lf 2483134469) (lf 102262098051083) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 981879282806980652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098199564) (lf 828759097586614280) (lf 182524098199564) (lf 182524098199564)) (lf 2023651)) (node (node (lf 1302667) (lf 7379472332187444281368) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 100063611633716) (lf 7449468971) (lf 7449468971)) (node (lf 14564368533) (lf 828759099599880230) (lf 14564368533) (lf 14564368533)) (lf 3391773)) (node (node (lf 12282224793) (lf 7379472334386467536924) (lf 12282224793) (lf 12282224793)) (node (lf 104466155454618) (lf 1035927977370370102) (lf 104466155454618) (lf 104466155454618)) (lf 8523604055) (lf 3424599)) (node (node (lf 87971467575436) (lf 8053489704) (lf 87971467575436) (lf 87971467575436)) (node (lf 1026937276964814980) (lf 8412679184486756958292) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 7584145449) (lf 85771235426332))) (node (node (node (lf 22541666230281) (lf 116556286296075) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 7822320301741961707564) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (lf 7986798647)) (node (node (lf 5436088337) (lf 7527172385566955733016) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 954875276826345524) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038151) (lf 8781623053369664536624) (lf 14967038151) (lf 14967038151)) (lf 3178801)) (node (node (lf 10805780629) (lf 8043618171436002656284) (lf 10805780629) (lf 10805780629)) (node (lf 12819325111) (lf 918836586618650682) (lf 12819325111) (lf 12819325111)) (lf 6376005665) (lf 3391845)) (node (node (lf 14966579355) (lf 1053944574500093992) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278210) (lf 8486484176279750525014) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 61030076604459) (lf 3489988619))) (node (node (node (lf 614411) (lf 1053968763756265483) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 8412670155297269645356) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965257) (lf 936849886958714892) (lf 7583965257) (lf 7583965257)) (lf 3318163)) (node (node (lf 5570207763) (lf 954846691403137048) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 117656200593460) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 8191327260602071187536) (lf 66526426865737) (lf 66526426865737)) (lf 3277119)) (node (node (lf 1269787) (lf 8634103132980131954716) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 102262635364410) (lf 104465954111648) (lf 104465954111648)) (lf 15772442819) (lf 3457393)) (node (node (lf 10805780625) (lf 981901273039798312) (lf 10805780625) (lf 10805780625)) (node (lf 13490512009) (lf 1035947768579670106) (lf 13490512009) (lf 13490512009)) (lf 69826572574827) (lf 837764098019508268)))) (node (node (node (node (lf 1204363) (lf 7516618763) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 125352782102568) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 128651317149802) (lf 129207314800843) (lf 129207314800843)) (lf 131407076245678)) (node (node (lf 7526974222789667537028) (lf 83566373699608) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1035922479812231212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 7969741125347505913888) (lf 14698602707) (lf 14698602707)) (lf 3244303)) (node (node (lf 86321931657349) (lf 837755296490520604) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 837769594302578742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245066955) (lf 3178833)) (node (node (lf 15944730714125) (lf 94566053412904) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758963845) (lf 109959619477576) (lf 13758963845) (lf 13758963845)) (lf 1108016365720846534) (lf 3441023))) (node (node (node (lf 1122437) (lf 1035937872303685643) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 94566053478444) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980237) (lf 1071957875511640072) (lf 13758980237) (lf 13758980237)) (lf 1859763)) (node (node (lf 1695903) (lf 774702706844860440) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 1026922976333217844) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856315822162) (lf 936849888703545382) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3277089)) (node (node (lf 14429905043) (lf 774704905331245084) (lf 14429905043) (lf 14429905043)) (node (lf 483381) (lf 1053942376819408950) (lf 483381) (lf 483381)) (lf 69825364451407) (lf 3391835)) (node (node (lf 2214846491) (lf 963870381587218472) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 963886876543598676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121098341) (lf 837755301926486044))) (node (node (node (lf 79791760605869320014209030) (lf 117655797940235) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 900814490990870572) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 7674512144379207122956) (lf 14966989007) (lf 14966989007)) (lf 16577650871)) (node (node (lf 11879456909) (lf 8412616101106624823320) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 112158642372660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 999913478834339920) (lf 1777753) (lf 1777753)) (lf 3326257)) (node (node (lf 10805780617) (lf 900805694897848348) (lf 10805780617) (lf 10805780617)) (node (lf 12819292319) (lf 8412679170193105797178) (lf 12819292319) (lf 12819292319)) (lf 193520355377184) (lf 3359083)) (node (node (lf 1318945) (lf 954873077803057192) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 1026938370838528086) (lf 48933703852103) (lf 48933703852103)) (lf 1630363545428901930) (lf 116553870016519))) (node (node (node (lf 1663115) (lf 126453166309478) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 954857687458938924) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912791199944) (lf 7453205263087864905748) (lf 114912791199944) (lf 114912791199944)) (lf 3547567)) (node (node (lf 14161191059) (lf 963853890657894424) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 119854821228596) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8120901657) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 1035913683719208988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 954873079682203720) (lf 1663171) (lf 1663171)) (lf 195719848542244) (lf 3424627)) (node (node (lf 2885984291) (lf 116556286296104) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 119855224062042) (lf 14564335817) (lf 14564335817)) (lf 69826572574767) (lf 1026915279751708683))))))
set_option maxRecDepth 524288 in
private def p29460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e3b787468e771dbc39d46bf8ede1afa00ac795002918d63c086348ce71dec31a40158ce60052337c66f00291af6067804d0d7938160278e049c57036c01c80649ab701f46ad4d5380fa354a6aac07d1aa938a60758d2c884701fc21140a180f20282212c07f084910a603f8428850701f4141427b80fa09ea13ec07d04f909fe03e827e850301f4140409f80f2027a684c07b1a11064603d8190831f01ec0c74d37870a34da695c03d1a5505c601f81709c4f0b446e14e2580723712711c1cd02c2050a35ec6bd00b137960e681571b3536962bb802a98ff07340af814298db31b40cd819918b931b6636819f18fd1b6615780d505b11b3e36c86ce9b2700e406d8da48df315342a786f5893e14b2364c7490df11b166f286c886ab0ae40e283291b260d5436287830de91c4e37d87129a9300f46a44e0f8076383a357c7930d5d388603880cb052200dc0424e1f839a0c440a14e1d839a030a70dc029076d346e01f8d1a9c3300f403446a188d216a2056c6a10159385e01e816e9c2b03b422e80c29c2703b4708c45f0185383e0ac80648d5b1dbc3564e0d87c6382e31284789c131bfc3414e0786f637c2360c6c1015938161598d929c0703b4381470d8f2a1c32381c07d057e030a213c07f084d1a6e02680ad0d361e4c341805d000a08ba2a0c6650a811a7e056869b0d3e1e4c3c186830e06016c00383bc885701fc2154e01944628a43008a2e9bff0b040614dfd805e02226f7c0d1089e37ba6fcc447009a0dec6fc4dfb809a37e61f183be9beb37d40564df78e3e11e26fac69f0d0e0172352c6a5015937ce33283549be3175c20847218d0e1c826f7c25d07d219d602686749bdb1a6c056422f845e08da3bec7970efa18d26f5c6870db51b0636082388def1dbc37b46d58e921b526f4c1db099205126f3c20505451c2637d8708988706c46214de58e921ad26f1c0430536378610282248d3b1a7405646bd8d7a07a26d0c2031b41377e19f8b689bbb0134063808500b6376e343869284c30ca41304dd9892214cc28c4dd7891e12b26eac07504c11bc63cb86f08d331c9437d86988d2f1b543a486969ba707cc0da4dd1858209026e7c73f0a31360e24784f91b0519f633e872e9b9b0b043bb4dcb8f3a1cfe3cb873e8913157424486628f131e2c3c446a38d4602b2394c7970e51372632885370cd5371e0ea83608f331e6c3cc8d7c9b8b038c0af80649b8711840614dc188da153249ac33f126936fe0ec830f02851b363c986cc9b7b08042c7823a9b771e0c36246bd8d7a1a1e3c186869b7302fc1b04daf8d9e1b6416d4d3d807634f2348c7950d2136a66c782da9b4f1e5436746c19b521b1233bc04f1b5d19c636086c90ce219dc34187071b4d36de34f80ac8ceb02b434d869f0ce219d434187031b4f369c02e4db58f061c0a6d9c6c90e921c1a6d8c4650aa136be10082369b5b021416c86910db31e5436c4dab80fe116c0614da98f061a7a36ec6770db9369e00383be9b4b05340324da380b236360568d8d0d053686166830d04811ace3b786b29b3336643604d9f8f261b02358c7950d611bfe3c986fe9b3b02b435887950d39064e03d81929b3703e40a14d998f261a0a354c7950d51364606a8d909a6b01fc69a4d978cee1b226cac79d0ec31e5c3b0422f8d9202b433b86a2844f089c00d822e832b01ec0ca4d93840208d20cac1010329364616c8d8f815a1b5c6c6c7930d35362e05880b306c1362616687778406090233dc67b0eed361e00e80290449348601f8d208ddf01ec0ca467f8cfe1bba6c2c20d041e190a6c1c4af1b031cbc331867d8cfa1e3a6bfcd730d031a043cc4d7d8c8e19aa371c7970dc51a0634087850cc535ee2fb8cf89af3191c3314d779a7200aa6bac72b095d35ce329866a8dd71e6c3754d718ab635be39487970e9935b60f88d6b824206d26b4c4910a31359e24b85051acb048425c4d63891e12ba3bfc77f0c691cae3c5872a8e7b1c9c376c79b0e7919e633c86ed0609358631a87410f161dfa399c79b0e65357e19b833905ea09f26aec025004e15ea6adc213059609f26acc1f5012606da6abc65909d612fa6aac2c904f5354e163827c8eeb1e643cd87749aa3156c244c7890f161d3a23fc47f016a12226a7c48d0959353610382050675352e19b833b00fa0814164827c9a9303940324d27870a349a6a3c07f08c60e142154c4382ae03e40934c4196de16ec4ec43eb87d631141f08c4287d70fac1f28c409a8b0b6c6a1c6c10f261b5a6a0c46903b6135c2a446f38f261bca69fc0b5017e07e269ec0e302d6019a69dc0bb005534e610382090c8534de23183d49a6b11942154d3388da030a698c5350abd34be07181cd02be07e20b7c0e302de01920b8c0e302e2100c033412982ae03e40944d2d88be121a695c0e500d134a6162861e9a4f01fc23184229a4b07440fc4d1980fe0dfc68c4d2388ba0fcc2a5c37d07ad151e2a580bf0a8d3486073840100d1347e0e8845f0a99347622e83fb07ad346e073840100cd346621d845b0845345e32684ff0cc5345620485de8eaf1e5c3ab4d13809206ea688c4090a39343e33487851a1b1e6c3cc4d0b8c9613bc3314d0982120642683c63d0c7216942cf8d05859e09025dec4e909e62ef2681c64d0cc5340624d849d005533fe10582c7049133f629984910a2d) (ReplayFast.packedGroup 6 0x11421f884786fe0ec241fc5350ab91fa624c84b8835306a43f4886a8f931234219c729095906a603b81a90f0e1cfc03987170866214c753886109e61e1468687610e52220403a84ad091618bc41f88471d7a1f22767c09d031206e275ec6470ad6106c2938ebd0bd120fe0d487870e2e01dc0388436886701dc03883a1074e20fc4238471086506a676781a89da71c5c3a6475f8ebe20d2767c8810c8e198c27983a110a53af62f9885b8a62199a0d4c8810c8e20fc0d4866289db18f42c1804b07020ec20d4c1a909be13dc276885310b6328624b84b88fd3171c3f4487784e20cea41ac5f70bbd1eae2b585e883531eac42984f302163b3c08581a90f56214c27988351da2218403b807100ea156c2988ca10f0e1c5c3948761095e18bc21a85e1108e21dc754c41b0a4d328644087ab10a613cc6bc475f8ebe1c5241aced110c22204245849f095e216c394853710391eae0d488810f56126424b8ea910c2216c39f853509d220763a6855a8f573af40d488810c8e048440e87ab09fe198c3c78751067e156c41a85310a6a218443cc1890a5106a60d4885310f213a427f885b0f56359c75e4c7386fe00aa43cc1a910a62204037807100ea3b4c43088790a6214dc2ab885b093214a42938049096e0dfc07d802b194231cc63782110426190c32f8de4994303ec1bf8049035e10fc04f80b1016a03740c7842504f2328276ac56f005521e6440864710f2198a769c8810c8e01cc03b85351d5e146a43cc7851a1a199c31088789d8f14d428d4ea980e601dc24584991d8d06a608584f303521d3439484b28353042c2798ed110c206a47548ebc9da301cc03b8ea71aeb123c6ba87409d533aa42ab81df09e622043238189036e0104331810b1102191c037807700ea1e1c3c287290ec23434257866b091618bc1a5852d066e03f417a802b08421f262f08876835313cc2ae88810a6e216c29a886109e6191c0d486b78f0e198a0d4c49f0a62042c03980710d6e06a43e4852903123aa675488349d9f1d343a787290f1212bc31686629d9b15bc2b6802a9d9711bc2ad4ec98932149a763c51d10c13b1613885ea9d8715ac2c14ec184e20cd275ecebd0f913afe38d87429d7b0d1c40e4ebb840a09f275cc07700e23aca75bc07700ea3aaa75ac7890ec53ace23a84349d633764757c7411d5b1e243314eab8aca1782754c33f10390cae176834d06553a9e247851c9b8f0b241988dc69d4b013c3838db51b2e36dc00582369d4701dc22987529d4301e406e80c29d3f00641124e9d9ab2030c03c81b69d370df41fa83d48d7707a435d80849d33011404f4e978d221c0274ac37b07d23a4e1df8e919c120172747c1d101d63842746c1a501093a2e2b885e89d13382402d4e878072027a63fc10118fd3a162a1849f0a4d3a0e0e98101031d3a062908d089cff02d40598e310ae2187273ec6210b0e182a73dc15b028539e60a1814b099205d273bc0fb039606ac0c74e4186fa135c7204193831e064c08485269b5f0a1c0ff8dae9b4b15e46d24e758b22165c32143898af6190a1c3c389070e190a739c709077939c66cc82369cdf37bc1d84e6d88ba0f5a735c7690e82145a734c48f0a2d04561a281149ccf11a41ed4e65833607a2731c37d099a38f2730c1d90185397e6ed80869cbb076c0a14e5b82ca352272cc2b71b6d395e289817e9cab0ca415a86af0d9a395400782669cab0ca40e2817a9ca70bbc19d4e5186b6030a699c1dd1a65393e30f861d1c9b15c42f74e4b81f2052a713c1d91c4d39260a2802707a91aee34886ba9c8f11b47184e45855a1624311860a9a670b446994e438ad617ba720c46907a938fe201806a9c7b11741ea4e3b88ba120271cc52d0aa138de1be83b09c6b00a41d94e338ea61a94341870900ba001c1de4d45855a16243118d45046d37de3a98df69c630b4430f4d4d9a9a0892717c7490c1938b626481489c3f0df41ed454b88d6152a6f6c0d107da37b2706c03d00c9381e0ec8d9a9bfb0b4423580c29b5f0aac6d782628e731ce431a46bd837e066401886bc9bf7038422080a09be30df41da4def87060e043214ded8c4a113423c4ddd81c605ac01d80649b7b1d442ad4797819600dc14887969b670cfc08a4dad8cbe0c7a3cdcdb3077d1e5e0388dac845f013c11746c1809e1b023cac0d91c191e4e03b8dee8ce301443384355809e0d52130c07504c11e2e15782de8f0701dc6f8478180ee381a2a0c4590a811dfe0288dbc8ef701c46ee4779889237ea3b9c0711bf90176026805c80b3013402c405b809a016a02fc04d00bd05ee039817a846b013c11a408980e20222131c07504c505f6039817c82ff01cc0bf43c180a20f021dfc051077d02160388084881b01dc20643bd80a20ef21e2c05107890f0e02883c28477013c11d4237809e08da11cc04f0471102e03b840a881f01dc207408780e2021a3b8c4750861099e03a8266882301dc208426580ea09923b7c1611c3d1da63c5877e8e6f1e2c39b47598f161d6238bc7970e2d1ade3cb86b68d571e0c35547538f2637b2337c7930cdd1c2e3c987688dfb1e4c38546e98dfa1ba23a8c7530ea11d163a987448e731d4c39c472f8ea61cba38ec7530e391d963bc87648e371de438d475b8ef21d6a339c79b0ce51d7e3cd875e8df71bec3b947258df61c923a4c7490ee1)) (q (ReplayFast.packedGroup 6 0xcea81dc0b3016a09f40148424a07311b481bc2cb018540d623484c71d3540ce23a855aa06318ec19a4d0b868e1f2a33ecfcb0cfa342a817c189202d20161a28804a05b0bbc18f502b9a1a1c52814cf891bc918ae31585e0a04f0b041234f1b804a0064115469f8d3e00040068f1aa04b1d4c00683bc9d6b3ad433150238c7e1692725c1491c9605d236cc2870db13a4e23382cb0bce186a338ce930ce1408623681dd0a993e9e1008fa6992f011c0974c6f868e0d2451f4c6998d231bc64b501f8caa192c3288c1aa037170480d501d8b8216d42e58c04972319742b4859e93cf2e442d985cd13cd2e464f685b7172d0fae5c883ea99d70cec14b8d4a97230fa467549e5a0362e442e689e4a037173c2e58a1c9e4716ac2e085bf172d2e365c88f2317193c2e0178f0a8d6b042435a4e8781b63a1a80cc2050451405e24c8528a02b190c6f790138aea00aa808cb09201f0cfc5b5500d86fa38f2805c33b06c140262f388809aa7082c6a94f0b818e3c2c02c4dc7861e371a2d3c4650b4d401e0808dbea00b15dc20c85e89cf703e41858e7a8c33080c12446178c2e030430c500384e20a827ddc58f1f7540060d6809e9fff123c2194ffd8d02199a35dc0c90d753fee254864298d306940cc8c689ff311042404ff7887612027fac43b1a321fa41d84ff38d161b7416c4ff1834a3fc200ac075040200527f8c0c9010d3fbe01a819f022d022614880889fdb192c3314feb8cfa12b27f4c201045d19de15986769fcf06247df4ceb87de0fc46754fe58ad2160a2d3c5230a99168e2d386370b453f8e1f78c389fc3149c0c84fdf8c8e199a7eec41b0bd13f6e25d854e9fb30dec2054e93802600147494e979d2e021a7ebc111096537ae6f582da9dbb3b743a54fd58cd636f66de87a29fa706240da4fcd9f9a355a613cc2704aa32127e8c251049a32b27e7c5690b493f36399874a9f97044476d4fc9803609027e3c6890e0a0f8c1de800700b53f16156822e8ce319c411b4fc38c7a190410a4fc185063efe17783369f7b07f47ddc2bb046d3ee601c80db00cd38fe01f8e3e9f6f11ac1eb4fb58c2615c42cf4fb3887e3ec61bf84229bab03cc0cf817c8dab0ac40658db68d6b148437746959b0a0902001c32905121a540bd8003001e375234ac6b50d661b5434a8261000a02127d7c51502fd37ce0e482bd1be537561558dd49f5b0e343214fab8036049a7d4c15702893e9e159823a9f4b0414269814a826306bc0984fa388263a127d0c0db00d13e7e23385e3071a10927cec7650e853e6e24b8f998cbe190a7cbc03b00d53e560e78f089f2314d47c8862f0c5a3e4e2ed8d950ccd3e4629a8f8f9dda3e127c6c1b7036a01040504f8b8e3a1d72423c5830096211a7c4c65f09b93e1e20a84429f0b14d428b4f838bea159c2ed4f81813a0a8a7bfc393074a00aa726c07f00fa39327beccb5197a175c6624e7190fe16dc3f947eb8b9a16cc3f548138dc60bfa3fbce7100b91fd63fa88130fed3dee03f807b0a553de601082408feb0d0419f87f49eef01e400b807d004208ac1524f7580f201f41514f7380f201ec0dc4813868a204a7b8c4090a2d3dbe27a8d629edb01fc03d8f68860b19641824f6b881217827b4c4990a593d9e03c807d05493d9601082249ec700bc02c4e95889e3a527a9c017004208aa3c8c5c70b7e1fc233cc6790f3d19fe182867f0f211efe24384428f773d4c3df8343067e1eea7b0c5350a313d7e03f807b0de93d76017805b1bb61dca7abc1f3036d3d4e03c807b1eb637940dc47bf9ea61efc7ab8de51eb701e47acc07b036d3d5e00f80b702863d4c3df807900f607cc0d94f558ed21e7a7a9c347102531be0cf8c6e9ea30b1c10582429e9f0b047a24f4d808a0282108c2110426190a7a5c64304260cea7a4c5331e8f1cfc3a6855c9e8b080c1214f438a9e02c42424f4188a60dec2c783c49e7f163c1e14881910210aa79ec07708a21d4a79dc2b9039236da79cc0411e6f037c14c80a0831f0754198818e9e6b193c3344f3381d23cc60e780c29e5f03a4796c1d101853cae15f82971e53081413d4f2781c63832792c5c50b7e2e52791c5b30b7216b45c747998f321e12790c48f0a313c7e24f88789e3b15942bf4f1b9d120ef278ccdcb0a313c5e07580dd18bd3a4622483e31d220f0a78ac5d71b5d3c4e0178f11885e021a787c3e3078537561448dd49e1b011c0964dd5810a1a5c6ea47218e4211e2785cddb01093c2603e82c901853c1e16682409e0b012c0154f0383fe0a346ea4f018cba190a77fc0b50166187204ac2e5012a0a8a367c2ab05b21b3c6ea4efd855607fc14382629df7115c2c383be9df3030405a8243003601a277bc62505bd3bd60e9810102950ee623183b89de70cc46aa4ef18bba3bbe1a5825f06693bb63a287a30e861d942fb85db1dd718ac333460586ae0bbc19a453f8a7e18143334d7f869a35fa774c09d03753b9e7738ee9136e170c5844ee98b9a16fc4d74ee796323b964da85c7160d3b8e04f82a29dc30b0c1b04edf9db614dc3938edd9a1a199a76dc48d09c212ba75ec48d1d793b6627085371b92157476bc7510f453af62708dc9095e1cac3cf4881893e14a2098c0fb031d04ae0988019025521f62fb866890d70d2c6e4486181c212121dcc38507ad06a60d4887c875f0ebc00e83b890a7) (ReplayFast.packedGroup 6 0x2b6c57e8b1315a210248964acb95962c042998af6959714dc29a8aee958b2b14564913d15952b5656791290b962b545629137159544a656d8afd163623145688ab50a6a44a28aad111036a06e400d81f50141454e15f915181be0b9a8a7d14f0b9617344d2514f936a1744568514d8b9a16ec5864acf959e2c4a847cb1515fe2b74204908ea2970cdc19c807d2281452603d807d0671236e27f84e909f6236a8a3d141005645160c29110a2872a4c6ec8a86a2830bd417b802aa27f030405a82e6a27b11d4204911aa2770afc13e513384be0ce26adc3351ab6190a52aca55223b12640c4852d205e119488e512f8bee11d489751299a2e11c46a8511d874e412a778c5f71fbd29568948ef1074e151c1d0913314aa4474873912388123e441a28aaaa23b0d145374a55875a0e841cc8497226a0d1452a84091f22448c40385690cb6447289cc2f50ade190a89bc4091f2144ce51d90ee9de33bc4894d0e307420d1455685cb14c5446e299881d19f93bc6778911b2266439a88ed129223944ce1d383452265446e8778ef187420e9c88d847f14763bc489ac3451e6b2a442e58a5a9de314d41a28a5508123e44679847114bd295653685cb14a93b4e2b386011de23cd25c1c4311da6156a470c4ff09f62e0c6b388e0a2672aac7c8840914dd4386316834b0bba146412f90e0a26314dc274912f9b7a3f7a896c47119e543d609090f4a2570d5c8168321028944a617b8642a24f16942d0912588d60f5288dc07f223611942d3854d1abf02f40ee8d5ea24714d47c890f9153d446e817911aa16f124485b51218216447e0ef81b4a08f41048529046a23b00ac17a9014a1af18141ab90d68e6f1cdc3a04a3b868a28ea59fc6470c9a2cfa88dc3a721ef0dfc2144a3b954a172c52e494da1ee28ec4a64b8389d213ec5c14bd58a6a2f5288cc65d0aea190a88bc21f043a267a88ac3471301444e6a98334a2230cec19b82c904f9443e238855aa21b0bbc7cd510b8c7e0cd2637cc6f12a125061a389409317171c4c551098b8e2682883c65b0c85441628484b8a207197480a51018a6a1d043cf8ec7211b42346be50498c0241246ca8f34a1ff0d1453f50fd868a29f287dc34514e943e68248d9521d524ee1a3893aa1ef0d141a3893ca1eb07cc0dd50f38c7609042d450f1822212ba877c345154d24e61a28938a1db1e8c875c6010c9e199a874cead0e3210c2873c345152543961a28a9a8d6f0bac3be86b695170d1454550e3868a2aba870c1770671437e174833aa1bb14dc333494b8692252a76ac58307563b52852d0c90826062482085290c820cdc21f83ab036e42947ca50db8a4a190a86cc3451629429604981b7214a06e286bcd532059435658e8601161d434e32d83cf09b93e2e21b8f8b0afd434653c834515cd25061a289409f5b0e2c7d650498ace18042ed5047a08e412481d8189036e06e40f9812ca19f0d1453c42958ec61d9c3ac871d1e3a0a5421b493b868a24ea866c2ef06ae0cda51dc3491475411e0128027208d432e021809e86070d2c3758302a193129c0c6852892cf0d1c4b350c789c22f7a862c65b0b3d430e58285c7136543061c28463084942fe3208336a17b0cd40ea8190a1770d1c19f87bca17301fc68084b906fe047401550b78a7a145a85ac5bf0b8a2b42464c8c91a2e2ae2639c07f18e5237e27d84ff11bd2f5629b8bd4a167191c756481d8e7e2072858c33f16b942be17582fea15b11f406150ab894200aa6c1c1111b05423e8478b18a1530ccc32141eb83d6030a853c5c7135942960f8812ca14706040db50a1a10214d43a287a30ccd427e1a189488ebb1cbc3ae451d9f3a147284ec213040a160a576cae315da2b9a7c1c6491d6a3e0a84dc64709e63abc84050998c7a18dc26e50678eca0d2c833509783a604040c84acf8b962b3a84ac633095d424e0758486a123119c30e5089868e260a576d08915d9423e57f8f91163942361a58177066d35d66ba9080a117193c2fc8666a1133e445745087868e25f2842c5f70c022f2a5bec4e909f62df2841c73f1f0942062478f84a0ff00ac17b907d8946190a39ec48f1d4e1cf4256507b8a6a2fea83cc0d91bed41de376874aa0eb007411550739b0212ca838c4f3096541be17282a68f331e64331506d8d023722835c8350bee41a63b290678f4219a2832c5f91e69418e3978edaa0c32b041a1894ea0bf13c427984e1170d23c627488f0a0bb0814115505b8596187282ccabf0686252a82bc4f309c22bd282ac4f109e62b4a829c7510ecd000e15780029aff194c6bf4e7983b639e2804c46720113f1e0698fc68dab01c436a505181b23bda79dc04f1e753b7e3288ede9e87117c7a14e9181a63a4273ec4571cf935161298d448f2b11343ca4fef81e63fba044c0370111005602780149f2317dc7c84faf838e3eba79fc4571e7d3c962d68f249e670b0c799504f83a2153a826c0ed05cd3a3601a8e8c8d7b053c35e4261856a09823c5c0d50f151e0e22987828f03113c3c04541839215023bfc2b70efd1dee017877a8b4f075c2d34ff1806a3fc27d4c1cd1f511dce06387728d6b075c35a4fa180723e82740c1d71d01356e2f28d5aa07740ec82480a0a0970dfc2124d3f82c634fa824c01b003a411e13e80c1084941162c78670a08706242955041831240fe294903d8c82))) (q (q (ReplayFast.packedGroup 6 0x290c29890cd148213cc5248a710d022b7c55c84750c9a3542340c6470d023bc2538d0cd15b22cfc53a4a498312415458d86470d022c4c6be90eb1fbe0d2c5248b0c94832ba42e689a88abf0f4c46082fb03124334521853114820d1453e8aa714de2abc5558a4708ea29943ce87a30e2e1d442ad855f09c2077c54381b7093e02042968407086929962fb86530ccd292619c83370be6354c320863b0b5243042964a4191820bec0c48a430a6243341e9834514ca13cc5358a811482193433187850f1e34343a88ef10ab611d45384a41948244bc5244a8194d641545228aad0c9a198c3c28d0d1ae63f7c875834b0be62a7c19c83371aa618ec2d04a6b967e2a945358a7588ea3542532ca7b0b9a264a52ec4650849290e0c490470a5523262988f1e8607097c2ee42fb85f60c0c35dcaff15fa17344d6430385f60c0c1e9908e886715a453f430387a61aec17d88c11486297427984330812417c58d847522362bdc7c18b11079e196c18185690b4a43143a08d53059e187484887890c0a1184464850719e10c0e2798f831622196c1e7848f162e145c0bb853120aa433455c864d14ca169428382311aa6232419d83390f0a0ba4181443389e6123c56f8adb0a6a17dc7ef84330f3929764608aed15ad290e5738ad915f6123c2798b1308ea156c219874c917704447b7462b8cb6297217dc3d305f618ac87347fd9a0a4312315c34514de18ac5574673879e1012315d123154d0bee46086bb0c560d1453a8a8f05f6290c32684f30cc61e1468687870ec21ca42199071091a2a04317848b152a1ff408888bb0a0e19cc5468569079e196c86284dd02723702339c6010bba19a412f834b06720cd40c282f51efd0bee460834514ea13cc54782ef0c0a2a5412f8d530c8e0bec245862f1e022a343008eb50bb90bee32384f30cc60d141ab87870f0a1ca4257811105f622ec33983210ace40b432e8a8c8e9f081489d462b87a61d3c1a284f3091e18ac8968ae30812426c524864d1fd6198a571c4f3167e43ea551cfff0f0d18ae1a284f3091e4334302817704be2cec5548a71081234443a087431d5a1d943154a7f879e4312534c25f21bd299682a83cf0cb6169426e8d532079298e2988fde94bb0f3c2d2474f8e9e2304867840921fe3e4452dc34514f51d3e460834514c91aee1e98ae315460f4c35d472d8e361cb235dc8c1032e29fc1a286bb15262a9c5378a6121fa2aba35dc34509e61d3c5218a5b14d22a5432684710cc61e1c3c787170e521d4421c90710ab6158401a81110a761aea3a7c4f3068a44b43a78a4914c62aa43268471081243a23a7c4f3068a191c84d85351d5a10243a7910f14b944b624784f3068a29045388a6b05d6193484d85351d5a198c3cf87870cce17543be50fb9b02375a53fd0fb068a29fc5328a7d14ae191c29a84fb08e235466a8866295472a8c1e98ae395c6453c56e8b1d15a62bfc58a90fd881211c48408f359d7e10c258bcb011d4e2b7c2048b1695c7230456b8ae315ce2bb62048aec95470f4c55188c121fa433479a817706422bbc1a28aaf15262a9c5378a610a6a44b283bc1b5037203740504aa387a641dc46090cd02ee0bbc5514f358c0a354c866818503020d5c816865f028a07cc1bb82bf22692a8e1a284ed1e023cd459d8a630b722a8a59dc4f31675455e2478d10a26b09f488ec01b00520ec259dc647167541de46083d3219a05dc1a28a7914ea29fc5328a570a6a102423884fb20ed1cf6204873c9e0315a4780505f8812426a59dceaf1603123c7b04aef89ea3a721e9c3d320aa0eac6a6858294ab194c3344727a1fa2baa1e9c189075601ec59d905f072e2bbc302839d0b0644746c4835907a61c9c8a78b1916022b4a393c189073a05dc4608a55226a439c2478726a26b27fc5e885cf1701295659d81890756417c03d839715de18142c1911d1b120d641e9839d14aa455a1e9c65b0b4a16846a383d294ab295427986630f0e1ca46eb9134a2af23048ab43d387a6393a393c72709e245661a28a608e4f12b4393834521c61bb47b08a92a2af0d1453d85cb14ad44766f08225214b0bd419a505f80f615bc2b69146a0ab18fc2b79110958f2b1c56984f115d52b1e82a84fb158d3a7647284f111f12cee59d818911823a746af854f0176104c296839707561904253802b213a0cea818cdc91ae62cb26afc0b71abd3a76852904296fb11942a747bf80f201fc05780bb0f7d2cee59d8e9d06ae2df274ec3ab072e40c4577913c96fb0e5c1d58b7d20be01ec05b80b901763a7282fc3ab072e2bbc8a08ef5067540c603d914a96fb0db40d5914a958b417c5be8ac496770eac1cb8f7315de2cec1b6903122ad2cee59d911ca2af23047b99147004a12a489c513da2820cd2139c21504e6030a88ecef503692cee1d5839705de18145648aefa13a451a56ac34522852b3e1ea85a2959301ec0109110958b2efc2738b8094ab191c32686491675230688e8a55075a0e841cc83a70852423c56284971ace2b2456a84ff09f62302564d0cd0cbe01ec89c9146958b423c23f854715962b245778acf0b962b1257dcb170a6a2bea6b6c1211ada3d340dc4ac9959213ec2738af495932b4c2748ac8903b3764299881ca25b10242389076a253159c2fa85dc956319343258ab0a0ef156c83b851a9603172c2da8b0e95df) (ReplayFast.packedGroup 6 0x123c0f981b50c6a042c831455f89d2157c5444a938bb63e7428d473597061cd4139834515262abc757912314dd2e0e39a82731e96423a3b4ced916311cd639a827304fa0bbc17b82f50c8240bc0c4852d0a6215142a18ac9024a2e0c20385311eda0d1485c802b09be140c20b8a610ed229ba5c1c4070aca2adc58e90b91d7a137c2818add15a61da62388b828e6b09cc2b2827d05de0ba43208cf1191e291c5438a930cb214cc248877d0ed21cd43a08d5722862c4445f4c8f84fa0ba4177856504e619046788345156e2bd432c8aff0a6612443be87690e6a1d046ab8dd9118e2c460bb81211ba52b260dc843f20952a062b9901294cf084c5404a5983120cda45ccdc10b3d1d5632d90148abf14d427f84fb09d2144c2af854714b222e4090839b1ada0e44533842902ee10243aa82fd191d09f6659827d0b7e171c53dc34513391e2629a86471ab6122c2478a7b0cc614d456487870f0a1e243b08d0d22023b4c6be8409153e0d2c536865b066a0ea41088b110c85356e3238d598a32198a6a5c48f0a331e1c3c2873f1a1a423428c4d0f94862bca659c27d0b7e171c4da4ae195e623142488f8a851f1e641a5833702ee0a3a3ccc6470f312b562e38345132d2a9e6e490b30f3d29ce274905715c1157e27484f314e509f617d82731a96144c2af849715aa0d5c30290cd0cbe089c0c082111ab609f4060854d1abe14d46878345154e267c10e8cb30bee2aaa687c9b70b862c6256ac4971abe14d456a8d0f02ee0d1429a8aa7148e15943298d5904be0cd41a5866b0f3a1cfc763840914de3abe1cd8aab0b8229826acc5351ab1343e19b833b1a1e0d2c12f86450cb619ac3ce83450ec22a9c55086011d592b5624b8d5f0a6a2c5455b865315aa05dc757825f066a0d2c335879d0e7e3b1c2048add1e972c641cd8ed98b822b4a757c5351db12b5658a83370676343c1a5825f0cb643547b4455f9a96144c81e8eaf0c0a43346a98177030244ac32e8d5f0a6a157c7a5874515a93d2e3d18345154e43ac550455f8a6a2c5457a8b0f0abe3762757cd4b1abe3d2c0bb8eaf0a6a2bd4823834b066a097c76c4f4b8a6a0cdc19d834b04be40c43cf8ed9068a2a9c5238a870aca12445524ed9962a2adc2b290e09d5f41c4289849120d1357e8718b1c9a97357c14a8213959206246a591110676354c1094d5f84e62a0414ac29515252a0624c8cf0948713a454047559e3a10243aa86ed0a3526862818ca08e4f170c509428b93720d144d042739d5e1c9c1458aaf147e2a9c2b282730c820bbc5238a431526123c55287410ec61e7c7a58aaa94872a9c2b28aaf031233c443c852d0a62357c2a1840714860ce412f8d599b2a2aaa521c80b06960d646b980c30f3a35640fa871714de06dc040843684e72a9c55782731526123c29a8a4302ee2c043a087430e8a1cac3b287a311763b4c45f8aa1154a291c1ab83210cba4152552c2eb0ca61da2521d0cd066e291c1a582eb0ca63d546b942739016062419b833b1a9644441a58d531486084e0c4833b042600a419b835b1e3e127c2a1852d04e635642124a43955e2a94543810b223e3b62145c72714860bbc174864121be0d1458a8ab70aca194c1458aff091e1da43a087630f3e3d2c58c428b962a15940c48cf110f214b42988d5f0a86101c75e828b15b93af64128d5901862c641ac91331b29290e3938a431d7a4362873c34b1ae53af686f85651d7a0d1486681770c0a097c57f8b010e861d942ee85f716313af686f8345156e2bfc29a8ebd02ee2c043a287a314ca2c6275ec5350aca0cec12f90e09487437c86c8565068a062419d8d53066e0d2c8888d4b1592439c8aa8a43021607cc75e81b715ea40ec37a50e78312433455b833b0426097c19b835b1ab209cc20990430a6243866ca8b18a1bf0d1458e50cf8a6a2c046e58d729b2b17dc5328d950bb942b61a28af0a0ef29dc1a28ae49d5f0bec2f0ca9b068a2c2214ac34515fd0a3e7578f2085170a542f0828b051d1ade32686b6a0e30d145435069a0d215948775069868a450c5238fcd0e813e2e68b8d570e661e1239bc4910e6e1462147c28f1f15415617791132059411e32884910a7a3c64335503d804a45127f5c09903752cee0c48417167645027e6c2eb0cb21da2545ca8b15f12a7654e834516153e0e2708d4e9edf3b648908ebc9ed33ab46ca866c9dd73bac2ee4f4789d63d1c67e462d8c5a14627a5c5350aca17dc33690e10ccd3b7676e855c9d6b14d429b8bd891f714d429b88fa9d6341a4756c5650bb9343e7a5911099e3062443c852d1abe2df25c0c41722812cee08f809903712c5e1a28a98962315cc8a3415b82b605840da47378e6e12fa57dc4671f5a10aa23dc47b21592bde7ce85da95db00a42544ae783123da2218c40908612b8e071806c95bf0e1c1ed4a43803600945214adb88e610c256cc1b5036e01040964ad7859e1a5255cc04b04492ab605a854e954b2abc75e8a86952b343c3314a8d89fa2e02540c64b1d6129d605f848094e33f342ad4a498942190a521c12d20ed290623884f11ae2375a460c7410e56375a409c04503711a0624885331aad157e3a290ec87a7204c3ce42fb85f6062446083d30abe1a0458c8add08ea2c5451f8b1d148617dc29890cd156e29943d0867b0c520b5c4db468191820bec0c483d30abe)) (q (ReplayFast.packedGroup 6 0x40c603d807f0a592bbe56a8aeea03f04d401540038196000a80ac6b10d09404e2cc86429ffb149c2968e8503ae030a7f1c65d0b492d0e32e8d0116853f462b782210b053e7684e82829f33072c3774f8b837606dc07d8f0c955314d45544f6f867e2d427afc02b030a452a524c65f149128ee80f8a3a918323048404f4b8cb641f278cc07b00fa0cea63ccccd19a20a2463c4ef183ba0cda775cad51d793b6637a852b1da7117c2a74a45830e291275ec49f1f312b3e3d68ace920f241c7c44eaf857e0b142f54a75816229d274fc1d302892b862b5858300962b8274ec20715710f4e17583d29ca3074c08081429bf707543774dd3804a3a7a5b3caff067e2d9a466c4f3119935b62eb82629abf0e2c2114d5b863e07640a24d598be617aa6abc169063d343e166824296fb2df42964cf188421eaa659c4a7030e323c52e852c991f149c2948425030e34ea61bc0c317cf15140c185289707163c512467f8c8e19fc6bc4b818cba2d0e56a8642967f14dc5b14b3b8062016a125c24b185a3f446544b2d820a190a58bcad5063d2c161f08fe295df197c83e4a5789e6295a570c56b0bde37842c14ad585e22b5253bc0451bf5298653084f114f9092e1258a7695ab0bcc0154acb88be120246cc4f309fe236254ac64715292b263238ffc955314dc5ed4a8d95de2a3474e4a97830e14b2125c257049630ca251c65f09460bcc3214a8f9a0200ac08e84b895170cfc5694a89a1622baa541c09d088529e6320831e920f144409d850a9207241c299890294ef32dc7e88c368d3f014434f42fb809204b207ec0fd01fe190a0f8c64705f507ae0f881ea9317262c65b8255186d29ae29a8a4094cf02440db443588e610d2522c4a70a5128ee3248be6932b0cfc5bb498b84a6097461943d387a619a245ec56b04e217ac2f7807f116e22f40c4903f1a660ce245ec98b04e215ac2f785eb08ce22dc45e807f075610648a0499386b239424c5c27111c315ac2f785eb11bf119c7d848c383020ce245ec07f06760cd40c08359018522de04882e50545201e15f82e69007171c4ce47ad8cb616823d4ce5d09b9181e1d481890c0d1e96323864d16851e260c4852c8e6b0a4478546078c823db45c0852c8b5f16bc60b45d98b8a171c2df89ea8bab123c2468bd88abf19742d04519802e04b47b942fb8ca2194c596428f8ca214f42488f190ccd09f62478491177d09ce7ce8d1084270bec1398213152e0d145824213842609f413982fb051e14646b3855f09be13fc46f8ca10f5204941c891408abf175417d827d04e62a2c54e85350abd1756147851905f6084c17a864104fa09cc0c48f1f0a5a14c42a18ac9024a2a242afca9d0c8e198c3c28d0d1de22c5c583451985f6084c174827d04e62a7428c855f151641dc29a848f0ba9146617d827d04e6157c17d827304fa084c54e828f1e3e14c47af86470cc619040c4852d05ee1e143c78d0d0ea21cd4335428f85f6084c174864104fa09cc67885d9051e137c27484ff0972048447e428f95162a74147864717aa198c24887870f0a1cfc3b0877d1a1a146467e45d984e60bec109864119e209f454e8bd50a7e2a2c1749077051e12342eac6470cc6426c3c387850ec21df468685198bb21754775421385f6084c13e82730a32359c30382fb04e609f41098a671516146454e85350c8e198c3c28d0d1de22c1c1a287888a330bec1098a6704fa09cc28c84e9051d1466545828f0c9614cc2488d5915390a3e8568a8284271464109827d04e60bec54e855f151614d4323828f20ed146613982fb0f4a09f429f8a9d17aa2a2c28c864715ca2bc42468d588a33191c1a2866314ee2a0c24685188f4b0bec139827d0a7e062419b834b153a191c3d2834520da2a0a3d2cae51ede2bc2303c4ff117a0d14461455f89e641da29fc4f309d22eda13ec2fb0bc209ce13e82f705ea190429f82730abe137c25c8121024a181c47084ff07221eb48a046079116244c01584fd07222e622afc27d0a7e09cc2af86070f4a0bbc1a28a8f155214d451d839b14d51e961778641031214b443c8465159204942988f6d05ee0bd41a28a6b082e00aa303c55f0a7e43ba2afc53f0abe2c52139c53f04e6181c27990d08c0f09f417782730a7e2cfc30387a5068a2a3c87d8a788f4b09f429f82730c0e19046788f5f0c8221e429881890a5a0bbc59f82f7068a2aa433187850f1e34343a88d7d0e6b15741a581df06722b640db8b3b2075181e29f82730abf0bec861453f84fa0bbc17b82f50c821cd42af8a45132a264c6b3853f09be13ec27f84b9024a0d143d28635116d14fe1a29109131615943238197064a1adc33185bf0f0e1e143c7873f0ec234343a88eb7152214d424a853f1fbe35f42ae855b0c0e070406b880710061a74358817b0a3610245658a6c9327265439a8ad509e60d142e3899295ab2654522873504fa0bbc1a2898b0aca171c35b85bf1326123c5484acb87522ac61ca802a9513137c85c4a45831209f4320852d0abe3c7c2a185451ebe0bbc17b81431676412a4cac2fb1dcd18d61c8802a8abf1cd413e82ef0c8233c431a834515aa157c2b285bf0b8e291435b8491132918d613e864119e22b2c31a82ef0e6a429c2df8d0f156a2c44570463584fa1904678873505de0ba45658565214e16fc5588d0f15d22ad45798ae102ee) (ReplayFast.packedGroup 6 0x1f6e05d80b900fe01f472785a28f9f01ec19090630f751f1e28c87eb0fe216ec43d47c387421f0628c87c1108217343ee47c18a3217442e587f08f2301e400f801700f61f043e38791036e04ba3c8cf6d0f8220643c881210f851f1e3e08519003e005c3e3812f1eda1f6a3e3c1f30f211f068df88191ee61f0a271c4750ac112be24684e3095d1e4628c87910fcd1ede6348c7c8f231e4428c8079003e005c03d87cf0b9a1f0409681b30f6d1f0628c87cf0b961f1c3f1834707421f023e1c3470f851f1e28c87cf0b7e1e441a38f5b0f8d1f8e3c88f5a8f9f1e441a38f5b0f9d1f6e43285cd0fc51e463f987db0f220cfc41c47918a3217343c847f38a321f9e41085cd0fb11f6e63d80b7003e01ec3fa90cd02851e4619f87da8a9315243f385cd10e115263c88519816e02bc00f87f31eae15244348f6d104a216428c81f890b31ecc7b6885909ea01e403d8c81036631b40f187d299033db400f8017025931b603c807b0366320408787d2904b3db403f807b0a1a130c263852e8a9315243e98c6d104a3d6c8e28c7ba2920da47ba4c6d90160d1441245499eae1ecc0f180b7015e065c0fc87f30a92065c3d9801f002e01ec4128127021a31ea2a4c7b303c602dc057819703f231b428980bb003e005c28a8825024e04346418549098e32848e18c8098db065c03f8079003e005c03d8c95024e31b27abc82500f201ec1a38f570fa52bde2048af70a2d321612a825d19091ede1a387b6a38f18ec31f859e9ef3393c2f64e7185661b02653c25504ba096c65347bf873a1efa3f9ce711ef21fcc5c891b7017602e430e51c5867e20f27bcc7f31ce246dc05d80b9016e02bc7bc861d0b4539c6738888ea04718ec81151c389ea21623f9c8730fe6170c4474e5380fa01ec72951c180fe01f42f751bf80fe01ec295807f017602dc03d86f89f9b00a401382f88ec712442048fcd0ec6176a8dec1f302423ba28ddd1bb04da44f28ddc02b031a452a303c1890c0e06dc1b68336a37315ac013827105ee3b14721833b08ce063421151b780fa01fc72151b584e2400c8d9c2a501be027a8d8c2d10bd538c62338e30a35f11d447751ad8b5a243a8d5c189219946a623a84389c13382487651a7887a03848d2c45b0905468e1388604a3431a0c02c519f88823a6274bc0cd21da10bc74b4d8f81d20a9a47ac4ff11e934564b5811112a1240e0a18025049123ee47d8902952703646c7451d9526102468a862f0a392a4e2048a92a33b15c42f5519b84e209e41145199880e3a2a8cbc5eb22be16a28cac4c71a6d464e1668694a32309b419d4e35803638d2577caef0055463e20d9042a31b11b42328e8a9de3075c778518b893e357a8b0c0d104ba189c8b05189898a1a528c3d16b04ae3fca8c2c5351fbd3dc62488f70a30717dc2ee5181a1b60cea837c07d059641ba8bfc2b9047129e631c8a789e0f080c18d8f06a08b115c8224ce9818e0172664c2cb050532b66568259049e32da656ccad04a632a2316c5351a1a1bb43168666998f33a46638587199133a62c5858919d145f600e806898fb318463e819b190116c650b85b1143a28b42d58a24843f28744db821f133d086610c821b1611285e8be917f143616cc50b517f8b5a16fc511517d8b76171c2e68c028b6316c460685b7180916c62d885c3182d17262e48c0c9ef33de4061516b806645aa8bdc25d00bd45e6168861ca2ef008c1d95175805e02128b9c0fd024d09d630a82750bd50756108827a832707541988192a2e311947d8516f8a2606428b6c28905560b628b5c25700b140361f9900ca2d30dec22783bea2cf00bc02d504b88b6412a8b1c01922c5294619f8a50a2cb076c0a44c6780ea01cc6334d8f8562363c82846cf83fe0a1c3675163804e0eca8b0c2ab05bd457e10582c7048145763bb803d016601928adc1cd03693a7e0808e9ea2ab00ec096514788c60e141ed51459d4a0efc8a1c00d002608ba89dc37f14b944d622c8610a267013c183512f883614b229cc5fd0a72199a70dc0f9028d37ae294852d08ca0dfc4c9914a94db03446f5805c845b012c70d822c9323264453785cd14d944b611e8224954f13a455351238ae60f442d251218c7a14a4296838d14b93d567aa866aa23f119421141ef83de0d7e1af8376a2271084293510f864207cc1bb5109809631ca430c43d10c144163a6879d0ab61884333472d89c21dc43968d4ea13b138c84e5101a296040401550ff85fa12c233cc6530cf235ca747ce8f08ba137287ec27704d2084a705c0d91c1537d60268df4a02b00c40798199019e05f480a805aa1f7039c708c1dd1c2143be03e82c7018543b6227837b077943a61f98e40a1c703cc0df817ca1c3179c82d50df8ad617aa86cc10b1fa54356068805ca1a3171c4e250c38ae23b12551caa31af142fe3e4874ca167062485f44bf85720d4a249c493097d42c620385e8a15b179c212509ba136198a853c1212209122627984889a9714d46a5509d9af2426e3e48786a11f3b14138910a9f8f11247e3505185624142044c0cb01113a360648e8c9f5303e47d4479b8b1e1e6c7dd508d879e141c202507d85ca0b8c06150778076019a838c049076141be0758dc2a0db0a9c15282e3050541a629a8d72a0c70a5c1b18338a0ab0244837503f807e01aa81ec0bd017e187281dceaf05cd)))) (q (q (q (ReplayFast.packedGroup 6 0x308c630815522f545fe0ee85e71c71396e72d8c54a223174c14150fb88b63fda825c0e50185014e029904aa0c707041578752a0a301d415a8db6870f0e1c0b490511fd3058462b416982d2315a1c3c167070d380e15682b318aa380c6294b1788c2153a1c3c15f162e0e1c62f4b1782ca04ec2248447089a316c62e8c6500fe0e148a38d371fd219742cd8061162d414661181750622314412a8c230276053418080a5088a31840ba831306160c3c62c838718be11241f68c5b00be2b7c341858520a10e1e1c380e720970c840ba4387827604dc0a6830118c2309c611817506220c4c1858c512096316c1c383f31c7941466cf917ea0970294055844507ce113c22b8c5d18ca01fc06182cb058a314c62a820104a208d46cc805e9fd3111403f84490896113462d8c6318ca0e141ea80631a653e961268f5d98ae0c446284de982c637a2782cdef1e093d5e0e181bf18c6312c08085591de731840b38de89d1311b430e4e7d83b60512640c61f18c9240e01f83df18c20f74640806a9083059c63040d99c2a014462a80d904ae00cc02e86830dfe367c4208c51055a07f463e823518ca0c04236846718c6317479e90ed038e12ec77a8c4a9083385462a80d904ae00cc02e868b0dba1a0c37f84451cfa16147448c6508da119c6318c5d00ee43b425d84bd18c2058c4818e9f0636312c62c81c510813a2662a825701b20ac43128f5105b60a1c6294e7d9bf2317423382dd18c9396e1b18c56990b0ff400d83f700d10ff600d8029041e08341fe80e301ce31846428c5e87fb0ff426583d5016a01a2727c32506c1388e069805c82df00fc0b78c569c2b0f8c1ef8c2302e23182705c31118ad37de3bb8c4e9b8f059c68d4da1861a315a6a2c3f70f21329e02786a5045e1c4c0098410992b01d47f4418f8202063a000c2390d82367c00091a0990b15646264c838b1e115c6da8dbb077e004c7dd4c8182e6315a63ec0d9057609441f1904498f710ec8254c6d81aa070c0054c2f8016035436f46b58d6a314c33b86cb0df6182c2e985d718ba148c6a346b588d207741648f090662038c35a84d71d063bd418e8a8d03a909fe051858904a619dc36586fb04fe174c2eb8c5d185e351a13fc62304a614641568e45089a116462f8c6304fe00141008c53059243ec611805d0d161b7416f427f8c46162412982ad046e36ec36d82de8017188c2c48253055a31a403a80730016314c6258d45046e0cc416482850d9609fc37d85d30c1531a6156804f045e1a8c6d481fb04021d241428c530c163bcc6aa85d3065a44423f5c5890fee1faa617c253037a02a40f5846f185a3c5c62681bf038630ba616c4630c46162412982ad1e12314c33b86cb0df6182c2e9843b218107ae3118589015206f41568c5f05ba316c2318385185a30c462c81eb1e12314c33b86cb0e4a1bec705860b085a174c2124c3183920714617cc630a46312a616c38508c6188c693842b085a174c23c8e450e921c8a0f5cc5f05ba316c1c284630c46162405481bd0a320ab40f58c4b037e071c6268c6309ae147c8a38c2d028a052400c8301170208e42b886cb22421c942168e0a985b058c63087e9177a28b20f5c5890152148c63181c3189a04040f5818f18a619dc36586fb0a76183a0f5c0b30a3207ac8038c568fef000400587f68f37028c26b8e9f029a057c02f8c228eff052c7d281031ce91b7e1b68c4c86df005462b42dd8562189406c844900a20f841b7905104ba094c12c8c2318ae31446278e171b42313462c81c105ba3bec1bc800d06f61a946fb8c5d0df6155c2168e7d18c6174c52e42dd86de414412c8c4f04ba308c62b8e17189a094c6288da118b2070431280d905620b74142844900a21c1c6da87491b6e39f403a85d31aa6314a1b7c58707c20ac431284490db61b5c36f8db50e161c9477d83c31cfa183c705837906f614dc2e9842d18ba2974631436583b20cbc0a484c907ca3182197cc5700ab05940b48c2307ce318200ac015189a388c0808c4b038a0d9462c4015837a06fc0e181c11896318c62c8ef509a2136400a919318a1005677a84d71b8e314c62d8e5102ca308c0b48c6107ce12ec0a684d109b201ec00a8c6505a234cc1b0832f1cfe190a00ac0151e7e001c744401588ae163c10080750576013c3cd83bf04a21c043838db518aa365c3bf8301002a36dc1b78161189a07041b18c58802b033c02a8c4d002a03c4711436f9ca2312c0df836f1899093e1278c4f1cb6315a615c3d51853135c2668c630aa63182613c16518ad309628c86210c46317c62a82c31c292a3604881ba91b32a3427d88d88997132c261864290f7133c26a8d8490e3340c59a486589b6190a42cc32904cd21061578df4907300741eb412f836204ba412c0c71eb904be020812e8feb012409747f193620cfc4ea47eb8576095434d46998d3211e23f3c7e704aa093c61647e79952096c61947e3849e095461747dd869a3f523edc54d237e030a3e3cc27190a094c61247c38f8e329c3e187c7194e30aa3e3c25904b6093c61847c384a630a23e0c0e50f2300fc0344549892e441a28cc5190a921f043e187910f8e01f405d80b900fe1f6c3ee8e4f17211f763ed85130046007c1e784a90fba0c6478047dd8cba01f42b480bb017201fc72785a08fb702e405b801f004209043ed83cf0295) (ReplayFast.packedGroup 6 0x1a8c6cb834b020a040c00c802506020c4c7d3823b0d82190c62981fd04a63f046278c550ad6466c79546d388b2115c2298c6318b6317426b9146843731946df8c51009e040405285850436196c32e814904521b4c222845923911b4e2e9858518ca312c0e2807305761a8c3a486110cca318c8c680a50a9d08a60808c4b038a0d2c6df8c51009e040c15d80251e76314c10083290da609841338c57050a175c0b28c5d1846401c64a824d1ba6313a10dc58518ca040462581c5069636fc628804f00e6041408182bb01e2009c00c80250c8615c42b48f3b18a60cf410083290da6098413382850bae317480380ad192a1acc0bf82290a26313c69a821b18c619945b65007804e007c052844508b2113422b842518c6317c62d847b09ae38f2369c073057603c43698da70d661a740bf845708a6144c62d8d4718b93cee19b82829b7f382c6df459d8b2a16743214e0388220c9488846759aaa319422b858500e60fa41b7867485770aa401282bb0482380c63282bb05e63cec0828d549e770aec15480250485380e15d82a9004a090415e8c591b420aea6dfc0250481240e1f18903184535562c9901285770aa462882bb18ca380c30e8c510566314c15c8c591aaa0cc4013801f0032380c15d8c65004a02942f28dbf18c63cec26c907e9e7745fc25385509b7f314415c8c59055a315400f8e031e6631346df855718bd355662882ad18aa029400f82a91c060ae462c80c30566314c01282e51aa9380e6288dbf18be0ab462a82b918b20aec632846d18c60da479d4dbf8576319405284611c051c061548531014a401c1878dbf1896052407884bb099a316c1f1900918ba43b438086b1218b393c7d750099b7e009c052830f0292401c804836318a9220623385e31101402615882ab18ca402462946df98c2055436f4fc5839200541878c589e77155c6264e6384a2435272bc46b014a0b1428c904a9c8b40d442c4dc3858a370a6b6c0cf02aa016a15bc2b71ad936a603a82871b5137f60738d2c898f0df4234816f189a0f5426390c49903029415482b1209631520b9c0d301ae05ca53ac05b000e0efa052c0a518be073462681db10b3155c631413d8b0a3202052ce63014a033c6fe40a5814a04f46288255037a216462d858b07d2451415c8a7490b32164616c0bf0162121a42cc85918ba01dc09e8c5104aa076c63180a507ba0fe4722805f0d0e3cec53ac1d918b121661f98858923f095415d87ea8df7084414140ab8ae2179c2d040a5827a314412a81db18c6114462e80a507ba2162052c6fb18ca02940ed8c6308aa316c055868308a2317402f8e4507f2216621d8a748df7116442c40ab9b3e1abc055813d18a21bec2c28677046e314c0fd800f037a02fc05e81d303b6312c631845118ba0e142f3828308560c9472b46fb8d9a076462c86fb10b3076c63146fb815604f462880bf0a62114462e8385228e074c62588812012174c629820110b108361f7820c848f03540688173989a05bc611414785621bea09ec13d1846382c0b9413d817a04f40a68c2d1c8a319462b8311048e051c2cc9188827b04f40e68c4d019e074c62581d918b23f1405880bd00b21a0c34586cd0dba382c120915f03f6080c6298c4f0db2098462a828505cd04f605e80b70066313c10182430482197418c813d1e0908362258df482e705bc6268fc5017a09048af820d18a605cc0ee81d718b2312c0d9833d0652067448f4173817a0904058801b00ca315c0b98c6102de31342aa8c629f8b02c405e8fc51c16090400d8c27984e0192862cc611a42156462f4fc5984602f412d8c4f18ae0c443bb4e639a42308a382c7470e09391663081551bf930b66168dfd839a3132616c15518ae31846fe814d0be602f46168c51062209041238147041e13348624dfd88ae1164226845318b6318c62f8c5d07f24652616c255057606f40e68c4d019e1fac1ee83e907de316c7318c5e8df7188c16f427f8a32030c78482a9059a0b0c6298c5118aa01d41008dfd046e03447e286cb04fe1bec1f78e4518be175c6168c5ca38b034c6fa517d88d60f6a892c1d90295051e1208025028d41e60748e1c9a3b0fec8be8d1c9fef00fc0324f5787f6317a74acd2118bd37f628c858b0b12316c6fe8c649d230f747fb4c2b81820f3c1e88c2a8b37189483c431b8636316216dc0750b36316c02880c5016a02c405980af05b6308c07380e32096317c6268c550892189c155828704b23d5c6d442db8b36316c2c280c5016a00cc1f4825b00ba3a54341868b18ba1b3474886dd18aa0aac1438efd05b6174c313837f18be3e9621d84249d2303b462f8e910892113462d859b18c93a460748c4d01da317c06280b10066161403a8fa518b63a4425d9125056a0adc62c8c650b2616648e251c98a9e318a8e2c31b0296470e0818b2ca24b01343a981bf0382312c62c831b1de93e960748c4d01da317c06280b5009a01d42cd8c65056e1d4c0e191930ab23a6c630477f81ca308c01980ed18be031405880ab088e1124225844d18ba316c6318c65070a135c892914707ba1dfc2cd83011f4a314411a8d9900b946fe2ac8c6090f7111c224844b18ba316c631887b228d461e0a6814298ff0aac143918681b3071c0e18c4b189a31fc06c8c22a343155c8c9c4d718c545ee1ee80c518be3c5c07383f9189a)) (q (ReplayFast.packedGroup 6 0x318402a8e2c8147135c1ed83d50b0a0f7434d401f83ca0304059810118960aec00f80a30152071c0df81c518c6313462c8d3302de3ccc1668c6518463154628825103d6316c8228c7d07ba121c62f41eb814a09fa0f2c1011896009c00f80a51b7e31440fe80c3018a0a0c10d8c65064e31741b28c5b08a63134075907918aa07940e38c6309ae0f541ee81ea83cb007c05281fd0186114c6268f170436319483c8c550c4a113414180c503ca31646df8c510202312c039847318d1114e1b28c5b0436319400f80a5004e114c22c844d18c6317c26b8e3d08f63d0a239c21b18ca36fc2c48c5088a7040462581bf1b7e314410d8c650b1236fc628804f0202312c03982bb003e02940fe80c3018a1a8c3a480ad0d660d9462d832718ba086c632828303ca316407880270d820c041b0832502fe144c21585d3184a182a1b2c32718ba086c6328283003e02940fe80c3018a079462c8dbf18a2013c0808c4b00e6041415d80f1004e163c22b8453189a06fc05686a306ca1b04752822f0d661d2463187110602004c2e983c50c2214f4727817e88a703140b78f171c2a4114611432784363194229801f014a07f406180c503ca31646df8c51009e04046258073057603c42398c5b064e04fc26b836118c60c940e38d9d1f5d0c9e2398c5b0436319422984070506007c05281fd018603140f28c591b7e31440808c4b020a0aec078802707b616141938e3918c511ce10d8c651b7e31442c78472843707f430f80a50202040c08281e518b2154410d8c5d0b0a39d42398c5a8437178c2f3821b0c8515460fe861c88e70a0c00f80a503fa030c06281e518b236fc628810118960aec078844f064e318c1b281bf189a05bc78b8e150ce2308a1b2c0730d8245141808364864f013c03981c70d8202b418086b321890a0e00f81fd1b7e1e046284229861e315a10dc31d201507f60f28c591b7e31442a88dbf18a207f410d8c5303ca31640808c4b020a0a0c62d846908c611ac631852f18ba31940e385150bae08a450742838506317c6df8c5103fa086c6298445009e04046258073057603c42398c6508da119c6318c5d038e02b435983271f5d11ce10084450202312c15d80191f76163c3658c950e12071c2398c6306f6119462e428383fa086c6298445016a079462c8dbf18a2040462582bb003e1174713845f18b63194631858f038e32520fec1e518b236fc6288101020a05cc0fe8c5f08be116c2978551189605cc62f845b18ba117c631851508ba31942d18c5102e6317c22e8c5b0b1e283210dc1e518b2086c62b830f0029086e22281e518b236fc628804f0202312c03982bb003202b43518db70d4a1acc6cb8db50e26086c632828308c6116c62d8c5f0b1e11cc0098fbb0aa3094c72d4473888a02d41df877907ba0f7c611884100cd0a0e0808c4b00e60aec2228dbf18a2013c05686b30d4a1c4c10d8c651b6e36d405a81e518b203c400c802518ba08a414183251f5e318c234845f18b6317c2c7837b1bf20efc61183dd06ca04cc033422998ba319422280730576013c35287131b6e1a1c6da86a30e92174c3d582290a2a318c234845f18b6317c2c7837b0c160efc239840c8453111401380190822103c1bd842d18b60ecc1ee83f707ea308c36f825500bd086e22280f1004a11ac236846718b6318c62e85151f5e0dec70141e59b7e31440278101189601cc08182bb01e200941a581c503ca07f410d86b30aa21114235846d08ce1a9462d8c6318ba1c4c28a8faf06f60ca411484108aa3086c35981e503fa040462581c5069636fc6288073020a040c15d801f004a02943b685851cea316c3c0886518a63cec2a885d30bce318c62e84550a2a329a432c1c5057603c401382010652325433b817f089e1b0c2898c5d1b4e10ac2e982668f030294129825518aa412c61145519e7617942f386430a5a13642a8476d8c3e0792388c52908551c168be888110c908ee26b917c843707940fe8101189607146df8c51009e01cc08281030576009c00f80a50d1202b422280c30436318c11d8449088e316c62e84d71cea451a11dc027020604140f286890202312c0e28073057636fc628804f03fa02b400f80a5088a030c10d8c630d8e0d2c0128c5f1c26039c62a8c2304a208ec62d844f18ba187c2c2867718a6179c79d423b9cea45ec7db421b8896115462f8c5b01da39d47db917b18a907f600f80a5018a05cc061846118bd07960808c4b038a0d2c6df8c5102060aec078801f004a029463281fd018a05cc0618c5f08ba117c22d8c5b18c631742c786650a2a086c25e8c6103ca1db438891350f0208a62e98f3b18a507960b98c5f08be318c22d8c5d0a2a1acc0be819703ca34fc626421b9e821c142a041fd98ca040462581c51b7e314402780730576086c36980ad1b6e1d1c6da81fd097604d41148c5b1e7e0f7481f83e9184508a625d81011896009c00f80a509ae13346318c610a82154c289851518be3174736847b1a4d07f60808c4b00e60aec0e28dbf18a2013c36986a30e92365c0fe8c630b1219941a58dbf18a2040c08082bb004a029489a85d31e76314c7d38301045205220fec6d3004e399c62d8c571b7e31442c7804f0202312c03982bb038a36dc3438db503fa45940a6816500aa29d461141fd9b7e31442c7804f0202312c03982bb038a) (ReplayFast.packedGroup 6 0x308c052851901861184632858705621e4c0b9cfc518ad036610d82d50016308c052851904ba030c0b9855118b60b7406c8e0b049105ce0058c2307de086c313825d02e6316c1e689ea82e716140058c230436189c12e824705ba3194233861318ba37e438386dd22c20b8462982851aa505be1f18e22809f0fa4338400b82de002c0b98c5480173a540b7800b18ca14640528627009e0b3c18d80c284771b5c16f416f81ce0cf462f404f98a2013c0058c650a320294129816f018611840518c5e82df094c0278c5b0b16002c632816f189a0b2c1688c5318b219dc6a1878a82e7002c632851902de3134052827f058a317c0b980c2809f013c0738c5f02de313472291be809f002c6328e5718aa11ac28c816f189a029406182a9059e0b2c1688c5118a631641298201009e161411b8dbb0db61b643c58c4f0c4e3d5c70c404f82de31340058c6505a231640e082cb18a601d472b8c55059e3144129804f0552091c1938c5f0c4e1e2c36b8753088e112c62e8c63070a08ea005c00b0b0e316c2c48c510b0a0d9405983fd04850d9600585850b0e316c2c48c5107ee01a477c8838864f039c68e400b80163a520f2c2b11b6d002e0058c5b02de31340f28403237d079616e87c118a9002e005845d18be05bc626846910b1002e28c801f0016079462a825304b23144627803d0406093e1be802a83cb002c28c80a501ca37fc1278c5080171464052800b18a2079462a80e51bfd07960058c51190a05bc626832718c6079462c81c107f6317c226836487f70fec6fe43658c46317c3f787ed15250c9e3118519190205bc626832703ca3162193c4590cca1e2c307870b0dad002e28c8c8102de31340058c630386111462c832718aa091c31183650f15111622c851902de31340528c6d18aa0b0c825400b8a3232040b78c4d014a002c05481c1037e31646258c250d69002e28c8c8102de31341938c55048e188c1b2878b18b2002c2268c5f07f6131a1b2c04f0a32007c36d86d71b763a8c11b8fbd18ba07ec6278385007a00aa193c519014a0394381904b18a60b0c33b8c590d8e1bdc3a38c5702ca0c9a19ec16f189a007c2ab85591de6318a18dc16f189a05ce23688588147316c62882ad02e6111416e8c6508ce11b462e8c631206028c2c591448147007c05281c3189a05bc19e8c2321da1c1c3848d970d1a017c1b280a28417070c62640d985aa31942368c6300a205cc22282030416313c62982ab01b2189c6d440d98182029418d80d88aa33154313824708d6118c6328c5d0486080c1058c4f18a6096478a431b83920c6a1edc46906fa135c1ed45419c16409a186ce7918c50b260598f45189e1a2c36e801f061a3164188876f0592070462642c9818a02cc164824919fe21ec6298f170db23132186c0b31e8a313c062830d19fe31fc6294473806603146b6805d189a095c0748c5488a709441568247003e02943438dbb00be05fc1b2c14d0602050a1aac461090d0cf600f80a5097612f40a2816318c10c9e00f80a5028a050c25d84d70602318c3328df30a820d541928513057d0b260268cff0c32314c6278075056a00cc6d142bf8dde312a15dc3e91df50a0e0e18f3c84ff03b46e1421b98aa0dc462b41fd9d4a450c1e241e5859a368412040a3814601720bfc2511cc6028e002823480af09543fb86c0803f0aec07880270202040c0828c4b00e6079400f805718ca0b1416882cb059e315462c8c5318a2091c194804f014605fc62d823b18c61c1462e8faf08a236720bfc1e500ae31941678c5102fe0b2c62982010576006405982c518aa07f42c5823683fb09446138c2282ff079402b8c65059e3144027810118960b4462c82cb18a60ca410082c518aa091c00f80c100e60aec07880270d8636ec6d386b11b6e099c0bf844f0ba607f2051c1e500ae31941678c510596314c10082c518aa091c1688c5901820404625810502060aec2c28e7518b6094c43286c5046d015e0f280a318aa0afc1608c5318a2086c36180570b0a19dc12782551845015e10d86c303ca028c62a82c118a2013c0808c4b0586316415f8c5306520804081833d003e01cc15d86d30d3a09fc62d858f1f76093c62b8c23019e015c6268161119d09fe0f280a318aa0b04628810118960b0c62c82bf18a60ca4081833d0182009c1ed84d718c619942c48b728437040462581e5014631541618c59057e314c19482c118a2080400f80c1057603c40138da70d62099c0bf85d30bae07f6289842b18b9028e0f280c1020a040c0138025014631440fe8c5b0b3a0f6c09f824483fb028c628824703fa308c12e8c570202312c0818105057600941888675048907f60f280b30032309a051c253048e007c0f28101189601cc15d80a318c6116410d8c230b1205bc626804f048e1a8c36e8c9518a60b240fe8c588437007c0278101189601cc15d8db71b6a1a8c6cb80a50436316c2c78fbb0d82004c0028301078a368c25d814d0291086e00f804f0202312c03982bb1b6e1a1c0f280c1014a086c48f83dd1c9213341f88c608437009c0a6813500be0f741ea40a38146113422b8c5f21d2316a051c04f048e007c0808c4b00e60aec35186dd185e31640518c2302de31340fec6230f15028e00f804f0202312c03982bb1b6e07940608027014a028c62d858f19061b041f3830118ae))) (q (q (ReplayFast.packedGroup 6 0x1406281fc805b007c052802d1c16050a016c001000a02cc09d802d18b6134c26d8694805b000409d814d18aa001406280b30016308c016868322d637da016c0010276053462a84bb000a0314059800b1846007c37f8c570ede01543bb80ef21da313c62e825722d60b242c283c308ae319463d82db0bce314a006c4550dfe0014062800b184601341e183c507c6003478b820b0ea5000600f80a502963d740008c5b0b1600b462a82ad0016308c128800118b6007c052814b028a0e1c00280c5065e19c2016c01f014a052c016822918b100b6002800118b6007c052814b028a0e1c18080b5016600b4628804f0b1e04f2027c005018a002c61182b901d231340e080ed18be0f8c02b402d803e0294705814a8003007c052814502d2007c052814b028a0e1c0a68301000a031405a800b184600b462f8f1701da31340ba8c5506220c3c189830b18a2316456f8251055a07042c28000805b013c0168c54809f002c611801f014a05140a5800501d2014a016c00b08de007c0528145000a0b547f480ee800b086c123804f18b600b4002846902e6318a002c005009e316c10d805d18a20ab40058c2304a2007c052814b028a0c040a680ab0d06367c11c85851c3d02ae002804f18b6002c611821b00ba3144128824700be0f741be83d4800b001462f804f1852316a016c0d918a601f40028c5f005a013c62d821b00ba3144156800b18460944123804d014a0df40558db700ee317423180c3059631940a3858518561fdc1ee8d36828f01746288589035102ae06c8c5300fa001462f804f18b60294055814707ae030c61583d4828f002c611804d0436091c02e8c51055a013c62d846318ba09442348c631e7a1b5c0028c5f08d63bdc63240d9800a317c016804f18b6086c02e8c51055a002c6118251048e013403a8c951b6e16141be80ab1f6e2a4c63240ab8016308c10d805d18a20f742294005805a013c62d821b00ba3144156800b1846094412380a508ba001428c80c30596314c06c80ab19290366002804f18b61174052851901860b4462c82cb18a6002c611821b00ba31441288161039207140e080d907ba318c6258c4d1c0a36643cd4005809e316c00280ab8b0a348a002c0ab18ba31940278c5b08ba02940a3800502c23c2462985d700ba3144100802d04360ab40058c2304a2007c33b86c31b4e1c341338325090610b4207851302f20afa002c0ab18ba01dc002821b00ba314415682470156317403b800b1846013401686a50e26319475186d7009e316c22e8251028e16141eb837905bd0016016821b00ba3144156800b18460944123804d003e029411786c1000a0c048c38da282c331640e481c118c638a4626414798ca086c02e8c510016308c128824707ba114c36d814681573194016804f18b6086c02e8c51055a002c6118251048e058462c80ab228e0ee41ee87eb09ae072463140ab80ba02940278c5b1b56086c16a8c6502c20b4c62c802d18a2002c6118247003e08d41ee83cf0296247c32e8c310156351a11ac05d009e316c10d8c6502c231640168c51055a002c6118251048e34dc26684d718c2318c0e483f10fd507ae00f80a5029a050c1858c5682c3013c62d845d005a002c611821b00ba314412881ea805b013c62d800b1846086c02e8c5104a2007c05281610286051418084d3099a135c6308c63089611642288c5f18ca317428c83851b560fc41658c531c0a367c3418e63005a2b548818d2282c3013c62d801f014a0e1c0a584cd09ae31846318c5702c2028e2aa8c4c809f007c052804f0152028c25d8145070e052a027c00b1846086c123805d18a20ab4128858b009d08360b1814481470834227845518ba028c631420d8436017462882ad0016308c128824703fb162c0fe40a38146317c22f80a51b563a4410d805d18a20ab40058c2304a2091c8228c650596162c62986770d96367c38486830782001c73140a38776086c02e8c510016308c12880a518fa028c632820d18a601f481b420d80ba314410080750892002c61183e304360ab41288247009a007c052820d0ea638cc34184bb00be05340a2420d8892002c61183e30436017462882ad04a2091c00f80a501b208d43658d9f0d06398c02f8007029a051425d8e7281b3086c123830106dd017602e80d9059e319410d823b18be18940058c2304ba0fbc4f5405d81b20b3c632821b0476317c1638c5300ea0b3462c82a90172091c0058c23003e02941ee805d189e080c14382dd18b6083463183db079e08fc0a5420d8016308c00f81c9041a00b412742878016308c12e821a8477036410d800b18460b8412e82cf18ca188c15482cf18ca0b1c62982cd18b20c6c0608247050e08ec03a82470016308c02680a50d9a1bf438587530c1a07240e2834f18c6312c2a682670b4e144c009878318b90a1e1678c6508ae0fcc62d405d8066095c1438ff300b90b8606c82c718a60b3c632821b048e002c611825d0c460b846278daf0637174c2eb8c7b18b90b8600f82032212080c10d800b1846097406c82c718a60b3c63280b9003e31742eb804b00560df41c18c5b0be20fa44f440d9814a036462f8dab18ba0c6c1708c5a8637036462f80a508ba0c6a170c0d918be02941708c6308be0c6e28c80c285bf0ac416f85f508fe10b420642e181b2317c10d82470016) (ReplayFast.packedGroup 6 0x2f423cbcbdd0a6e303a3c9c3f507711e2e2bc826f0bd51e0e13882a288e718f423990988f03119c856477f80fa40e2005c00b00d11dd61a3834512691dbe08c81b28b3711342cd476d99f2188c66a4769983630842d58c108be302ec20f852b0a5a34cc31e85f08e9318f42f447478ae2132a02cc031019e053c02c471380ea0aac6db47118976236c27588e4870f0f041c3470d84e2437a385c8db120213f45c347078c7618fc2d0470581c63862380c01722ed1bde4af85cd12411bce23384228dd3031c7b1410d8dd23454087810d15d51ba647c889b0226231a36fd0b50ed11b6e1798f7e8db313d45e842b585720ad465a46d78c76190437d46d3a0c20cfc1a3895a8d97040c89246c795e20cfc5af46c58c9a191c597465983e219645a246c395523002360c11b024600aa170c1bf05c11ad60ee8b168d63194486e46a5819645b2300c0250c01000e0e280028d37113c7ec467f8532454a106c1cd041909d62ba82748cef031c8b34675805e33a2338c45b10c1186623390e08333066487141ef864207ba159c1b1056506460d581908c2301c4633419583a60652307c0e1233d183624f8ffc8c170bcc5964601803232ca2fac6471475178e17891188baf037474c45af87e638ea2cfc4971ace3f822cec0dd2001075629181d48b1f011c6bb429d853a45422a8c28922e90f5e56783d6876701141bf843f0765150616585e71d7513be092811d1501131e298902e898b14dc7ea43c5878a2c5225fc4070ee1120e29a8fd488e7430429342cf859e1dda22cc64b09e6426a229ce1f0809111624c90a687fb15a47e783fd0b3d103e177864287fb0b3c7444215847a08521fdc6690eea18a21edc3cf0cb6125c26e43c5962617344d943c18782305c3008c1c878317dc2fc8c14870f306c61085f5183d0dbe7fe841f186d0d962f785e90596187a1a7c0b50166355430f433d8ad2441a197c0f90f5109ce20482730bb50c9e19f8a5286371ba417f42ed80ba1682052c2d103ba06dc052836103124082052c46d05da0292189c33f13b10c3e19f89d285db06dc0dd80fb06ae37ec176807b0cbe391c73f8ebd062a448c0248eea861b265458c430b867e2b42176cf591a650b860a7901485bf0bcc1788f7e85bb08dc2bd8d5d1f550b6e0128029223a3b541da42cd88924512164c5f71d590b1e0db804103690afe02380430371072e07f90aa832303ec0e5819085670374156c041013d0a1e29a8edc84cf17bc152825b88ce3eca027c04f203a096c2e285b91805096e80e8c0d0afa40742d7406b807a01aa12bc2710549093e3f18c3504b632aa123c101219908ee2b8919684730f3c7e74237804e00740934235846a043c088894e846b25a40868ae8845f2aac23a8a6e83fb13fc0fe422988b610f4213421b89e623d2105c07f08ca3cb2100c5331e8d07f627584f5177d07ae29b8bd683cb3ad45ff417f82fe23e4270890083ab075c6d8417f89e623c20bcc2b10f2d05ce2048f351ee105a62828ca082c3061419d829b0365051e7e88f7e827b09e47bf40d9869a0bb4277867e8157046477440a583ba153a051c2710bdd026620d85ee80bb18fc31b831e80af112c0e4875280ab0b44798405381aa0792027cb8d1e4a3c8c5cd402d808a31ca00fc6170c3e119c2f7401580f202647af4013882a3a2a006c43f1e99002e0598240800b080c7824001800a03140058c23009a007c05280010976003407680e918be313400986ff00aa00548c381551c16315c6308c51061e133462c8c5b03820ae41f19024802b00b4628801500aa004c002800d01d23134062800b18460134029824d189e315c1878c5903820ae43a9807518a6013c7954055800a00340768c5f00021124225919318b5014e0168c510026367c00a83011c0a314c000865f000a00340748c4d01da317c05982e5009e075426291be809f00b462880150602004c3798005001a03a4626832506ae31640e084be805b382c00ac00d0002005462885410cb600b200ac005001a03a46268001002a316c07691a118bd005600986ff000a00340748c4d01da317c00084bb018a002c611801f07c6112479f90ed0786319462e85851d26314c159869f03860054186402d80261bfc002800d01da317c00084bb0166002c61185411b9a161462786951ba2134c0fd8c5b0efe3c3a009c00d0002004c62885410cb600b463084c51b0a37440098f5c805b0004002800b184600340098c510a82196c34180ed18be02bc00f83ed08e6313c6e6820306323c12009c6830016308c12a8005001a03a462680ed18be000425d80c50016308c0098c61099a132462d8c6307c611240e1805f009e053415c8c570e023162009c3ed02aa017a006c001001a316c26b8c63099a3184009855318bd004e000800d18b6135c63184cd18c2001407580a2801b31540168c51055a002c6118251000212ec02986830dfe367c006858b046e004c1e0400d80a61a0c62a802d18a20ab400084bb0016308c1f38c610b1613240068c6280a7002c6118c55005a31441288005018a007c052805302860534197805e80a7002c6118c55005a314412880010976001406280af003e0c0432f805318c613442648c6107ce11cc02f8c4f03d634e47824053855a002c6118251000a115402781c3189a3c5c70a816f02fe001c73986ca809f)) (q (ReplayFast.packedGroup 6 0xc0453c8e61018a30f466e8c9b19c633046668073038e112c12a8e70985713bc1aa83a50a320e4c56a86db0cba3f3c2b485a1079a45e4190831e957319747e785690b4239d41e6855f0a323b0c82d91791f86216461546db847a134e2778355074a0e4c269455f8cba14641e78fcf047a04fc7bf435589de19741aa837d1bde0c647e7435589de0d542b4858304463f4428c802b020a2e02269c519026600aa1aac4d309de15a432e83551b0e157c89344d386aa13bc32e84d31f9e157e11e8ab889a70d542778e9d09a63c021aacfe509dd0d3e277865d0a32157c1aa8fd118ca0e740a383f30db612145c88fcf020a0d3a632c5690b06088c7e8865d0a3230b423f839715aa00ac09981fd13650d561aa84ee8abf11742308b9086ab0d5432e8fe507e60e948968fce86ab11fc7f28569009610ec1128ae10abe3bfc1aa4c638ad6128a630c5191efd317e32f85190ad6128c0a38643074a2b846f0918b08ce17aa62ec9251246246c33e889698b70b041504bb9977216ec4fa4c598a3204cc7664b5989d22d6262bc3f7000a3f3a62accd104a63302629c9b112570d1c4954c51a1960a8a627c3ad1d9931361cb8ed48fd314245d387e891e713cc4794c4b87222a3a61bc211054130d627989fa980f14dc6a845ad8b5a287c2dd8c068b5b16b42e38a269863140c24b89a11a4640a20c1c1ed03063e325f3c49f17cd2636618833f068a2632618c9a306822622556c0b1155930be02281ba926324c41a389b88f931f243ce4c2b8cba355c20283c91cea04cc2544c2989d227d2613c041054d110e2a3854f03ae14b2047c4430a4e023c42047e385421f8c1514c2580562efe02484b896df191c29a8d5089df13bc2d848b99b060cfc5fb91ab16dd13be5df88b90b8e16fc1da8c2513fa13bc6134c25917216fc2e38c25184f2d544964c259172171c2df8bbf027622c4773833f13b20d5c7f38a111b06191c5174c239fa62fda601c46d058a030a5dfcb55177d2f5e84b90cc977f22e42e385bf125a281c77384e90c96171c2df86630f0a34345178dc906960cfc4ec90cd1fce05dc5218a1085db13fc27488fe847f0d7411f82ed06ed2db6585833f16d92e9e1c886c085db197416182c505d92e761778b8f9d3e0cda50bc23d1fc522e65c78b4b160e0ed450b8b9d09de2f1409d8ba7121113be1e7865d0a32125c28189a121a60e8c1c884ef02823bac45c4ba7974e191c6074b9d971e2c1c5a58bdd173a377a5d3c33f1b062da48d58bf0973b0bbc5c98337181e0d2c5534b9382ee06245218bf0971f2e3c2e689d3067e3b9a5c7c5cd16960d5c8668fe702ee282c5218b8f14092e36323853517192e3e2e6813b143e22ac323853509fe2e3656486211aa125e64bc8347160d182e3058d5a96e714dc2748ac896ab0d1c7734b4b9dce0d1c5a1c9790b9a24a23aacbc50b9a27e2250c4a10ea920e641c8cdc965f0d1c1e24b2d932644f2461d0c30c2618544c988c301852b365c985bf173928d604e81b68dbf28d419f86df15992c5e30986150185118e3098fb508c63a2a58ac4911cd52c4e1a38ad095f707340a44af1830241f2576c33f139107fe0ff81b8946b2bb45a84947868e248249bc937068e0d2451a4937928e0d1449b4aef92c20d1c5694abb817a02c417381ee9497292c1a0833f1469292e525834515752bb65a585bf169d2b9e19f83c495bf00945764ad784e2442c0514a9383122b9c210914a94eb42cc3c44a678c821e22198ca67066244ba537c46d0df1299e20d80990bda15c472341939d52463c31e819294a7062419c4193883602640c9852a94772104889802a8e233694321470b8e221c2a507c4e91aa11dbe0c2876e8d2f410443c826184da21020ffcf99037500de01b828d03fe021434b82608abf08f42af49e581f205124d9d1c302891f0e1b887c2932b0d9c4c544e589ca353a4adc4490779252e2898422927f14cc819493b896e0bea49ac1f514cd247e13c833a9027012440949039276252c51c48f99d06040477a81d3225523d649f8347147923c631f863b0c82169456b91c6919f233c5a38475169d233e238847716a9220689c907e8fdf03f425a858e8e0b15bc10185828bb310bc3b9403b807601a22e4c6210c4e335a2cac45d090d0ed61da85d913ca2e3c2c9c5d114350ed618a8b9b0b9228b218ad01b13ca170c4f643098a6a2fca005cfe50769001601e8203000a01a400580af016602d47a283090b2a0df456a81fd07a90c2601e8203000a002c03480af01663d143f785931a5608ac18a865d0e0a22041848e6e910300f41018005001601a405780b31e8a1fbc2c98d2b01ce08ac32e82251f420e5c56a885908862bec2f382a2862b0e645a1430986120c541bb47ef807a0014034820301663d143f7800a90c316ec430487b98122f745f88f71174d1b1632586c483fb2924577417f83fa05fa432cc11181a302c7c88bf290c32dbc19f8b0c90b3190c420c4a7094a00aa41ccce50c4a3342188c4f313f90016188803d00ca02cc0028f448fdf080c5c8822a86231464101803d1b8a3c1c18887ef1b9a0dda3f7c22b02663dfa002c519007a457432e82030632001408287ee8fef00d40cf8f108fdf3c0411547ed807a08aa188c165062245723f5c0a308ce3b123f1c04304551f061a1833f12a11e6e5de8beb09c2) (ReplayFast.packedGroup 6 0x27c60c589f10a56190477849f1831614b24f3c06301dd07ae29a81ea92330d1c1a2891893c7272448c8345123527261a38349131123ce27f88f2926f359c197c65b079e140c24b832f13411bde4f38abf068228e22c9c349068628ca11cc65b047108d60c28f5f06da06d20b0c1610469096662882a082c3096437b89370b2614641da85691fa20eb42c183991ebe2a3c015914106da12dc0b0459384b21bdc49b85930a321b7c1d38fd1075a0e64015914f0c020cfc5a68b4f168e2d4c89b8b488def164c8a783470ded26ee06e82a2929f137c6b2870a926f24dc2c98213149524de2c989368b8b253c1a28a508b27172c2e882590a32164c2b485c51fa20eb42c18399229e00ac1a3833f125a276408e8f5f22820db40b045c58b8a084c2e586e28b8b172c2e885c4929f28f41a08ac08b8b26741a089d88b27172c2e2859291eb2c1461d83e919b1228e36081688db70d1c4d74259876a15a48a78259129e0ed42b4914f04b2160c10b818311ea17344dd864d0db60d1c451892103e613cc32685250cc60cfc085878713923f4c3948dd713c523d62b48583042e2c8432686db11c60d1c4af81f309e619346818525067e1e1c0858b4f0e523f4c47a42598ba2172c12c89fd0b06085c0c189c5068e24b432686db116207cc1a3892d0c9a41cc331833f02161e1c4ec8fd30e52375c508494f96fe17344ef48f59bae2e2217ec2fd20e51b8e47a86e30692253a4f5c4f90cc61e1c3948fd693cf0cfc1a28a4c9363157c4d2497f935e0d1c49448f781f239f245cc399151d22b67a889e689ef13dc2dd8bca9133010c02381ba90c300ac7668a489073453445646e3868a23d236dc11109f2149235ec8410a4d187627984ff11ed157e1a2898e89cb375c45484e51405149633187870e521b8c84a82fe89ef27ec2d989fc89df26a419f89cc86ab03fc17d42598b9613dc4fe4183830608d427783a1030617d412c85cd0b7630645868bcb0c8e0d1c331897f0f0e1ca41aa88b9121d0d5609d8d4f17c509660c184ef0a320d5412c803d046a149486689eb0202051a12cc183046a13bc1c983a5073a3b0c28c82590db62264775813f1d99096612c832109de060c11a8ec306aa38ac2af8fd10d7a41b212cc355030608d42018d2109de0e9476185f510c20194072861d19620964668461d8c2e339441c8e008abf18742af48ad936216cc4da486b8b762a7a3e1c5bb18310d560c1823509de0d541d085f58bea0c442d98c348beb17342dd84f317950d560c1823509de0e841aa45b9915a16cc45843558bea060c11a84ef0a320d541d28393073a2b5462f85b90db717342dd8c19179642745f145b989de0d540c18235073a17d428c856b0a4a1b6c0a3813d0b722b8471885ea8db746e46e945b98306146411a84ef07260e9456a8147027a16e2292c3130b661fc21aac1830a4a0d542e685bb18322c344878bcb0c8e0d1c45c897e86ab17d40c1823509de146436d83550f863f44111839322011f0e0c1861c8db7060c36d85250f86060c11a84ef0a32263409f81468f871f0c5dc8a01210a2dca3e1c7f10b6626d4458867d140d14962fa8183046a13bc28c87c30b9a16ec60c8b0d0c8e0d1c331852512fe1e141098d0d1fa2088c513901f1ebe21ac5f147c383061f0c1aac34b06a91b6e36d8a288f8717d40c1823509de14641d283930f8627ac7e8910093d7378430247c3830608d42778519131a04cc0a345f589de060c11a8ec30bea1af4109861d0b9a16ec3dbc97f068e2c3235ecfd1048e318230ec2130f6d17d635e89eb09de060c11a839d1d86187428c85830ade3dfc2af813f20da17d404086630f0e1c5c39487c3144216cc4f84a21936a22c44fe8fcb140d27c64f891a9144527ae19086bc86ab0d5454a8e010bee1b6e2d98a208d7b18744f583570c3a1b6c0c1823509de1f9c4f58ec3131a3f442c18c610c7a18dc07c813f020214341ae86fb05420da46458c3d19361af465249eb89de01742c1486198b2160a189c313136918760c189eb0406343c27782350c3a21841d2839d048602cc7a78f51044a443c7714a27804e31824f5c4ef03063d44302855f1fa2279e62d8242913317342dd8c13175a2f2c60c905f17ed218628c82431efe030409f850d08a51f1e29287b7869e16cc629461d830608d4277839d047a090c2b782030c391b6e2778183046a0e9462c861d8b0613ba2dcc3351319157e4c685258b9a21821aaca270b6628ba1a7c9b504ab0d1c496423d816603042424235846a279c4f585bb172908d62e885cb0b72288a0c1c4ef06aa0e841aa865d09de0e9412a818300ca0fdc62b80b3016a2e44761861c830713bc2b4834f06aa157c28c83a50726095411e865d0b421b6c5c08183020a051a0c1c4ef0ad2197428f850d0a320e941c98ad50c163b0c20283cd17020e745708dd30846149417d8371028a073405881831e9a1edc62e85cd0f8e08d444c46db8cba40f44d9423d89de0d541d285190ad20e4c5c0823d020a00aa12ac4ef06aa157c28f85690cba095462b85828a3f2ef42e684d389e630a212ac4ef04aa3f44269425589de15a432e86db0b4230ac1a78355074a14641c98ad515723f3c73a83cd073a2b846f084230a3e149419084ef0ad2197436d85a1185618541a78355074a14641c98ad51f9e39d41fa83cd0b0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cce46d87328b1747146fa80c718ed161e2c385890b16336a2c3ccbb0b0e33123dcccbb07c632fa3dbc01f0bd51ea6074903a8f1b17ac2f6807f1b490a366548c71051a32d23b7cd4f15091db605980bd03f11d3e14b874e800300c401780008eab41f414f473389fa139c480470793e6102450946eb88e22eca365c0c11b711ade07584848d2f336c2c58cc48d033b3456a8f9a8cfb18bc25846718312448232cc4e91741192e1a283c48c03164c0c48ad88bbb31cc54145d582923bd470d915a898f030426345c99ef61a5a2e2c0cd0fed16e632586588aa3031c2a842db80420b6a1aac4b506a9166e7b687e88b27009c300451f862e1b2a133c2670bd513e60268da289ef40c46f544ef8562166a263c0bb1d1d0dbe24f836e827b01f409e42db80360b6a256c0d520c512368a49100860b0c145304351a29246ea1a7d14922790c1627d8a5683cb196c1e784970a061ea20b0c16103ca0c141a78839067e0e8426389c51266310427b864d095a07cc2fa866306a21e1c2dd87290966375c0858c2286a3288c2b389c50c9a198c35b8785091a123c686835114223c7c29890eb0f8512b627b84ad0b25131e41c81830b6617344e187f113f6131c0f985f50c9a198c3c387290966375c0858fd31419131e2dc84ad8222131c4e284f7095a164a263c1830b6617344e185b913f612b632684f920e50c160f284c71fa205840c18519073a0e843fe8fe5028e0d3c1d283930c02147c182818505ee3d7c19d8ceb1b120a6c25783230a1a315425644e584a63342257c1f30edd0c160c18161098e07943fe83a10a32051c1a7851f073a0e4c30084af144e0c14574833f16b512be0c1816103ca131c3fe8519028e0d3c1ce83930c020e842e684ef09ca0cfc4eb89cb139e12bc4e844e593560f144d389ad095f102439644ad895e26f42568d02898f0d3c109898d0b9a1712260c341068a2b02257c4e50e5e1e3c3dc44ad8f0e1e14394873309ca229c4fb868113e90c1e43585b30b9a266a182cd8109590bf62e4876c857327642e38b6883cb079415c892a859b0bf429242b992d207962d881e502c20ae416685c7069e07cc3c685651dce0cfc4ec83050f6e243c35b848b091a123c5038a1103123f4c3c48159036e19c4846430582c2079415c82cd069e3b9c3c685650b8e258c8538a4909161ada166c2b903ca05841a78b0712f20cfc5b481f3059a17544928d0317261e1c394873f1ad6243c257810b1fa63ba45f8853310f50b360c18d67079e1edc48788f11a06303c3c28d0d1a962fc478f898914b10ae60f281610b7e17341a78a191dce0cfc4e982b9140a292c7f687870f1e1ca43a882cd1a9e1d52166c39b088a27bc49f8a0a857317342df8d6712ee287c2fb8b8d09822b22118cd01214d07962d8864d02c20f742c2834f1dce0bac19f85dd123213fc68b87850dd61ccc45d89250cfa1a04182890f060e0d2c11882b90e0e171c4ec81e5098e0b32383cb6917e22e4c53a8a59205e0ce4232905b0e0d22ee3268183126e27ac48745dd9dce0cfc175834f0b0a19340b083dd0b7e1734455895313a6345c3c286eb0e661774502867d0d020c143aa8307141640bc15c88c88bbb17342df88ab1a2e1e1468687870ec21ca419f89d3143219340b08183126e287c45d896d0bb9262629890e6919314c416644c19192282a0f2c64d0cc61e14375858517b20c1418382b903ca0b36331878f0ea21e143998d510aba130406b81e1059917765e08bf517de43c42fb887d0c5e17741a5825f1ca20ce245dc5bf11762e345e4497984261bda4b6cf1f0a6229924b4c5cd0b7e060c4e049639ace0d3a4a9c4ff115525162fb86b0928708e46828432927b020421c47c38f8628ba442c8851d6e21ba435c86b133924ce51485bb1825249650385c717b924768d6890887b7140c1ed49199162171c484490f978a171c4fe47b99fda340c4df47b7862213cc2e38bc48f1b30242e38a288b27243c2dd88b086a32f8c2dd8a06869f05841a883a1069d15862c9894512650d3e773835102c20e841a783470b7e2d0a1a8c7b706a205842b08351069e173448d878d06a20f141a785cd02c2060c1a489a7131211d43fe89ab12f226e23c6c3511dcd15861ce8ee68a7313cc4d4435186a20d1c1a785bf02c20e745a143518f6e0d1c1a785bf0b9a05840c18351168624643fe851e86a3060c0b0834f0b9a0d1c1a2891d05d6193433187870f1a1e143c787290cf634343758751226615841a889230ffa353c49243518f72264449e84752066138c0e189430a7221f42fb83508ac30d141a3834f0b7e17344b184750ac10d3e1a78953074205824a9c95315d20d3c0b081830dc61edc3fe8a4c92a70d3c0b081830dc60d1c4b4895309e6193433187870e521edc3fe8d4f12d9293622c8af2928b0d044a24a21880e20d24e2c18314422712495c18321a22cc23dbc8390f6e16cc2e6892a8f6f1edc2dd8254949713a45024a4989d2281a4bbc5bf09e61d522b0c2eb0c9a198c3c286eb22661e3c3a88d0d0f1a19ec1a3897d0f8a25dc6a885390ac221f42fb853b06a30d446c8862892f317dc898434f92f2171c1a745d589d22f72256c5d5095928e62798ae89467192c3268b28944f192c3268b2a944316ec59b47fd879e3f442b487fd0471280e2848ba70971280627984e91775) (ReplayFast.packedGroup 6 0x10c25d6c49707320eb44404ba189fe2e825d3c39d10052e8627988a689ab134426c8d38899f13542678d3892931e1c3c2873f1a1a2522065c0cb0e2524ce5ea893281cb09ac152406d9c5603940364b95809a014461c4b9388c2187a49bcd01080612e2305c6390c151b0e30b85470d8624da350c46d0d41115665d8455198521964f58864842b09b410a4a8fa35e2452055c39701562e3a31bcfd10c6e0e64547802b0266143a5c6cf511a1e0cd22b6c56d171918de7e882231d86160c45680450c6e22c48364b8f9fa200ac1118c4c971b04fc0154b89875a34024ddc9bb04b12dfe29a8d711ac527f61cd859b0932006c69c89fc96fb2df441f4303860618125becd6f1ac52dce2b587b696c315ac7ee4b598ab63b5c8454b538b06012c0fe49fb93f624ba4ffcf491bb1044e08989fe91832a0c20388c0888b0e6c2224b499f5a10a25a3c1ad0545281e2818a068e171c2c2878cf696573a7c471460b8c7a19043054a07977e312a4aec39507522a3a3e0c7c115860d1c4ae4327864e28fc1a08ac2864f0d14193411f83e6047a262c47709891f263e486b08ed3415c57546eb8ed21bac5cd49fd84221fda49fc93f183d1e963d282128cb313cc32c499b85de440a492cb170bd5247613690a4888b048422290a707460e4431e849d1a022cac4fe490f812e1dd2458c35720591e961d48b528b8f2c5c009457d830a0cea20cc99b0bd10c4e20c802a86232d1c31e8a6e85db047c5aa8b48859b291419841e582c2171c2df8aa90afa0ed40f282ed062213a46b3892483cb15f41da8b59059a05842e385bf121e200c77385b111623c6c50387a503ca0c4c49290c30be62dca487c16116b20b342e385bf0a322aa42be81f3100616c45948571062609c43f58423116e2cb40c482c685db0bb427f891c859b0b340b085c70b7e15f41da8ee70b6222c4176839b0f4b16fc2be892b1a2e1e1c3948fd7121d0b3655481f30b8e16fc2be8b59237a3ba43d2810b1dce243c18882cc96b3171c2df857d14f63b9a5aac185023206d25a9c39514952d36594858e94c329843c14b379dd2027459b4b49a00a17ac13c802a8f372c5c3cd411f823e3faa4c8c99114e52d1e20d87888f3717ac2f490fd0f3529be20d8fdd231e06244f88a6e966f06dc07d82fa9657108c0ff829b0bde17ac2338d5e965300a483a4b21916e264a549c34b15252b661b68ad89497292c7af4a938312204c5494b0d9ca2050c17b8336960b089c4014a4b84f20d3a4a4d18514963e120c9c41b01462b5c31e8192927325241a3893912912bc61388ec10fd602544c94aa98afa2aa255fc53720652aa65aa8aa8957331cc0514aa98b7e171c4964a9f880e3e12542caa71651274e2e689d29477007421142ed8c3a0bb40f2810310d525664ac90588f73008c3dc42158aea08522dcc4bb0b71253e4a78ac4811f02bc04743db87b630c2198cf7b1475064e1988192898b194426245f1816a17c2401c80302c22a142df85c7153e295c1894a9f950a16fc506880302c22a7c3694a85941a200c0b08a851552295c18785cd1bbd2aa65068a85100605844ac8a9f8a32400c13891b505ca00742d8857121861fac2118b171533264c0c5833894af400c12b905500f2025c53089930fd618fc6d2818510ed108e05187eb0845256619f834712b1281e5038a56950f3bc42a74a85941a3b9a530c27115ae0ce4847846715e1200e506880294af303c2e68a1e9007200c4ccc3451dcd200e4cc85bf100526664cc85cd153125f64be8347161529467b6849917011af663986bc949b047c6174a4b8be642c2524d1b718c61a0251bd02d0cbe2e3a340c3ad07321a023bac019024a07fa2b0c7750ac10856178821486bf07b41af4a2f874a0e4c7af4235951e00ac25b823491730eb445c4a2b9a9e2d82514c47716dd264619f899093470d0c4d14949946e0d244a440e581ca0a9a133c27104cd289e8da804504ad286632d907e9423101c2f987aa941b3b0c0b04a078b8e16fc517427ba1be1eac13d80c11f6127f613782668af70084011857a93f7170c4c249f7920a102447749f5916211d445249eb97522fcc2048c0a8f37105406144d389a6170c3cd43899a720e224ebcb5d09c22d8a4e5c9f30b862eca4e2ca2b0b863072393c72717f9270e4ff8bc70b862f42466c4ff119927064ed8b770b862daa4dfca7d09c22a1a4ded0c7178d26a65f484e1179d134e2698a0909c227fa3f4c4e117491f0e27a8bc682df1f0c3f44033806605ba4cecdef1ff50e0e1c1857a933711b41b2499189e62d624c4c57114fd25e65cc8b7b08122e2a4bbcfa308360d924b6c913122a17dc48b45e58af217924b4c1db1c9517966d285e500fa1e324b1c189094a108429648ed816602d430f45e58c2e36942f280b911d9254e5e885f717a51fde8d982a08ed311dc3fb45ad8b5a1da249fc53717d124de1c38ce6926714cc5fa491985a2007a476c5770f1a34ec30f48e396fa14a236cc6d912291ee65f387b90c19236e1ba81b68d872aa4361853317d9235e20c8e4291930f4447848bb8cb62a042d442c185821a52383c707145512867a584a1005521ee7d8836490d715c42a444fd89fa13ec4594839922624546bd89168fef2e6c23a8b7a8fd3238c23a88d68f73107406147338f7230ca385c7330e151f0e238847711d9)) (q (ReplayFast.packedGroup 6 0x30cc02680e118e200bc03880eb193a031405885c710fe1b54343825d09f201640a689e5190d21fe0758c9d03862ab466145c781d632742e381c30992330a2e3c87d1976115c0768cb70562039c619804d01c231c4017807101d6327406280b10daa1a1c43f84f900b205342e38c87027e24ea43fc0e7186603b412e8cb690fb403426683f31c8203ac64e8cc10f6f155466145c7993a30cc0a78d9b190d16864208a97005511ae1888212885716842d2846b20b5105604b82a6866343242b5809904f20eac19840fb867e26d2055cad51b5900662158415013a3f441cb8b8f015603ec00c83a720da3d7c1b68b36885701fc05780bb0f6d03ee1cb8b8f08563ba407d8a34885710ac1ba8f80885707b40fa809d072e2e3c1118fd1082a171c06087b7085621040c388e3037204fc6f247b795060e7424345c797aa3e7220ac09d0ad646dc1d385830156171c7c5837503ea07b47c0826b018610547c38b930f55171e1ce91b70ad602741cb83a70b0602ac7c5837503ea07b47c08a270b8e43bc56740ab83e602aa397ceaf04b118be12f8a208bb709b413c8212878302446c78a8c844f2c3c1139114848723b46948258844f089c51b8b71147e090c13482e306722d1c60b8227147e090c1718a3716e209a47c08baf067206245fc90a5183644dc1508c15113222f41154243844e305c51b8b71147e176c30b8243016202fc0c081ed146a2ebc24284750c5d090e51f8a3716e2089c2ed8c150f6e190460d8243182e0f04203872e8f6f090c1138a3716e228fc43f8335066e2964136818517f217745d784090781177623d839f0bb918be51f8a3716e2089c0c0833904e20cdc3208c1b070e076c43c8cfb0a6a2fe22edcec104e218fc3db424384862e5a1e0cc1b044e305c51b8b71147e21fc7c88bf914b20624320893511c621e42a180c28487289460b4227982e28dc5b88a3f044e2ce41a5835906b6306c3298243180a244460a83c110fa1e7452f89810bb6097c835862f172e28962e78a248c5f101c60a887f15362ebc2048bf90b26051a2edca3716e228fc39f82271672194c43f8a25116e030c2e78b970bb618bc550872f0c820cec0bb81891ec22fe2550c40708ca3e448208bf88e5f28dc5b88a3f10fe1e245fc91371541176e3b0822716722c3c1758a3f10fe1df42ed848b080e1cbc550cbaf153711ec5414a5f868e2c3a488c27116e5090e1218c168e5f101c5878a3716e20d1c20489810f122fe233ec1e316f90e0e08382f8848f15fc397867c8487170c5124227844e28dc5b84227982e089c32f8be5183600545878c15219a05dc4a283470f3a260439f91ab1bb22fe2113cb0f0c0a28fc136826905de0d5c1138243063d089e5128247043a301488a8a3f0c0a09b460b8015182a0d5c43f91ab17f2089c60d9137175d091e54d8015048e181451f826d06ae2e1419089110706433460b825f02ee305417f83470c6218cc4c08a5f23561d9c5fc8c1b0e8a3d8254dca2506ae2e143028a3f04da305c123825f219a05dc00a8c1505de21fc37286e10eca1bb42e18a5f180a158c430910d1d7a0eac5e68bf922ae2eba1c1c87f02222f348868c4f0705297e8c18c1a947f2c3c1a28aa0946f0cfc58749ff89d627fa513ce4d162d195e32b864f168926ce6658cd504a231124cec34712f5257e4bd8347161121ee29b8dbd0d611ea6291911e88c701d472c44198c4211e2176c5130a8d087e00a821284332ebc5d9908b1769023e0fa80c2802b060c00a405d8432087a00ac60504f20bbc00a8b8d234601740478373128216c476188990449089e1d58a26811f0d5c1778a3680bb181413b82ef1e32468c1ab83211576023c02e910f06ee2f5c0fb841f018501761778f1906ae0c848d18605011e00547498279171a01743d4913f044e46ac176887a844f468c4a0408f86ae181413c82ef002a2e34190805d14f2468c20c83650a4e44fc8878bd6802b181417790cd06ae19742b8808f002a04ec5eb8185221e19fc87a899c802b060c2b8865d05de190c1aa8014811704946804015a346250486682ef0ae219743218109002a3a2c30282791e32060458b81f50376022c6f7802a802b468c00a81831281005686682ef0cba181478c8277002a060423180c28433257c10c9117147d0056302808f0ae2197413c82ef1e3243341ab80b1016a190c7d68d5f1a12005452581f51a25023e2b8865d05de433486d89b306ae0c841778f190c0a09e454d90cd031646ac74091a31d162c5c57081f7044e0ddc13f808f14bd26ce32e90cd03162a6c24f857113652a6e32e82ef0ae2190a52fc8031281257e50e8219153525064a08c6e8e0f200c38348c980462324250430b97360ed40b08b1312be2b441a28a5f06162d3a513c3971ebd235e2b583ab04e2235c8a08af08a7b124429e8e6a84cf15ac45e827104ce02645134b7d89ea2df25a7c8bd169d2e161908b9c93c327845c285cd170d2f561b68f5e80030f8c000489d868a22724b0c34712c1094e6518253193d2f2e111822100550006000805a828b051477581428fd31fa45d14b838c8634e40839108849b32bc61d8cbf19b233841268b82979306ec0db80fb22a92f06025804520d9266e729899a969b3d4c5a6493392662f545f04bbb857e40625dcc8770c7e028a139c5651a2209cc3a1871b0c42) (ReplayFast.packedGroup 6 0xbc65b80e31952092c7108ddb1c45038e070819718e2002c0a68ff7186600bc65b80cd009603b434286910aa2021465a82851bc1038665b8627001605347fb8c3301c20fbc18540e187ba32dc638807108de020c64e814d001630cc4c5802f01c234941fa845503f206f40e7858b055e32e2070cc3308de020c64e8cc1080a054c2a98c871986135c7d440dd8c3a1b62062c0cd0d32021a044c08306ea3272041c14f186605340418c8702a238fc6604083829e30cc0058e0e80b3155c65f400b801632fc0628cc30112016464e85530106330465d8103099a083202cc00b197e031402c40cb8382147c65c40c5955a002c65f80c50892135c65d40c5818a132466040c5818a002c65f80eb01120c5c08181f71cb9031625d80890c7e18ec32080e1001632fc05a80b3015e32e406e8c71019632740718f2f186632dc15784c9198203140e28c9909ae32ec0a286770d061bfc4ad90ed06f232f43d48b83085a00ca0a2c14d02a6394464382ef1ced0316619802f196e01c407080c504ba37d2065c00b019632fa06ec00b197e037464e80cb899205d2044c00b197e022466080cb18e2037407540cb828a02bc05a80cb0166070c64e8f2f196e063c6198089198203840058cbf04c619dc412868d050a0a441448725195232d46f68ebb198a179c0aa84471979098e0a280af016a032c05981c3193a3cbc0c78c33011233040058cbf016205340a98c8713ca03e426c84d709a237bc2c780331975051605780b5019602cc0e18c9d1e5e32dc0c78c3301c2002c65f842d085e32f41bf913b22e21ea464c81450526068c3bd4145831e30cc0448cc1015e05340a98c870092051407c8da4828b02c4057804901f20512104c32903ab0db465c41c381123304005819b8ab232fa0c7c00b197e038c64e808902eb15646604089819613245564033996e32a40198ddb011103a622684188197002c65f80b5016202cc661844b0aae32740718ea101d230cc6388cb701960556070800b197e031407686270e41032e0418cbb016202cc05a800b197e330c2ab8c9d1d4231c42a98cc1085a10bc65e90c11d361d1c3c94083816202cc05a800b197e330c2ab8c9d1d4231c40718c33005e03a465b80e102aa32f40ba842d08ea032c662837f1f620ac4212808304ba29b2041ccb705220a240418ca9196a012c10282cd131624b20bac155197a02c405980b5001632fc2ab8c9d1d4231c403880e3186601340748cb7089603840ba828505220a246548cb50a823aec66285d30562189427787950a7638bc3914175816202cc05a800b197e155c64e8ea118e2038c61980e9196e03843b981750d2505560058cbf0aae32740748cb7016202cc05a8ea118e2038c619844b01c20dec21781550bb21a4c3478db50dfa43b4299840a82ab002c65f842f01c20314059828505220a246548cb51d76174c206870f0dfa1a1c38f867505ae11e2065c0e9196e038c619807100a2002c65f844b01c2031405a80b1015e10b40aa8f9f196a0dfc7d882ab084a174c06586d11b4e1a1c34e86770066071c0a6804b193204040a240cb85120aac02882631dfa07ec654910902ea032c0e38101193105d634380ec82ab10b41bf878081fb144c7d840339866092c0198ca881db097433a40e1801632fc0708cc107da30cc07180eb8ab23272070c00b197e03841f78c3301c640d402c8c9c81c3002c054ccbf014f0f8465d40598aae330a005c0ed01c2039c65b8c7118660554005825d0dd1002e02c8cc501ce30cc0758c9d01c231c40768cb7015e029c1ee83f11982169c64380a9096e348c1be900d0092165c2c8800b098603f2054cc3307d232ea053c6830dfe1b3402c8cc501c231c40758c9d03aa066c05380a9038607040df8cc3197232640528e83031e0c9465a8f03195205d48748cba8337016466280e701c231c40758c9d01da32dc062820907f21a1434886871866013463d8d190bce32d4389855108aa066c2918c9887f30754075845707f234da22bc3850d161b7402c8cc501ce038463880ed196e11f44c587810d4a32d2104ccbd08ae32ec1f98cbd08ae082465d445783aa330434186ff00b233140738c33009a0384638807101d632740768cb7089e43b48b484ad097a161465c8e47198508260ea80e7186603b465b825d198203ac10483f99982327426b87b68413278427489ec83ab03b465b80e118e203ac64e8059198a115c2d38c8703aa0fe410445a78d0a1a441498e8c88af070c0e08cc31972132435a41d599761a2435f815500b233140738c33009a03ac64e80e118e203b465b80c50162115c2278455197a13240ea45218b4e32620eac1d51cca326222bc6830dfe1a1c0658cb508ae12ec0ae89e488af0ef48768379197a10ec3c0415581ce30cc0758c9d029f0554660814d029e321c16cc0f9127507a60d281e8841302d405884cd02ba392207ec0fd0b1d01660768cb70562039c619804d01c231c4017807101d63274062887d1976115c02c8cc107ce35b4341868b0dfe12b43a986dd1972070c0df8cc3193205d4654829104960b620bac10101ce03ac057820902ea39e474f865f062e13547824209820202bc10484bb09b213441de83790b1d082608080e701d602c40578e4b0a3e0c747828def041234e43f7852115bd016643e8cbb08ae03b465b82b101ce))) (q (q (ReplayFast.packedGroup 6 0x19c0b38cc102be03aa094c1671c7d04861ee837f1a6e002c090812921f632fa094c46f07ba00bc2668053194200fc1d8412187ba34dc005843b0f22014a02fc02f190e067c07986830d0a1abc348817d005e321c0cf800b038e07146618cb908ca3e54799805e822b1a14354811481d300bc66080e901da30ca08ccff118e103b61bf803f08023fd2074c02f190e156465f8555198643a468c8cbb0a260f9c17040c78a263462044cd211865017e65a8551196d014e65f8c3307da1ccc2668cc0808319dc0638e5e806729cc3b4402f8082002c017843b029900be01780330082017c64e83f31976100461983ff19820f740018cbd00a6074c07481af0aaa31c4661808908be3f6a074c1d30006183c6388089097612f47698cc280a7002c01780330082146402f8c9d193206fc1f98cbb197a113c2008c33019e0ffc66083dd00061554661845f03b6030c1548fdb0d3d01060178cbf008233040248559193a03e402940e3998202ae2a98cbe80bf03e4024805382ae04b2020c15d05b100ee0058053055e33146998cb8800f0eec61980031b6a1a1c33b805b00be31c4003898b0fce1de42c382c5053900ce01d802f00662b14660403b806600bc28540338066057401780f905f500de0b78cbe806712ec07c8037197600bc0018cc1006630cc1f3803b008232fc224855901a6327405587090d1a19dc0978c70815710b401b8cbb009200bc00190ed077a32f4003885300b631c43428691010e065c09440418006110421d8c71020a32f201dc037197600bc001800b20e20dfc65e810518e20acc64e8555198615645658cbe806f00bc01b80f90fe900de017804906fa0ec46f887bf005e01246f8837d0762006401b8dd30016046483b8025005e01246f8837d07620064001803b0ad615a43f3821305020ee42a58f7d115d00ee02485831be100de01780491be20df41d8802b1d9a00dc00c8cc106fa002c3c88c3307e200ec4c589df09e627b201dc2e701820b141eb4037805e0b6c10384cb0a1500ce005803a805f12dc6608037197e03a40178cbb1c820552017c0e9096e330401b8cbf0006002c1dd83df01da12ec24b80f90ab2154c64e8cc31a7a074402081571bca13646198c710f4e07e40178105032e04940718cbd15aa02ac01940ed896e330401b8cbf1f5203aa074c3dd096e330401b8cbf0956000c005851901da0484074839b055a31c40a783c70d8205ac39d86890cee0fdc619416b8976000c28085531006133c661414f82b21012074c0ed096e330401b8cbf01d210140b580ea81d303b409083dd096e00dc65f800300160e6c25a83911d320fdc6388c33019a19dc3468725029e451c8be8cbd198a10bc074414f8a32280c66083cd0bc6053c0aac5531985053e827896881db12dc6608037197e0e6c076814f07ee05541e685590aa632748278cc282ab114c05f89e4829f12dc6608037197e000c65d814f097a23dc66140ed896e00dc1d080ed0ce616c20a7c8e908ea23fa0a2c00b0299020e0018547010500de01b800b028a053622d8484828b05142008c33006e002c2d78cbb096e330465e814d1986117c242414d800612f42aa8105193a0acc6384145806e11fa082c3e70113382433b4037896e330401b842d08820e6c21d8cbd011205ac64e8105198102266388003001630cc2ca8cbb07ce0dec22786770d061bfc37e83bd0d3612ec25e8513011100de01b8c9d096e33041cd8105801615546968cc28113151c6614037873600da041c8fb198500de00184b70876330465e8e29096a149c66181911932145446e84fb1209000e0a68083193a022465f81451866053c6608153190e3ea46f2865f0006236424b84c72125000e005814d010632740448cbf020a31c40a28c33029e07346608153190e00dc65b8fa91bca197c07c81f9032e06ac64c8155197229e400184c7196a1adc837839b198a3c34654824b02f105560418c9d028a30cc0a78cc102a6321c005814d039a07e40d58fa91bca03e40448cbf06ba36ac76c8d1f07b60bea01bc083193a0514619814f1982054c6438fa91bca197c07c81cd020a31c40638089197e053400581f906d2065c0d58cb914f2326426387030d6e32d41cd80371e1a32a20a7c089197e0ffc0418c9d001605340448cbf029e30b40fc414f811232fc0828c71028a30cc01780c70016065c0a7848708fe117422d8461085a32ec65e8cc5010e0dec3498db50575053e04483ff197d04160448cbf0882022465f847f011232fc0418c9d020a06c464381451866054c1ff8cc0828b022465f814d1a350416044860f197d02260418c9d001605340a2814f19761124044846f010632740d881ad190e32640aa8c330e66054c0188cc1031e020c64e814d039a071c6618de9099204145958546831f30cc039836d06ea32e465b82af131647120aacd930111054665d90ed078632f412d8586829f02240a68e2b029e30ca020c0411885053e0448083193a0534005814f190e054c66081cd099a0fd481a81491d3e182c69b8cc3193214bc65e851503060fbc5c5414f829a06c40a2c1cd03f103b60058ff681c30b142338e1c8113022407040ab80920da405540e389760dfc1be8cbd1d2e32ea019c07f1976012426e858f0e2200cc216913a81c3002c0a68ff718660fbc070819718e2002c0a68ff71866) (ReplayFast.packedGroup 6 0xc4067805b0d0a1a44013845f090210b42208118804f330c01f8c71008a01e465f80070992278481a8cbb002232f4227837b000600bc6438041186600c4067805b0d061bfc1df86550d1a1c94343805109be01dc00581db004e06fc06581c1193232e40808ef51a660c746628def0b1a00ac0fd866f01ea03dc39c8492804f01e40088cbd089e0dec37f83bf00a201dc0058753055200ec0618cb708da331423185fb196a009c23c4041800e002c3c8403f805e321c0d28000800f0f740088cbd206a32ec1bd844f00a200bc643800300160ffc2018cbf1866035c018805b0a32001c34186ff077e161c6998cb90382414465a803783b61dfa016c5190016189c3108cb718063312013c42d1e6d0046013802f190e00446388055014e00040d2819f193a3264080820c80230dfc013802f190e000c0058037087e011404f8197007e30cc018801107ba0ffc65f80d300b61a14354802d076e12ac284811701e63a7c64c402d801610fc7a68fd1005a0104013801107ba0ffc65f803f006e03ac65d8c3301a6001c3b58449008a002c21f809f08ca119c6618a45198a161c2d190f70c4207ac2e986088083009c008800b087e3d347e8802d000600bc643803f186600c41ee83ff197e034c02d8683008a027c1bf8fb3084a29140c3805e8023002c21f8011234a32fa008c00b087e3d34022809f06fe0ec41d984ab005e321c01f8c330062065c013803701d632ec03f800307c6034c02d86830d0a1bfc354811701e200440798779193216140e98637029500fe022800b004e100c0344027808200fc638843f004d017e2e98197193200bc00581b5041609ac65a8e5503a9009e2328027007e31c4017800b006e3a6482781b4804f00fc6388027198611942918fb2804f009c07140578aa63302029c375196d009e005803f18e2009c020c0411985009e21e852303ae1ea41148027003a15dc37780a11b823b1201fc0411986148401f8c9d005e321c0d280e9000100fe660807f005e321c0018057186602ac65d83e70cee00fc64c819f00be031c000403f880e00fc66185231a32014a055c40700ae00fc6618c330a420e140178c87033e048409740878016351202bc02f01da014e0178c87034e0002020c407007f330465e80a701550026704805a8003000c01f804b00ae30cc0008cb713163c2c14280dc8003015c043828500020f74399805306fa44fc1ea400180ae30cc01f804b005e321c00080f3193201ec00480f1197e033401a80030016010433b842d085e1a1c65e837f18e61ea41028cc3196a112c2ab8c9d01c20da46628cb90392118a02bc03f0096031465f403f997e015c01f80c5801601a46e2840302ea327202bc057010f30cc0178c87000203cc64c80f1197e0204001877b07ba1ccc1f6805306fa33041ec8ef5041a19740dd88f8800332fc0178c87006a000c0008cc1022a0dfc09480871866010433b877b085a1a1435481170956031402b804b080a0ec2062c02f190e00d40018cbf0002330408a8129010e30cc33b86850d52045c255877b050a010421690c100ae012c1168581018a32dc06ec2891bc232d2062c00b2075015e14280810016015c403828c810f002c6a28cbf0002330408a802f190e00d40018087085a031408b86a70d5e05541bf802f190e1ea48b88c990a2606646ea8c9d038a0752062ccbf0002021c2558cc10ab211d464e815f01b9021e65f8cbb089200046608115025203340178c87006a000c0058087018a1a4c6da86ab022e15642a984e1193a330c1e1820b0c4e161c1628cb682530f7c0908cba822b00046608cbf019a00bc64380350006002c65e842f010e1a4c3558117022a30cc09483dd0f2104a6001802f190e00d465f8cc1197a10bc08a8c330016138474b8d45197504561f68040800332fc066802f190e00d400181291866000465e842f1e26010434983dd0e661aac08b84ab099a142a000c129186632fc066802f190e00d4040800300aa03ac65d8733000204543bd412f80fe00bc6438035000619dc020842d1a4e1ea4289805f193103ae1fa8d3680af30cc6548003196e092c39a403780fe002c21f8e99008a015c01b83f50772465469390c1059a09d41b74057805e32840058057197e33040aa800b087e3d34022837f076e3a6403f802f00061ea48b88a5d193206d41b788bd04d632d410481f3119a234a02bc43f029900de21f800300ae214c28291a7006d015e65d8045087e002c74c8f4d06fe12ec0178c8700060f7420183ff0a0630cc65f83b70062034c2248fd100b600b434186ff02a213245224055897601fc001800b00e2015c1ee83f508060ffc65d8c33172a32fc069867708921a0c37f83c30b0e119c2648cc30aae327402a8e1c80af133402b8cbf014f10ec0a2405780ae03ac6194057819a029c65d8449005e321c01a84bb00063f1c02d86ad0d661a0c34286ff0d220ef400884c91986155c64e80571932071c0cf8fef1baa021c3bd817b0956144c2168285064a43dc88e83af11be09ea02bccbb014e0334001802f190e00d402d868303a61324661805100e201fc0058163025e119c061805580aa0aa402b8cb8825f32ec2248003005e321c01a80cd00b61a0c0288071198a04bc65c82bd00ad04be001802f190e00d4066805b0d0e0da465b86d50a76239a075c00b007e)) (q (ReplayFast.packedGroup 6 0x208458d83ab072e1f24579849f1dd625dc37a865b1102190c1088382808b00ec51c404184d20d6419c403f891e252201dc037160e0e848a7403987420c2a01bc18303c900d61a58fbe806308cc000402f812e0a8a016ca011351009e61f825119a5007e035806c80230e3c525400b868a26da004c767000f1c743b840038a32001c0b2800700120c8c09f8002800f002400380610b0604d47664007800e00241d285831fca1c142b68244800f00245068ec304723fdc11380b3016a186c1fb80068013001411c803d0016141c1fb8009017202ec7b2861f1eea1f3c09d87bb1e32452432082e90c760d2c26e8531000e20ac33c8882801316041c9839d001600247bf8bcb002208142f5806302c23d3401e8dc502b206ec4a0401180123dfc1028581000a08e448c800b00c60e741c9800917963d347bf8205040e0cd40088e1702da06ec2b0401180123dfc1038205066a00141d083930016018c1ce8bcb1e9a16042838239064e081400f86171d5e17d463c8306801f192432b400b801200f403280af1d9a051c0598f27000a08e41fb83a107263dfc10282fb16e6002c03288ed016202bc71580070646181477586ef03661582004c03d07ee100c09f83a10802001411c813500ca352479388ed0012089c19183770696086c17e8c1914461e6466e855704a500262c0803d00ca23b400284a30646001e00380088017058411340078b121a5a001c583074a3fdc0578ecc8003002c001802f190e004465e8007193a00040048c330062003c1ee83f306fa32fc069851900b61a14354802d085a10bc6388f4d0bae065c022859d193203cc08b84ab076e009c7e88cc30b4200d2013c001001e0fcc01380e2806b3504000402d80060024619800f07ba00bc643803100020fcc65f80d300b61a343928011197a111c0138cc1000e327423c8553198607440164027801e0fd4000400f80020df400784bb201a0f5465f84691986015c000837d001e12ec1ea84691986403465f80091866001c64e8011197a000c0b18e9f15f6182c64c852f0a2a0fbc46e400f801e32fc0008d2308ba14641be802f190e00246198031000e32740088cbd00ee000c00581cd1c8200d470e8cc3055211440138cb9039200dc13f8cb71316034427c40379972330c6628acf0cca15a45668b9e804f000422e85190012001c64e80110016389c7ca8f33159e3df44c5857113d1003e0048c3300020fbc4f08e41099a015c6614009810e00060038c9d000200240af8d1a801332ec61983e9005e321c0138011197a32ec0038c9d000643b4384868d167603440294001815200240038c9d032e00046388cbf006e034c0074037802232f40138cbb21da1c243468009000e32740cb800118e200bc64380031676003e7128c328013009c65d8007193a004465e802f190e000c0078cbf1a5e30cc399803101a60022007c027000e32740e68011197a32ec001800b1a5e07e46198163198204140074027800e32740e68cbb097600e466084bd1986009c65d80391982001c64e80371a5e30cc1f3802f190e00c40e684bb0006034c02d84e10d0a1aa401d814b1dea03c464c81a1022d00ee65d80391982001c64e80371a5e30cc1f38011197a000c0178c870062034c02d86830dfe45a42c286850d221bf422784e90976002c0e681f906f604cc01d8c710bae10b434d840d0a26174c361403b800e32740e68cbb002232f40178c870b8a10bc64c916f0d3500e601b8007193a0734005816303f100de25d8007193a07340f981491d3e182c4718082804f3b4c65f4007800e01640138d21186600d61f883e9198232ec266900c804f009c6608037193201ec0e98035002232f40038451005e321c001800b009a00c4067805b0d061bfc37e82830552030c230845d198a32ec1bd90ed22d214cc3018410806f009c6608007002232f40178c870a2a0b8401acdc71865009e2aa8006801f183c6384007802232f46618007089e111c65d90e9197d001e0038cc3001e00d40138cbe806b001c660800f07e20222007c00f197207040038cc1002232f403b802f190e00d46198031019e35b402a8689055e0ad435f8cb7007e31c42ac829914ee32fa01ac035198a003c65c8cc30016010401d8039006e0ad201dccc300a200ec65d404181ae348465f4039801e32e40e080071982004465e807700161d4c35c803f18e200e42ac8069080232fa01fc1c1005e321c00181e8806b003c65c81c1000e33040088cbd00ee00bc64382bd008231c401a80c9007e017c0448055809a015202fc04118e200fc0038cc1198643a41f28cba8083001c661800b00820f740138cbf08be3fe2020c00f19720af40e080071982004465e8077005e321c0208c33009a00c406780559b1a35b2020c0071982330c0058559197e117c2208401090100ee1fb8e40801f00ec044800719820fc4067802f190e00c466181dd001600ec22f8f09196a001c6608d6d0d0a1a440078c71034a02142a88285196e0b0c826400f8d0a1aa434186cd005e321c01881dd0016117c7848cb5002232f4001807914ee183c6998e11050a065c6628f7d05520adc132800f1b6500ee003819b1981009e66083dd07be390465d4007998640d40038027008200fc01d87328083330c003800b1a5900ee7d08c70804f330c003802f190e000c00580411866) (ReplayFast.packedGroup 6 0x32c3e04049805645048c840239ace0e6c00b81d900c6012436580228093018c4d083a11eee0e441d18d67073601243604063934201e40318e0e80f30e8424b850300f2046c5a6863b080a31ec1d083a30456081408d81d90736005c26a859f047a402a065c1e512b101e61e78059874216c2024c26d0fed008e6c58ee11d323c2414f4017802e0124011865f092e34e47a98f1b1e09005e09d80791342005c070804900463e6c2bd80790a060e6c32f849705ba032c108860500b22f9c89084730262150c3aa4059802e197c03c839b00462d2424b80e100923e6c2bd82dd01960844302820f0282065449a8e0f00b20f2c83e80c306ba051202cc39b10060162070c0790a06125c09f80231ece2efc881407980920ed202cc617044e0e1c663824f0e0d01260248f67027e1a02024c0230b023e6a011c2f305e20384011807900561a041be83910092013a011c0e105e20bcc011802b002e0bbc0928b2920d9008e092801705de0bc417980ef00b20384011870102763d6c09389a0824b0bcc0924059892e01641d38f5320d903be01184b7037603ba092c5190d0103be17781830f81038617882ef002e2f02011c01705de0bc45e0802280930c64811402380462b541ba8f7480470bbc00b813b06ea008c1ca876d0dae26ea011c37505e2008c09d8373002e125c06581f5009212e41ca839906fa019c17982f105de0c6426480e103fe1f8c23f829b1992200c45d86eb049901261b9837506be0bc417780170cbe125c0d88e7705461bec060837d0092132485c86f88093125c25b84dc802f049417882f3009231cc092863f05e20bcc00b804902ae125c2f485ef00fa00ac25b837d072204ec7c4812702821dfc04890550c7e17a42f7877f052e11b4177847f0df239dc7cb80ee82af05542f7807d1561055603f83128093012400bc1550096005a072c5eb0de617ba00bc155075204941778157002e025c3ba804b078203941b74155824a0bcc178863f02aa29247b3802b072231cc2f485ef04d6058c1e0860d02ca06d40f68a27009d059617982ef02821bba0b1c12505e20bcc0aa8f6700560bbc1ca815790061f020aac1250c7e470409282f105e61a041154125824a3284281886b1f3615ac02741259f3615dc2b5857910d6197c24b813f024a0dc41b58b4d115a0c7a092c4971eea1b0438881251eea08dc2c78c27024d054648e821281d70e941c98ad5079e15a407584a0829f0f3c1ce813f07260e9407580031a763dfc33980af090905360f885b917d905264c98336828b185c1694135825638ac6ee8bc8825f087417f86e50dce1d6c12341299c5638341534121867e03da08cc4e7098904162488104822f16fc113411581762a04350410f8ad617ac5b988ed0e5d04162758a7080ab062402a4101810a312a07dc4e10f9103de46988d10b9a022207ac34d14a90226036833f1142022445588b300d60582044c0f5011213f41d080ce811322d4459806d01ea0cfc4508089112e03dc00c889c81ef021c6bc878f0ea222944fa903316de14c481788a881eb22cc4538ba101ea22945068217010e27d445a8d7916de1e3c454875109c6077c0368647067e0d1c29288a121b2225a07ac8b3010e172c1ce80ce810f26d412a80f5143628b4043892a81eb26d453d80fb13b222f40b08a2c81e709b430240aba36e02aa078c10f0cf903b600a90d681d715d450b40e980762c62009c6130025038e1668c8e81c33dec35e40dd89fe1f0a069c5710bc903462b48fd100be286425082ef1191033e4d28aed076a27b4067880302c215ac02580d112420d244c7822123722ae2068c9ed076a05844d288bd0abd033e4d889a5076a00644a3405184ce028c46b805111bd0336025822a8197125c50340318062089a064ce81215102ae0288266815317dc43d40a7868e226a042c4df0a12021448a80a9073623bc05580a70a0601b4819833f11a61d2c68689010192244c48080150b72245c2a38a930cd50326819874b1a1a251448b40c7868a22fa055c39b0a12021405380c711a640bc48280ab1226140c48084df151e446c40e840702ee2ee402d40c78a12020a055c509010a174c05584071d920e6c03040c5842622fc1a088d28157021428485d30152140c480891712da19447c985650742242a054c0850a12029c2988503120214cc482806d205e0cfc46940a7810a142403240858a12021401b83a1121102261a3806c810b05841d080850a1201b4486833f00d62352042c3a1006e0212043c30103c902160428509073623aa042c6470a06142426f8475074216fc60388fc81070cfc036c8c5118e173444f406b802a0792034c987068e2c72032c89b068e231a030c9f71225017e025858280b722fc1a288c680b30e546124057854e0a8404d826d00550156533833a80a709a42ee404d962e430a01dc04d078a2c6c772856b008a2bf401d8ae9147200fc6bc404d8ba60582022c1611dca0134506803b15d220842b58b1b008a08841118051158228e436982cd08b214c45798ac91afe17cc55a8cf11dd501160228af3007611645744045947a2c6c3238ee500762ba45068821008a014c298879909121304371834b03be258c44c8a4a80a728f424f84c110f21b8a028c56b0146088411191b9084200aa026c03b02c2106c0228ee516c217cc2b5809915d2)))) (q (q (q (ReplayFast.packedGroup 6 0x146403680871c560ddc15381290546001401e80b30162039c0328e7f1dfe18ac13883611fc6182c1e48b8080db021c035812901ce23b4032406b85ca3fda032c06519a6189c67040658c42188c6674061822626da02dc985130617dc4c3400980da01ac004805b00c212641a3833f113603dc817913b0f110186035891300b623bc48a8905226e245a02dc06f00d6019400c80c4801301b4053805b0012101c0358071003201842c9808301ee062456c8a7480e3002420387b3121624540388a83166e07b4039825f1f021704171847b11c901ce0388009080e2cdc0ef8915121601b40908a8308de01ac4898073120a245c16490531a6101ce76783550f1101c6004840700d62a3c030808301ee1e240c489f12086127c0208ed91d1214340bf883880132454038805b00da029c04485c312160064035891304be23bc03980090bbd01ce035896c80e3016c036806f014e01ac489801900da0cfc07b8605119601c416a8915151e245c4b6865307f63e441a58a53120901c630288cb003223bc03589130546020448b8653122a25b47598f910e2a2414686885b208101be48580890b862452035c06d024201b4053806b121601b445e80c680d7245403687b3068a0d1c19f88bf113603dc13888b700a216ac113405184e2230a022cfff11821d34765403980a2029401c803710dd00e60528a0d00a2021c0228863007202940398a430ba216ec42e830b0352141c2198239029e0b3a01cc051103e1ebc0438891008a014443180a50c8e360c2e8803910a90146052805100de060c0f2806a80df0294323864d02c620ba022c0a502c601143268647105d0116052804502c60794028806b8b9a198c3f285cb019e0e8427987e0808b058c05281e5010e011443780a502c21744185839d067e055c40240518f0e1d840288071014a21bc442806b00dd01c63c38717103e201403b8071068e1f3400c8437109501be41b833f01d101460b1878702ce05ac05281e50f0a343438b86f100de01dc0388051105221b443a864d00ea20cc138814501ea0d2c530809d1d66211207ac66920ca03d203ac07300ea0caa0a2c7c5068e206a07ac5f3233a06a2028c1670f0e05ac3c28d0d0e2e01bc0b685f300a20f14407882701ea204446b82672372205c5e5814507262052028c16d02e2059c3c3816b0e2e01dc038833f00a200640b288bd1d662122028cd0b217601bc028410f84e2235c087416d82e2059c3c3816b0de205b40b74171814a15ac0b0416f80e601d41e2880f104e1c34195881082db1e1c38b807700e20cfc759816f068e05b20b7c01902ca3b14424416d8f961c343de416b814a07943b0871700ee01c403a883510ea209c759885100320d1c3ea41678f0e059c3b0807500ee20d44068345104d059e0b3864b1001059e05281e502ce1ffc50687870e7e01cc03b816b0ff63b1c406416b8f0a34343c3871702d63ae43fc416b8ad602945b080990be60b2c794833114c620320b3c3450fae1734052416580323ae44184163830602920abc837015621ba0a2c07700e210d20a1c0d3014505063f5812584e22c82052c82300ee01cc09288670282215c75387450f46224c0ab80a50f62050c41d816310be04ec41686530cce17cc834834b028a423c4448eed1119058e092807700e6219c0a088571d4e1d043958f8282af049443385351125050e19f88228283224c4118143024a02943d8882310ce01cc03b8ec7067e20ec3a287a30e861d9429a80751ace217c446828f068a422c41a85f3101206a48618888814b0494433806f00e601dc0388075104605040ef81e30fa2224c76385350e861d1438d87650f460cfc41d888d1d720d148458835109a20240d48889013a430c1388a61014a31d20a0c12510ce208c0ab885700ee0504100885e82af044427a8ed0828305044114143868e1f420a0c3470fa2019c0a24125904605040ab8889024a1f444498213235620b4329888d0312224c039807700e201d42fb814320d621341a5809d14ea0ce430c8c6a82af208c09287d100de055c4b18189068a20241388a5710ee1844021914082af05044114145868a20220a1c07700e201d43af8eb282830cfc41d4125868e208a081c63d093a126424d80630846243c01540ef80fa01fc05c80bb1ef10396031822a80cf03bc32d80e500ce06d47b981410ad22eb41ba8549020604920a0c0e500ce06d40f68059037202746b3801722c6050a077cd67002e0c8c07280670372027402c8d67092e12e440980ef036a005c0a0847f1fa20dd4122898b019e133447a414180b2013a033c141096e01646b380e51026019c0a2839507320df436f847f07d505160728813023a005c0a087bb005601646f28a351fa238d20a0c0e51026359c02c80170282381c8a5414187320ed2098c93500821ee2092c017092e196c2a482f9040e30da033cd3d00ce036c0db411581821a5408a40ef82e2019c06d81ba81cb359c00b8e5081c30dac1504059802e008c1978058819703a42d98b0280f3379c1534063805215e4031402380460e441d1839b1342046c06980790b3600ac03e80e480f3008c1c88d67073609bc3c585ef01ca107c4fe865b0485018e13780e48047359c1cd806310061f046b3802307220e8c8a58351212d018e011839107420e8c031905d069d018e6b380170742) (ReplayFast.packedGroup 6 0x1ed20cac3a70f56084c491417189e62a8a09ec165141a374c071817113c6084c0c8813d11c106460c4819482cb065c01b8a1f0322038c01b81651af21e3c3a8819b003e06240d087990aba0d2c0ef8339036e378c40141a18a6214dc78f8a04833706446bc878f0ea200dc0b289ef0a6a40cc0434191806e13fc27984e9115627e46b38a0482cb00dc0c88a1f1af21e1c39480870336007c5148dd702c9066e01b819b1252038c1888160833700dc36d4191806e13ec279816583220312071c03701c60c3c0b88165010e060c2d980e3067e27344ee89d5131a42743fe89ce82cb0e840b840e38336038c0b28086833700dc4d740e3806e26bc4d187d90a7226e448d8d790f1e1d440cd8a0d134e021c23a9033131a16cc5b785310a6e088411187f1003e26ac42085690942038c7e6839307a2241a0cdc9a3123600644c64197806e25fa0cac2bf1a9906461cd89f882870e540ca40538302061404e8f8100f2014a098c213149d040e293801e8203405c00f40cb857216fc4e94085810a0e6c0818063177e0402011c0cb076a008c1cd8b0481970ed428381f31552077c0988ae515662c2c32684890a6214d400f849f21a6032a098c1f315520ed428381df12ce421c3238489068e14c429a8929003e127c86985bb12e903965a08b3d226e2c9206ecc1f208e2fa2018c9c3138a1cf44e5402fa02200c4584899d0bc22c240988009003e03946088067032e2f1c06e81111aea00bc4f541319612267409880e502762ccc00f8d6703e62f1c247821318220c24605801f181a21945328a350f3a05dc6e74131803e03944af8d67178e123c0f98c1102762ccc329830916aa30342f0827114ae01b444c866702861e74203908281cb178401880e518162c245ef801f10ca26746088873013a05ac60681910bee3e44062828f080e05dc0208a9a81cb2c245ef801516660bac018801f04e2304432880e50be617b42038ec50ac614f2072c4910d620a3c3ce81770e7e2a7c5dc4031961226742f080312022304404e81890c0e28d40cd81f3121500c65848873006207cc0d0833f16d6062443c8789033e35ac52e813101c906868078499093e039609a81a080632c2400480e50932037419f803081cb0024584887301ca403c0c488790f12067c020893504161802072c06717be13ac0d2803183422daa017cb09133a28745848873002a2ccc8728a57033e09c40728063116e025c0178dd100a229841b18030834b0cfc58441a1981a2ea423a8c1110e606240cf8c0b0b2619c40548bdf093e3c7c37a853114ba2d64014801d044e266c464419f831209c419c88b70be2264a0cdc873032e066604e801f02d606240208935146a030c1b6841314e9065e5e380f1025225ea0cac3a90469064627384770151020e72982ef01063c020c3c09d02d60cd4530815100a501a60348187182101a600c8068830f061c518418f89ea04445bf41878b8630820bec3a7076905e66bc887082eb2f846bf8b5e82e303142e580c50ba2021a055c1930155055e2fb83c480cb16d4062401f803e00dc0b88065003e055c4cb85cd1521055e1a286ba80cb007c0b08157117a019400f85cd135a0cfc4e8406582ae2bf40ba88bd00c905d60b0801e82e3282c00f85cd17e1007e00f872717e5007e509829502ae2d9c45e8bfd17f6007c2fb88690b6e173c11380c501a20e845ed80fb178505be2e080c482db18542f5416b83da428a036c5f30bf201b20b3c39d018905962e58163874203120abc93902c6055c0b2834715fe2aa457c8161103209c446b826700c646e4721822318e505964b989710b9a249a0b1c33f213d055e4ab8347157902662bc802504f20bd408980992179053e5548b42822f16ac08b414592a62f3a09ac53f137904be5bc8b770bee2dd2094c4f50089043e1a58177219d011629a804481ef03bc45e810e819f03bc08740c5818a0c2c2e680ce818b2b4c4b083b515162d4456980c5173222f48ac40c595162d442e98213003203140948a8b16a2174c109830b01ee4104821862f173d03165458b510ba6084c18587650f4204a407b91ab1e3e2c8c5cf80c514c904a65bd830b171644dc5cf4121824a15c43f540f795a603dc2a1854512c2062402089350fb503de4f0812105ea18fc31d864110860c2c57781890f12253c0208935041628d416386eb01ee2e7c0548b9882433bc45698aef031221dc471848b173e14c41858129093e0ed4090801912c104a67b78b9f17320c2c2fb853113c21944333879d0ec21e7c24583b50252089c2b39129154a097c3028b22825318e4094846907f904a63208a8682432e2c4bc8f8f173102962b580a51419044e17a891e81ef258c8a0885881eb0c9c109894081cf19643f440c7816e02ec2a740c593c214dc5cf40ad8ad646e41388e43028e211a053c399046901ce0398352814b017c6f0408381062e22044c07701d9020e110821480ef0c8403ac357173901ce3648072807300e4056407380721a8a038c50f002e1442037c21d025e18c4319857f0eba12c2036d19d044d01ae6e5851680cb0cfc5b2403d873a3ec200fcc01142a17345ff4005870a0e342d440039c56007c032806b1c1a3524002803d015e000403c806d000601bc49b850d02fe1392037c3a1026901b6715806b1a9201e43f6406b9c5601ac153406580d6)) (q (ReplayFast.packedGroup 6 0x5d60118ab682e3008c575416d80462c9a0b5c023146105960118a7c82c3008c555415b80462aba0abc023101505460118c20829f008c5da413d80462de209ac02317d904c60118b448253008c5e9411f80462d5a078c02316ed038e0118b1e81bb008c5ae40d9804620f206bc0231639033e0118a46817b008c5a040b38046276a055c023130d029601189f28133008c50440978046267a04ac02312a1021601189b680e7008c4e34055804625ba029c02312a900f6011896a805b008c5e8401b80460214011803d003e035c60f809920f6014c5d8801b018a11c45208bcf00ce11fc5f4854709ce33dc40e8b110a1d006e0118053176200f400f80d70132307c83d8073078a006c0048c1d08ea063c5e78067020a2fa200dc023013207cc0298bb1183e00f406b907b00e6007c4458b55003601540bb802d179e43d404b8230805b008c60e8475183e194c1e284ab091e3c843a087450e7e2a943d1874d0ac6199c2ad85f3070e29fc016405580aa0d2c04c805303e606d40db83391e72056c1bb4055804602640f980531762307423a803d183e41ec0398d730f3a1c5c02a8177127a06da02ac023007a007c06b809900e6015460f401b804600f400f80d7013201cc60f888b003600a40a88049069605dc02ac0dd219e019c5e740538046035c04c888b013a05ac04a8055001212bc0f98a3500a60b8c1b581510bb902560118099183a035c00c831480e7008c1e2908900462cf404a8009219a05dc1e28325007a007c06b8c1f183a01cc0338bcf031e04a423a8bb080e7008c01e801f183a307c4438be901ba27fc14781e703c217f42ff8072812b008c866817706ae181401e801f183e04ec5f4893f0ca22f5c887867f0e6e43d40164055804600f400f80d7183e0e6c5e7812901e2260a01ec3c50046422404a81891026008c04a80d7111600f402a82610f1100f601180d7012a06242e48935183a46ac052802f111611944c985ab007a089a052c023012a035c44580a50132164c0c48935102613dc2528048814b008c06b83c50032422204cc023165e260a04ac023010b2b9c5ba403f80462cf45a085f7168900ee0118b1d02ae03a201cca45003d00de24c801e804700dc0118131007e00ea01bc039010a0e7404a8161007202145d38037117a46dc47082791ba63dfa04ac161007202145d38037117a0642042c0230b6100e61da8037004605842b588bd01c602945b990df00be0b441a7403782c200e40118037019e1f1a01fc33f188100de01b8b4a807304c43714023804600e409e4023806e02ac01180390ded00461cf801080470584042803f004502162b891c1016602f413b8924807f05842b88a6f0109008e055803703060ed41cd8161007215c400f8023026a05e454e8949007e12445db402382c202140c180ab006e0ed41cd857123820e3c04a88f30046047c09c8a4b0f3611ec1b5809313cd0256055803703060ed40b083cf0cb600e40bc87851a1a2a7400f91850be608ea042c039006e02ac4814039815600dc1da81611c9a021486182710be6026401c839b0326025409a893300a22b244be403982c2021486186150306200c3bb80ab0072010e72685711652108c0cf82710fd6032c3c18e87008626541a740cb85ca2a6483e409982c202142b880ab03060ed432d83cf013223c40b3409982c202141388e4d013202747c0836b14c102660b080850ae202ac0c183b5013205b4315408580721734055803703060ed406583cf0cb60584042839b0ae2303c0b28bc50b4a13cc8af8d591529032e04280ab006e060c1da839b026a05e43c28d0d019604c460781651af9032e0558037007217343cb408581560214065803716da14dc01b86c6819700dc0558183146600e40a780cb01b105965b4834d1661032e01c85cd12560d3406540d9806e2a9c06c414f806e303c5d58be108ea283a042c161010a02ac0c183b50ae2196c24f83cf11e2190a042c1610156060c1da857100c605b431580ab006e00e404285cd181d02160558085019602ac1a1814e810b02ac01b8039010a03662e68bdc810b05c4055818302c2032c72683b5069a0364042816482e300dc055818300721734598416d8ae2457c0b6824082cb00dc00f8171126604d40ba8179092205920b8c037150a2cd20b3c6430fd6028c6af80a304e246020b2c78f0ea21e1468687870e7e00dc00f89330a2e101c74585f31fbe2eac8198c0e828f0254061413d960a02ae0c180aa81c7361c50640ab807202ac2e880c4815705841d08fe501560e748db80e3028e46e44c881611fca0e8405591b701c6051c1ce91b90d8a198c3c38729026200ec19f8a2b16b504c62e6803881c70e847f280ab0072038c2e686c50cc61e1c394803b14b60d143b740e38b9a2ef206bc3c5067e25341a281308157250c1018238807b06240208a5914ea054419c86410c7618fc30c824110f21a843d68005209e28d452e403980720a2c0b080e302ca22f4498803982ca038c01c803d0156058201ec1650072038c0b0801f0a6a15ac38687eb014617cc56484fb007a031201cc0e3027a00e400f846b13c500e609e8165007213ec0b3403982e214d409e89c902ca038c1928d7916de1e6456487870f1e11341a585f3057a1cfc3a8883f01ae07040ca840700fe145c28d849502f61acc01c87df0f4a) (ReplayFast.packedGroup 6 0x70c10881bd081233cc0fc81f501e603040148241000906f60c8819f014903ce23381f881cf01ac054c1d90742082203bc60501063d4403b88b0814f01ac31d8f19075a3f44053406b803200cc45e801b039218ec3228f19043e03cc10e87fd1fa206f405480e7145e07ac204834b0a6a01ac335421d803607642b3821d044103ce079822c8443066c0d0814f05d6123c29a877d0f3a075a10fc1c3003602a432d81e9841207620e4c01903d2087c0ec81c905de13b478041c9803207a40e1847f043e07640e481f3149a39bc71b88f083d3087c0ec88bd1fca08840f4422d86ae394c51741e99fca31840f481852199087e45e801b003208740c885b70149087610e81510b6e05aa10ec4090a6a43e20f5c47502a107a62b4851918c228bc0f58d890855039e0c881a1029e06542fb80fa815307a40c8814f01ce02a40ca41e9837a102421887150dda087428b853502521cb409a41c9864623642888cdc81db048404c8039003e01fc1c580ec827702940d8819103260bb2076c8130091026609081e880633b9c017821904360c8477385b10cba00c4076833f038d00c610d813b013200bc26981dd064216c40f9823f076a00bc28c80150c0a433409b826d00610266017821b0276134c0e485c3013205ac3288537220a1ca47c1421b83923b9c116821f043500c60bb818502421774018421f876a00bc28c833f038e005417790cd06ae08bc10f421b843600ba117c177030a04840c38030845b13d400440e581ca006a030c061031d08a623281f8844f06442fb814e843b33f40d4421b9dce08661a381d080bb00bc10e803300b90856102887a841301941048086842314d42998134841f123c13940c587c60312106c3e70189082e1f480c4841316f4062420788ee0312102c4e70189080e27880c48403144c25441ff8a2615320fcc513084d07d62898428803f14a400f41e98a56007a0f3c52d003d06ee209801e8347106c00f419d883e007a0c5c18b003d065e210801e831b107400f4189882e007a0bcc543003d05c62a2801e82c7063400f41218312007a08cc4a5003d041e253801e81ef127c00f40d38ca214f2068ce4d0241018e22d8fa4809b3934026403ba36e235a019cee701ae03dc03180e90232034c01d808501d2065c3f980d1034a11d443d85cf02c600ca031c0f701ae018c0e680e9020e04660ce81d8820f03a40bc8569020e05c403383ad034a04641cc834d14a205d2083c0850ad203a40cb84750fe612ac0d187170e52079c5f381ff01d6031423f8ac715b610e425984070102042c74286f5037641f408381f303ea2b8c03c82a305f201c487789b283cf12ac0d280331a9d068e25580850fe61d340cf80eb034a00cc55f40eb81d61ff20cfc5cf018906762db8084823304640b14063803e035c03180e8829715a432e840e81ef0e9c07480d701ee00ec00c81cd02961fcc04281938b6e03440ec414b82e2069401987c881ef00643f988d703990256287895c8017002c04b4063812a03dc0ba814b0036144c3f98019032e018c23a819d02e2019c0d288b909be21ec508911a81ef052c00d85130fe6194c04a88bd003205e40cb8063069a11d424184df01ee22e401940f78ca6025400c819708ea052c00d88bd02f20d34241830101ee019c56340f78296006c02c87fd02e203dc0bc814b0036144c25581e90032065c031847514d60314042819d02ea194c1a685b70326120a0ceca6b018a12ac2b585350fe6067484084070f5617cc0cf87a30ea240cc01982df16a5067e3f9908b0d62076407581a4833b1fcc3a2873f0f461d34845903303b203ac019414ba26e065c7738019012b02540f3809501a6006c01d851302962f5c0ba414b829605c429a83010ca629943ce873f1602067404282870b6e2b1c0c9c0330ffa07620a5d137032e0e6c06285c1074e00ba069c0e9010a034c0a3c5b703b1034e13880d700da00540ba865301a6007c2b880a3080e051c3ce85350ccd051e06b873f01a6007c85b81a5028e019c8408170828f1cfc38b87f301a6007c13880951d8e05dc0d1887706720104759863f06b6065c3f5814681a7064c06940cb84e2400c3f58a57019628ec3fb40d381a6095c7b3819f2006037c74c40d384e2012c0a5863f03f2034a0a5c0ef002a012c1388ec501461fac2108b2d228202c4476833b03fe06340a541ff893e441a0fdc191029e14dc358894503ae17cc861801a83f3063419d41f7823e038c3b181a6815b46dc05641eb85ee15f20f4c09503cf0d0c0bc41e5868e02aa072c56504be3daa059c33f0165008e01180e483c7008c544414580460512018c023006100be011802e80d3008c034400b8046002a036c02300d904be011812e83c3008c4df40f5804603d20efc023167d016e011805a80c3008c0304009804600220a6c02302990776011830c83b3008c113405d804601720ebc02304310756011832683a3008c4fd41cf804625020e6c0230f81072601189c2838f008c4e041c58046275a0e1c0230dd50436011810c8383008c1c341bf804608ba0dec02304f906c6011884e835f008c3e941ad8046223a0d5c023112906a60118bea834f008c5b141a580462bd20d0c0231745066e0118b24832f008c56e419580462e920c8c0231765063e011892e8307008c4b2417b804626120bcc0231585))) (q (q (ReplayFast.packedGroup 6 0x9607c83ad024d008e008849700460cf40f4401f802e379407c8e511b36049c058801e80470e9c1d680170f7603e476680231b36359c0e640238c76005c6f280b103a604e48b9801f80ce3e32008c059074200440ea4017802e03d4524801703aa005c008c01f039d003600f800d073a004c074819f0109003600f80230ad6001401a800d1d86017c0088224804700141094011804a00a42bc8010803f26640054013868a002a008c02b04f21e342f784671295002e00f800502b60034009816504260054067815702c206fc1038011021e002a00fc005001a056c29a8213002a033c329801302ca002c0b081771e421d1439f87a30e9a199c845855b0be607640f089890609004e002809702c2004c2e1802e8027001404b81610742067a006c121003d002e8668005042600b4089801f006a003405a8023036a0b1c7c68013049200e419b833b06d60d9c01f8e07203e0e5c5dd8cad001500fe0028213002600d417682110cc200fc08e8b550a1a05fc671403f80560e0438840398026001401a9141071e0e5c0274023817e43341b681f3161900360028213005a007c01a8023036e00e4006809301f900e600f803903b607fa01cc005042600b401a8023036a0b1c0db90cd0226007c01c809301be036c01f83670082022c0e580ff07020802020c005042600b47bc832d069606dc04082c7036a007c01a80f90e2236941b285e90cb61664108898b00e6021c052816b1ae611d48158438807f001401a8213005a008c0db81b5058e00e406f80b1066e39ec1bb4039800a00d4109802d003e030c050814905ee45041c78395090e04b4707813902ba0e5c6f88211158a33bc67b80c5189100d60778212803f007c03f80af016e02e405d87db0131007e0028213005a007c0ce809903ce11b43a4402da1fa0cec19c863f2361007e0028213003e044c01181b5058e03e4015402383da023a00fc119032e079a007c195029e089c1474005801e0484002809d11b63dd40cc4005800a00bc011801b0aca003c09080690082433449a806b03e2007c1a5802d0132079c298848b0c823d5419d825f1d6200cc175803e805b007c1a5800f0242010449a90cd0046006c034840700fe43048489049132607640c6846500a200e431c863d00923f242d4401f8046006c007812100d2452419b864103ce007c02884070a6243e40ec4023801e04841388bb9067201fc0ce8124801f003c016801b006a008c0078069008a433405e40458322102429a8005005e159432980710c660ba47c283370e8a0d2c3d19068806b008c00781ad014d008e0078023013a236c7ba80a6804701a40078045003617dc002802f0aca14d489b8077032a019c0d0848f0046097c6ca8f69006a066a011c53506720cec1a582e905de3d54329802280ef44dc248865103f61e743b0877d14d2460a022c00f005b09c443b80ef067218fc0a0400f800a00bc0348177008a00cc007801b0aca01dc04e802d04da42941b58078805b0014017806902ee0114019800f0036159403b853500f6024404a802d14ca170c039402d8a6a02f4016865305d6030204ac067073646f404a40c1891e35847904091800a00bc00d85650a6a0c943ce87a10f461d5c39f867b0ea23b1c79084071506050c2378f1d005a05140b68d310c52170c6ca80d50d9d01de00d85350046194c1758071226e17dc532828f0f3a065439f80671e420682038c191081239ac069848f0352019c016400f808a01a429a818102ee09c40388ad7211e101c2f98ec70e8a1e8c333800f03b222dc0264071800a03442d84045800a00bc02280710e861d94302801501c901c6022817700d201dc00a801a808b01a429a817700f601140338071032a07ec6e58d6880e30e6c30291bd0bb601c44ae404585de06140bb807b00d20014017809106ae061c022816f00590116101804481230bbc29a81a11e421d0c3a287650f46075c32e8091003615c40b340918322089c1648eef0cd901de2048ec680d30304048806900ee06ac00290cd126a01443208037067605241d7826d079a341a028c041126a01ac02890cd03ce007c860909114ba1194014857321e62a1a035c0f700d6007a060c09100d2053c0f58005005e030400d856508124334098803305d6039c0338129091e10c438c87590e5643fc78e40e7842204d40a68b148183024403b827101a20ce2048c06900ee00140c08121018209c42b8804d0fd617bc048894b1652095a060c12102ee01a40a781eb02a20014017801b0182019c1088173026903060a7820f0251029e04e8a350372236c0f9836d00f20cdc17b814305f501de2d68005800a04840768041126a01ac063807708ca079c3208119020e0cdc5e5804906d6105203bc0ed0242010449a806b018e0524827864105ee0bd41638c7303cd01ae0b881790fb5001601988bd00360064002853105da019c03581c300ee10240f590f903b21ff472980ea80ef06440d8814f01d617dc0ec81d70ace193c3ce82210ec20c0a035c005003222f400d806b081204ea035c00505da019c45e8019045214c4019806b0c0a433413481811d1207fc234845f19ea2e440e0406b803601ac0ec81c10ace003c87c822115ee123c094406b8ffa06f40358129226e00b2035ce691d7e10c2002c8bd003600640358067014e01dc07383a108fe) (ReplayFast.packedGroup 5 0x4cc8b7400f80020a140058083005e08640194001850a002c302826d06ae4334729800f000204dc099916f000e012c066839909190006007832106ae181400a81c10c2e0a1400590cd1ca63d4409b8001026645bc003874f192e0ddc646815f004e0182007c0150382185c142800b219a394c177800f003a01d4001865f0052001c07b82230711003e30280150382185c142800b0036097c8668177005600a400182110a3a003c01cc39b02f900a6086812b005204fc018c1d322dd00ae30280150382185c0ec8285001609b48668e5305de001c0b1802b0c6a0822015c127021a08ac430802982fe143464940258c0a09b400290cd1ca60bbc32e8025021a04ac014822b0ad2052c0fe80c9021205fc2868c910056084408c4029804a088c10d40258c0a1d3c002826d06ae43340f7813322de00941118030804b123408c899a8043001402d80ab004200d402a8025074203ec01e4025805e00140e84021800a0084011c1d1005d008600281af0326063a003c007031602fc01980b1029218fc00285830071001e00382e304d20a82003c0210c7e00a401280cb05de008c003863f0c76190483e82c1007e040c35085b0807f424486085a90b6100a60148021000e0e5c01f4007a006006c0198023005e0a84320800504be0ccc0f384071d560d1c3b3817b000e060a014c01d00420bbc01182f70c76190483e818d0052040a01fc02105ee0bbc31d8641004a00740c481e702060ccc150907d005304542d8402585ee19048a08057013641f415281bb0666079a011c63f0b0500860198005004600cc0108025000a00a47f28039843200ba01ac055040e0852016c0f7067900a600d800503b2045c017864f0bee01947e8839d074a3dfc3fb816304be0cdc8339128804b09c40708ec0804300cc00281e4803f09c419a82f505ee423c56b8467067203bc00f80210316009404d8154804b027c00e894a804309c419a82f7211e2b5c2338339009a45bc69481a304b1007e138833505ee0ce456b80b1011a45bc0cb9140802300340e74003800600441da4017840e03a2001c01f02d2005c19180090022007c1d381c308fe32240018c3b02a6082c66e84cd19b1000e0088ae300223ee400f80171ca206cc00181ce803f0e9c0128021008e007a012c02102360e640128519179500966b381ce80470d1c0bd402180460034761802502460e9c010856f005100860118025073204e409181590a0a0e9c07c8011092e008403d914111020cf426c84db0b3e109403184670382070c6768c47041a33e2010c023004a0e6409183a701f200a40108049039d00a61cc88a300fa06bc1a487f702ad)) (q (ReplayFast.packedGroup 4 0x1200fc00b068e0082009c005015216c2007c0370205001600281d5002200160198005039a003c00583470042004c01d80ac8027007c007800b068e008400280ab04e201b400080530ca6004c01e8061028e430c2b8861501461ddc20380432142068a00fc00f00160d1c01080050026099c01785c300c1004e0078001000a0d1c02981af00160084055827100da004c172818f028e430c58b835b003e0ce415281770316085c31686e1215d004e007800b00420014055827100da000402986530546400c00f821706960f4a007c1cf000b0cfc012800f0216004c002800b027a03740e281a703be044400481f31dd2047c85f9032804b004c002833f038e002c19f8013000a03640128013000a02ca007c013000a02cc0058013000a0cfc0f1813d004e07140ef81a71db63b7c39485f30bf204bc3a681d90ab63a2c237800f0039009e0098005067e04f40f18027005201bc0174029800a03640058019003a051c075820316fe12cc016873105d20c6a013c013000a002c19f80d900ba00962db81d901d6067a009c01303a9007623a811e801703a40ee8347068a002c0bd4015867e035a007c8c10345001e19f81a480030054000800f004a4334142800b1ca6001c01882850016003c0008e53000e007486681090296086a00ed0cd026e) (q (ReplayFast.packedGroup 3 0x46002839b001e003400080030036075401983a1005e159419f812f03ed003e002800f006e0044853800100061752008c00d0399003e00681d5000a003400980030066002c0e6833f0022069c09e88cf023e077c10282150ab604bc3a6800f0e2e12fa007c0370006003c8c68442802300641da400d802200cc00680050006004c00f90c30be6002c1a380ab006a0e84011401f8022007c019400180260014001865d004200040444021804200cc0ea4021867e071c0108013000a000c2b483a108fe070c1cc83ad004e0844176802506421c2a013c003006e2e0403d80c702010096002800304220bb466f40218072) (ReplayFast.packedGroup 2 0x14001800b000e002c00a800b00120014001800f042200040a6833f02ea005c10287dc801700240028003001e003400980f1034e04f41038205042a446c2f99199025d002600681d500020014008800f001a000c108803301de00141cd80030016073419f8445034e038c00e81050011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29460 : (runProg 6 (evenMask 217) (s29460,get4 s29460 0) p29460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h75 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29460 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4239,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5156 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1857 98),(R (R Z5837 u124 124) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2836⟩,⟨⟨Z247,(R Z4707 u127 127),Z247,Z247⟩,⟨Z1074,Z5277,Z1074,Z1074⟩,⟨(R Z2078 u112 112),Z7078,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3341⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4874 u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1341,(R (R Z5396 u90 90) u127 127),Z1341,Z1341⟩,Z2266,Z3644⟩,⟨⟨Z628,(R Z5049 u124 124),Z628,Z628⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5670 u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u98 Z2596 98),Z3840⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4304 u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5183 u84 84),Z897,Z897⟩,⟨Z1914,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1914,Z1914⟩,(R u52 Z2884 52)⟩,⟨⟨Z296,(R Z4754 u84 84),Z296,Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5305 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z7430,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386⟩,⟨⟨Z479,(R Z4909 u84 84),Z479,Z479⟩,⟨(R u96 Z1426 96),(R Z5451 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2334,Z3691⟩,⟨⟨(R u30 Z658 30),(R (R Z5072 u84 84) u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u98 Z1752 98),Z5708,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2661 u116 116),Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4504 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5211,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u98 Z1963 98),Z6864,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z4787 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5337 u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2214 u11 11),(R Z7593 u28 28),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3498⟩,⟨⟨(R u75 Z538 75),(R Z4935 u124 124),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5506 u120 120) u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2427,Z3737⟩,⟨⟨(R u7 Z713 7),(R Z5096 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5762,Z1789,Z1789⟩,(R u52 Z2678 52),Z4076⟩⟩,⟨⟨⟨Z182,Z4631,Z182,Z182⟩,⟨Z1044,(R Z5256 u124 124),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6897,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u71 Z364 71),Z4845,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u32 32),(R Z5373 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2243 48),(R Z7762 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3563⟩,⟨⟨(R u75 Z578 75),(R Z5000 u124 124),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R Z1605 u127 127),(R Z5556 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3803⟩,⟨⟨(R u48 Z765 48),(R Z5129 u84 84),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u52 Z1824 52),(R Z5806 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R Z2744 u54 54) u61 61),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4247 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R Z5163 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5857 u120 120),Z1879,Z1879⟩,Z2846⟩,⟨⟨Z270,(R Z4715 u124 124),Z270,Z270⟩,⟨Z1079,(R Z5284 u127 127),Z1079,Z1079⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7132 u28 28),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3355⟩,⟨⟨(R u65 Z431 65),(R Z4891 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R (R Z5406 u90 90) u124 124),Z1369,Z1369⟩,Z2283,Z3651⟩,⟨⟨Z635,(R (R Z5057 u84 84) u90 90),Z635,Z635⟩,⟨(R u65 Z1701 65),(R Z5684 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2620 52),Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4347,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R Z5187 u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1922,Z6793,Z1922,Z1922⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4760 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5309 u127 127),Z1129,Z1129⟩,⟨Z2131,(R Z7491 u28 28),Z2131,Z2131⟩,Z3413⟩,⟨⟨Z488,(R Z4915 u84 84),Z488,Z488⟩,⟨Z1461,Z5475,Z1461,Z1461⟩,(R (R Z2344 u110 110) u125 125),Z3708⟩,⟨⟨(R Z674 u46 46),(R (R Z5078 u84 84) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u98 Z1756 98),(R Z5741 u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2665,Z4028⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4539,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z969 u67 67),(R Z5221 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1984 7),Z6878,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4798 u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5354 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u75 Z2222 75),Z7622,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3505⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4944 u90 90),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5524,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2449 u112 112),Z3756⟩,⟨⟨(R u7 Z725 7),(R Z5103 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R Z5778 u127 127),Z1794,Z1794⟩,(R u52 Z2682 52),Z4103⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4644 u124 124),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1051,Z5260,Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6928,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4850,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5379 u90 90) u120 120),Z1235,Z1235⟩,⟨(R u48 Z2248 48),Z7822,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3570⟩,⟨⟨(R u75 Z582 75),(R Z5018 u120 120),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R u96 Z1640 96),(R Z5574 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2535 121),Z3818⟩,⟨⟨(R Z779 u32 32),(R Z5134 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u52 Z1828 52),(R Z5812 u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R (R Z2766 u118 118) u125 125),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4259 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z5169 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R (R Z5862 u124 124) u127 127),Z1897,Z1897⟩,Z2851⟩,⟨⟨Z287,(R (R Z4727 u120 120) u127 127),Z287,Z287⟩,⟨Z1088,(R Z5289 u120 120),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z7167,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨Z456,(R Z4896 u124 124),Z456,Z456⟩,⟨(R u75 Z1375 75),(R (R Z5411 u90 90) u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R (R Z2294 u112 112) u124 124),Z3666⟩,⟨⟨Z647,(R Z5062 u84 84),Z647,Z647⟩,⟨(R u98 Z1740 98),(R Z5696 u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2651,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z5192 u84 84) u124 124) u127 127),Z917,Z917⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6807,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4765 u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5318 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7527 u28 28),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R Z492 u90 90),(R (R Z4920 u84 84) u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1487,(R Z5496 u120 120),Z1487,Z1487⟩,Z2401,Z3715⟩,⟨⟨Z689,(R (R Z5083 u84 84) u90 90),Z689,Z689⟩,⟨(R u98 Z1760 98),(R Z5748 u124 124),(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u52 Z2670 52),(R Z4043 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4551 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5232 u120 120),Z976,Z976⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z340 7),(R Z4823 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5360 u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u75 Z2228 75),(R Z7693 u28 28),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3521⟩,⟨⟨Z559,(R (R Z4950 u90 90) u124 124),Z559,Z559⟩,⟨Z1571,(R Z5530 u124 124),Z1571,Z1571⟩,(R Z2453 u127 127),Z3762⟩,⟨⟨(R u71 Z740 71),(R Z5107 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,(R (R Z5786 u120 120) u124 124),Z1805,Z1805⟩,(R u52 Z2686 52),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4684 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5267 u127 127),Z1058,Z1058⟩,⟨(R u48 Z2041 48),(R Z6961 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3318⟩,⟨⟨Z387,Z4859,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5384 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2253 48),Z7833,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3591⟩,⟨⟨Z590,(R Z5033 u120 120),Z590,Z590⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5579 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u121 Z2544 121),Z3824⟩,⟨⟨Z795,(R Z5143 u84 84),Z795,Z795⟩,⟨(R u52 Z1838 52),(R Z5825 u120 120),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2771 u125 125),(R (R Z4180 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4284 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5179 u84 84),Z875,Z875⟩,⟨Z1903,(R (R Z5867 u120 120) u127 127),Z1903,Z1903⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨Z291,(R Z4748 u120 120),Z291,Z291⟩,⟨Z1105,(R Z5300 u120 120),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z7322 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380⟩,⟨⟨Z467,(R Z4904 u84 84),Z467,Z467⟩,⟨(R u75 Z1381 75),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R (R Z2318 u46 46) u61 61),Z3674⟩,⟨⟨Z653,(R Z5067 u84 84),Z653,Z653⟩,⟨(R u98 Z1746 98),(R Z5703 u124 124),(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2657,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4412 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R Z5202 u90 90),Z942,Z942⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z6841 u28 28),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),Z4775,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7588 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3469⟩,⟨⟨(R u75 Z526 75),Z4929,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5501 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u48 Z2409 48),Z3722⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1764 98),Z5756,(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R u52 Z2674 52),Z4055⟩⟩,⟨⟨⟨Z162,(R Z4584 u124 124),Z162,Z162⟩,⟨(R u52 Z983 52),Z5249,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z344 7),Z4839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u32 32),(R Z5369 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u75 Z2234 75),(R Z7749 u28 28),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3546⟩,⟨⟨(R u75 Z574 75),Z4973,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u96 Z1581 96),Z5542,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u48 Z2472 48),Z3778⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5112 u84 84) u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1815 u67 67),(R Z5793 u120 120),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2738,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4699 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,Z5273,Z1067,Z1067⟩,⟨Z2053,(R Z6997 u28 28),Z2053,Z2053⟩,Z3333⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4866 u124 124),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1282 u90 90),(R Z5391 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2258,Z7845,Z2258,Z2258⟩,Z3611⟩,⟨⟨Z615,(R Z5044 u120 120),Z615,Z615⟩,⟨Z1659,(R (R Z5586 u124 124) u127 127),Z1659,Z1659⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨(R Z806 u112 112),(R Z5151 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1849,(R Z5830 u124 124),Z1849,Z1849⟩,Z2830,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4241 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5157 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1859 98),(R Z5854 u120 120),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2838⟩,⟨⟨Z267,(R Z4708 u127 127),Z267,Z267⟩,⟨Z1075,Z5279,Z1075,Z1075⟩,⟨(R Z2079 u120 120),Z7079,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3351⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4875 u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1363 u28 28),(R Z5403 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2270,Z3645⟩,⟨⟨Z629,(R Z5052 u124 124),Z629,Z629⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5676,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4307 u90 90) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5184 u84 84) u120 120),Z909,Z909⟩,⟨Z1919,Z6713,Z1919,Z1919⟩,(R u52 Z2885 52)⟩,⟨⟨(R u7 Z304 7),(R Z4756 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5306 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z7440,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨Z481,(R Z4911 u84 84),Z481,Z481⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5452 u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,Z2336,Z3694⟩,⟨⟨(R u30 Z660 30),(R (R Z5074 u84 84) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u98 Z1753 98),(R Z5715 u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2662 u116 116),Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4508 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5214,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6865,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4793 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5338 u90 90) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2217,(R Z7594 u28 28),Z2217,Z2217⟩,Z3500⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4936 u127 127),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5507 u120 120) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2438,Z3738⟩,⟨⟨(R u7 Z714 7),(R Z5097 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z5766 u124 124),Z1790,Z1790⟩,(R u52 Z2679 52),Z4092⟩⟩,⟨⟨⟨Z185,(R Z4639 u120 120),Z185,Z185⟩,⟨Z1046,(R Z5257 u127 127),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6898,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4846 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1210 96),(R Z5374 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2245,(R Z7763 u28 28),Z2245,Z2245⟩,Z3564⟩,⟨⟨(R u75 Z579 75),Z5006,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u96 Z1637 96),(R Z5557 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2507,Z3805⟩,⟨⟨(R u48 Z771 48),(R Z5130 u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1825,(R Z5808 u120 120),Z1825,Z1825⟩,Z2757,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4248 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5166 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5858 u124 124),Z1893,Z1893⟩,Z2848⟩,⟨⟨Z284,(R Z4716 u124 124),Z284,Z284⟩,⟨(R u30 Z1081 30),Z5286,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2083,(R Z7133 u28 28),Z2083,Z2083⟩,Z3357⟩,⟨⟨Z440,(R Z4892 u124 124),Z440,Z440⟩,⟨(R u75 Z1370 75),(R (R Z5407 u90 90) u127 127),(R u75 Z1370 75),(R u75 Z1370 75)⟩,(R (R Z2289 u112 112) u124 124),Z3661⟩,⟨⟨Z641,(R Z5058 u84 84),Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z5685 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2623 52),Z3861⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4352,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5188 u84 84) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,Z6795,Z1923,Z1923⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z316 7),(R Z4762 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5310 u120 120) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7500,Z2136,Z2136⟩,Z3415⟩,⟨⟨(R Z489 u90 90),(R Z4916 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1473 u61 61),(R Z5478 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2345 u110 110) u125 125),Z3710⟩,⟨⟨Z679,(R (R Z5079 u84 84) u90 90),Z679,Z679⟩,⟨(R u98 Z1757 98),(R Z5742 u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u52 Z2667 52),Z4031⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4543 u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z971,Z5223,Z971,Z971⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R Z4811 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5355 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2223,Z7623,Z2223,Z2223⟩,Z3506⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4946 u90 90),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,(R (R Z2450 u112 112) u127 127),Z3758⟩,⟨⟨(R u71 Z733 71),(R Z5104 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1796,(R Z5780 u120 120),Z1796,Z1796⟩,(R u52 Z2683 52),Z4107⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4675,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1053,Z5264,Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z6931,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4853,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5380 u90 90) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2249 48),Z7823,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3572⟩,⟨⟨Z583,(R Z5019 u124 124),Z583,Z583⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5575 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u121 Z2538 121),Z3821⟩,⟨⟨Z785,(R (R Z5135 u84 84) u120 120),Z785,Z785⟩,⟨(R u52 Z1835 52),(R (R Z5814 u120 120) u124 124),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R (R Z2767 u118 118) u125 125),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4260 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z5170 u84 84) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5863 u120 120),Z1899,Z1899⟩,Z2863⟩,⟨⟨Z288,(R (R Z4731 u124 124) u127 127),Z288,Z288⟩,⟨(R u30 Z1090 30),(R Z5290 u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2099 57),Z7169,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3375⟩,⟨⟨Z459,(R Z4899 u124 124),Z459,Z459⟩,⟨(R u75 Z1377 75),(R (R Z5412 u90 90) u120 120),(R u75 Z1377 75),(R u75 Z1377 75)⟩,Z2295,Z3670⟩,⟨⟨Z649,(R Z5063 u84 84),Z649,Z649⟩,⟨(R u98 Z1741 98),(R Z5697 u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2652,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5194 u90 90),Z926,Z926⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z6808 u28 28),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4766 u84 84) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5321 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z7565,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u75 Z522 75),(R Z4921 u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1490,(R Z5497 u124 124),Z1490,Z1490⟩,(R u48 Z2402 48),Z3716⟩,⟨⟨(R Z699 u94 94),(R (R Z5084 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1761 98),(R (R Z5750 u120 120) u124 124),(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R u52 Z2671 52),(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z141,Z4571,Z141,Z141⟩,⟨(R u52 Z977 52),(R Z5233 u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z341 7),(R Z4824 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,(R (R Z5361 u90 90) u124 124),Z1177,Z1177⟩,⟨(R u75 Z2230 75),(R Z7696 u28 28),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3522⟩,⟨⟨Z561,(R Z4963 u120 120),Z561,Z561⟩,⟨(R Z1574 u32 32),(R Z5531 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u48 Z2459 48),Z3763⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5109 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1808,(R (R Z5788 u124 124) u127 127),Z1808,Z1808⟩,Z2719,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4688 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,Z5268,Z1060,Z1060⟩,⟨Z2042,Z6978,Z2042,Z2042⟩,Z3319⟩,⟨⟨(R u1 Z392 1),Z4862,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5387 u90 90) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2254 48),Z7834,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3606⟩,⟨⟨Z592,(R Z5034 u124 124),Z592,Z592⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5580 u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u121 Z2547 121),Z3825⟩,⟨⟨(R u96 Z796 96),(R (R Z5146 u84 84) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u98 Z1845 98),(R Z5826 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2825,(R (R Z4184 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4291 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z5180 u84 84) u120 120),Z877,Z877⟩,⟨Z1905,(R (R Z5868 u124 124) u127 127),Z1905,Z1905⟩,(R Z2874 u120 120)⟩,⟨⟨Z292,(R Z4749 u124 124),Z292,Z292⟩,⟨Z1108,(R Z5301 u124 124),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z7358 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨Z470,(R (R Z4905 u84 84) u90 90),Z470,Z470⟩,⟨(R u75 Z1384 75),(R (R (R Z5416 u90 90) u120 120) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R (R Z2319 u46 46) u61 61),Z3675⟩,⟨⟨Z654,(R Z5068 u84 84),Z654,Z654⟩,⟨(R u98 Z1749 98),(R (R Z5705 u120 120) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2658,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4415 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5204 u90 90),Z943,Z943⟩,⟨(R u98 Z1951 98),(R Z6843 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),Z4776,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5328 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z7590 u28 28),Z2189,Z2189⟩,Z3470⟩,⟨⟨(R u75 Z529 75),Z4931,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5502 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u48 Z2411 48),Z3729⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5090 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,(R u52 Z2675 52),(R Z4060 u90 90)⟩⟩,⟨⟨⟨Z163,Z4603,Z163,Z163⟩,⟨(R u52 Z986 52),Z5250,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2007 71),Z6894,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),Z4840,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R (R Z5370 u90 90) u120 120),Z1205,Z1205⟩,⟨(R u75 Z2235 75),(R Z7753 u28 28),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3547⟩,⟨⟨(R u75 Z575 75),(R Z4976 u120 120),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u96 Z1582 96),(R Z5548 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3780⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5113 u84 84) u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1817 u67 67),(R Z5794 u124 124),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z2740 u54 54) u61 61),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4700 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z5274 u120 120),Z1070,Z1070⟩,⟨Z2057,Z7053,Z2057,Z2057⟩,Z3335⟩,⟨⟨(R u65 Z418 65),Z4868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1294 30),(R Z5393 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u48 Z2259 48),Z7847,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3613⟩,⟨⟨Z620,(R Z5045 u124 124),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5661 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2556,Z3833⟩,⟨⟨Z811,(R Z5152 u84 84),Z811,Z811⟩,⟨Z1851,(R Z5833 u124 124),Z1851,Z1851⟩,Z2832,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4243 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5159 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u116 116),(R Z5855 u124 124),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2839⟩,⟨⟨Z268,(R Z4711 u120 120),Z268,Z268⟩,⟨Z1076,(R Z5282 u120 120),Z1076,Z1076⟩,⟨(R (R Z2080 u112 112) u120 120),Z7096,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3352⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4881 u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5404 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,Z2272,Z3647⟩,⟨⟨Z631,(R (R Z5054 u120 120) u124 124),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z5677 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4308 u90 90) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5185 u84 84) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1920,Z6735,Z1920,Z1920⟩,Z2888⟩,⟨⟨(R u7 Z306 7),(R Z4757 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5307 u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z7449 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨Z484,(R Z4912 u84 84),Z484,Z484⟩,⟨Z1447,(R Z5462 u124 124),Z1447,Z1447⟩,Z2339,Z3696⟩,⟨⟨Z663,(R (R Z5076 u84 84) u90 90),Z663,Z663⟩,⟨(R u98 Z1754 98),(R Z5723 u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2663 u116 116),Z3984⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4531,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5219 u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1977,Z6874,Z1977,Z1977⟩,Z3018⟩,⟨⟨Z334,(R (R Z4796 u90 90) u120 120),Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z5352 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u75 Z2219 75),(R Z7596 u28 28),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3501⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4938 u90 90),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5508 u124 124) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2440,Z3739⟩,⟨⟨(R u7 Z719 7),(R (R Z5099 u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z5776 u120 120),Z1791,Z1791⟩,(R u52 Z2680 52),Z4099⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4640 u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1047,Z5258,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z6900,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231⟩,⟨⟨(R u71 Z366 71),(R Z4847 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1222 96),(R Z5376 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2246,(R Z7765 u28 28),Z2246,Z2246⟩,Z3568⟩,⟨⟨(R u75 Z580 75),(R Z5010 u124 124),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u96 Z1638 96),(R Z5563 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u57 Z2512 57),Z3806⟩,⟨⟨(R u48 Z773 48),(R Z5132 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u52 Z1826 52),(R Z5809 u124 124),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2758,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4251 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5167 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R Z5860 u120 120) u124 124),Z1894,Z1894⟩,Z2849⟩,⟨⟨Z285,(R (R Z4723 u120 120) u124 124),Z285,Z285⟩,⟨Z1082,Z5287,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z7136 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3359⟩,⟨⟨Z452,(R Z4893 u127 127),Z452,Z452⟩,⟨Z1372,(R (R Z5409 u90 90) u120 120),Z1372,Z1372⟩,(R (R Z2291 u112 112) u124 124),Z3663⟩,⟨⟨Z644,(R Z5059 u84 84),Z644,Z644⟩,⟨(R u65 Z1704 65),Z5693,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2625,Z3862⟩⟩,⟨⟨⟨Z35,(R Z4363 u124 124),Z35,Z35⟩,⟨(R Z915 u90 90),(R (R (R Z5190 u84 84) u120 120) u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z6796 u28 28),Z1924,Z1924⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z317 7),(R Z4763 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5311 u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z7512 u28 28),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,Z3417⟩,⟨⟨(R Z490 u90 90),(R (R Z4918 u84 84) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1484,(R Z5479 u124 124),Z1484,Z1484⟩,(R (R Z2346 u110 110) u125 125),Z3712⟩,⟨⟨Z680,(R (R Z5080 u84 84) u90 90),Z680,Z680⟩,⟨(R u98 Z1758 98),(R Z5744 u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u52 Z2668 52),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4547 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z5229,Z973,Z973⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),Z4816,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5357 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u75 Z2224 75),(R Z7648 u28 28),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3517⟩,⟨⟨Z546,(R Z4948 u90 90),Z546,Z546⟩,⟨Z1566,Z5528,Z1566,Z1566⟩,(R (R Z2451 u112 112) u127 127),Z3759⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5105 u84 84),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1797,(R Z5781 u124 124),Z1797,Z1797⟩,(R u52 Z2684 52),(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4679,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1054,(R Z5265 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4856 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5381 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z7826,Z2250,Z2250⟩,Z3575⟩,⟨⟨Z586,(R Z5026 u120 120),Z586,Z586⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5576 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u121 Z2541 121),Z3822⟩,⟨⟨(R u96 Z787 96),(R (R Z5136 u84 84) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1836,(R (R Z5816 u124 124) u127 127),Z1836,Z1836⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4177 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4267 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5171 u84 84) u127 127),Z859,Z859⟩,⟨Z1900,(R Z5864 u124 124),Z1900,Z1900⟩,Z2864⟩,⟨⟨Z289,(R (R Z4732 u124 124) u127 127),Z289,Z289⟩,⟨(R u30 Z1093 30),(R Z5291 u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2102 57),Z7301,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3376⟩,⟨⟨Z461,(R (R Z4901 u120 120) u124 124),Z461,Z461⟩,⟨Z1378,(R (R Z5413 u90 90) u124 124),Z1378,Z1378⟩,Z2310,Z3671⟩,⟨⟨Z651,(R Z5064 u84 84),Z651,Z651⟩,⟨(R u98 Z1743 98),(R Z5699 u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2655,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4403,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z5196 u90 90),Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),Z6817,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z322 71),(R (R Z4767 u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5324 u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2171 98),(R Z7568 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3447⟩,⟨⟨(R u75 Z523 75),Z4923,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5498 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u48 Z2404 48),Z3718⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5085 u84 84) u90 90) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1762 98),(R (R Z5752 u124 124) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R u52 Z2672 52),(R Z4049 u84 84)⟩⟩,⟨⟨⟨Z153,(R Z4579 u120 120),Z153,Z153⟩,⟨(R u52 Z980 52),Z5247,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z342 7),(R Z4825 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5362 u90 90) u127 127),Z1182,Z1182⟩,⟨Z2232,Z7723,Z2232,Z2232⟩,Z3524⟩,⟨⟨Z564,(R Z4964 u124 124),Z564,Z564⟩,⟨Z1579,(R Z5539 u120 120),Z1579,Z1579⟩,(R u48 Z2461 48),Z3775⟩,⟨⟨(R u71 Z745 71),(R Z5110 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u67 67),Z5790,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2731,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,Z5269,Z1062,Z1062⟩,⟨(R u48 Z2044 48),Z6979,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3322⟩,⟨⟨(R u1 Z395 1),Z4863,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R (R Z5388 u90 90) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2255 48),Z7836,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3609⟩,⟨⟨Z598,Z5042,Z598,Z598⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5582 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u121 Z2548 121),Z3826⟩,⟨⟨(R u96 Z798 96),(R Z5148 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u98 Z1846 98),(R Z5827 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2826,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4295 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5181 u84 84) u124 124),Z879,Z879⟩,⟨Z1908,(R (R Z5869 u120 120) u124 124),Z1908,Z1908⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z293,(R Z4751 u84 84),Z293,Z293⟩,⟨Z1114,(R Z5302 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z7413 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨Z473,(R Z4906 u84 84),Z473,Z473⟩,⟨(R u75 Z1386 75),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R (R Z2320 u46 46) u61 61),Z3677⟩,⟨⟨(R u30 Z655 30),(R (R Z5070 u84 84) u120 120),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u98 Z1750 98),(R (R Z5706 u120 120) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2659,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4416 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R Z5205 u90 90) u120 120),Z958,Z958⟩,⟨Z1954,(R Z6844 u28 28),Z1954,Z1954⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),Z4778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5332 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z7591 u28 28),Z2194,Z2194⟩,Z3471⟩,⟨⟨(R u75 Z531 75),Z4933,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1499 u125 125),(R Z5504 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2413,Z3733⟩,⟨⟨Z705,(R Z5092 u84 84),Z705,Z705⟩,⟨Z1787,(R Z5758 u120 120),Z1787,Z1787⟩,(R u52 Z2676 52),Z4067⟩⟩,⟨⟨⟨Z164,(R Z4611 u120 120),Z164,Z164⟩,⟨(R u52 Z989 52),Z5254,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2010 71),Z6895,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),Z4841,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u32 32),(R (R Z5371 u90 90) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2236,(R Z7759 u28 28),Z2236,Z2236⟩,Z3550⟩,⟨⟨(R u75 Z576 75),(R Z4977 u124 124),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u96 Z1584 96),(R Z5549 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3782⟩,⟨⟨(R u71 Z751 71),(R (R Z5114 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z5804 u120 120),Z1818,Z1818⟩,(R (R Z2741 u54 54) u61 61),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4703 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z5275 u124 124),Z1072,Z1072⟩,⟨Z2069,Z7064,Z2069,Z2069⟩,Z3337⟩,⟨⟨(R u65 Z421 65),Z4870,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1305 30),(R (R Z5394 u90 90) u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u48 Z2260 48),Z3620⟩,⟨⟨Z621,(R Z5046 u127 127),Z621,Z621⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5663,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2560,Z3835⟩,⟨⟨(R u1 Z814 1),(R (R Z5154 u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,(R (R Z5835 u120 120) u124 124),Z1853,Z1853⟩,Z2833,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4244 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5162 u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5856 u127 127),Z1871,Z1871⟩,Z2840⟩,⟨⟨Z269,(R Z4713 u124 124),Z269,Z269⟩,⟨Z1077,(R Z5283 u124 124),Z1077,Z1077⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7097 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3353⟩,⟨⟨(R u65 Z430 65),(R Z4882 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5405 u90 90) u120 120),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,Z2277,Z3649⟩,⟨⟨Z632,(R (R Z5056 u124 124) u127 127),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5678 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2619 52),Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5186 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1921,Z6737,Z1921,Z1921⟩,(R u52 Z2897 52)⟩,⟨⟨(R u7 Z314 7),(R Z4758 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5308 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z7490,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩,⟨⟨(R Z487 u90 90),(R Z4913 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u30 Z1455 30),(R Z5471 u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R (R Z2342 u110 110) u125 125),Z3707⟩,⟨⟨(R u30 Z669 30),(R (R Z5077 u84 84) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 Z1755 98),(R Z5740 u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R Z2664 u116 116),Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4535,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5220 u124 124),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z6877,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4797 u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5353 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2220,Z7612,Z2220,Z2220⟩,Z3503⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4940 u90 90),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5521,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2448 u112 112) u127 127),Z3754⟩,⟨⟨(R u7 Z720 7),(R (R Z5100 u84 84) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,(R Z5777 u124 124),Z1793,Z1793⟩,(R u52 Z2681 52),Z4100⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4643 u124 124),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1049,Z5259,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6920,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4848 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5378 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u48 Z2247 48),(R Z7767 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3569⟩,⟨⟨(R u75 Z581 75),Z5015,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5564 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u57 Z2518 57),Z3808⟩,⟨⟨(R u48 Z776 48),(R Z5133 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1827,(R Z5810 u127 127),Z1827,Z1827⟩,Z2761,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4255 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5168 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R (R Z5861 u120 120) u127 127),Z1895,Z1895⟩,Z2850⟩,⟨⟨Z286,(R (R Z4724 u120 120) u124 124),Z286,Z286⟩,⟨(R u30 Z1084 30),Z5288,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2089 57),Z7160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨Z453,(R Z4895 u120 120),Z453,Z453⟩,⟨(R u75 Z1373 75),(R (R Z5410 u90 90) u124 124),(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R (R Z2293 u112 112) u124 124),Z3665⟩,⟨⟨Z646,(R Z5061 u84 84),Z646,Z646⟩,⟨(R u98 Z1739 98),(R Z5695 u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2632,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4367 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5191 u84 84) u120 120) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,Z6805,Z1928,Z1928⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z318 71),(R Z4764 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5312 u124 124) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7526 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R Z491 u90 90),(R (R Z4919 u84 84) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1485,(R Z5480 u127 127),Z1485,Z1485⟩,(R Z2347 u125 125),Z3713⟩,⟨⟨Z683,(R (R Z5082 u84 84) u90 90),Z683,Z683⟩,⟨(R u98 Z1759 98),(R Z5745 u124 124),(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R u52 Z2669 52),(R Z4039 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4548 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z974 52),Z5231,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z339 7),Z4821,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5359 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2226,(R Z7692 u28 28),Z2226,Z2226⟩,Z3519⟩,⟨⟨Z557,(R (R Z4949 u90 90) u120 120),Z557,Z557⟩,⟨Z1569,(R Z5529 u120 120),Z1569,Z1569⟩,(R (R Z2452 u112 112) u127 127),Z3760⟩,⟨⟨(R u71 Z739 71),(R Z5106 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1799,(R Z5784 u124 124),Z1799,Z1799⟩,(R u52 Z2685 52),(R Z4112 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4683 u120 120),Z194,Z194⟩,⟨Z1056,(R Z5266 u124 124),Z1056,Z1056⟩,⟨Z2030,Z6942,Z2030,Z2030⟩,Z3317⟩,⟨⟨Z386,(R Z4857 u124 124),Z386,Z386⟩,⟨(R u121 Z1274 121),(R Z5382 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z7827,Z2252,Z2252⟩,Z3579⟩,⟨⟨Z589,(R Z5027 u124 124),Z589,Z589⟩,⟨(R u96 Z1649 96),(R Z5578 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨(R u96 Z790 96),(R Z5142 u84 84),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u52 Z1837 52),Z5824,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4179 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4271 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5178 u84 84),Z864,Z864⟩,⟨Z1902,(R (R Z5866 u120 120) u124 124),Z1902,Z1902⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨Z290,(R Z4733 u84 84),Z290,Z290⟩,⟨Z1103,Z5299,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z7303,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3378⟩,⟨⟨Z462,(R (R Z4903 u124 124) u127 127),Z462,Z462⟩,⟨(R u75 Z1379 75),(R (R Z5414 u90 90) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R (R Z2316 u46 46) u61 61),Z3672⟩,⟨⟨Z652,(R Z5065 u84 84),Z652,Z652⟩,⟨(R u98 Z1744 98),(R Z5700 u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2656,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4411 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z5200 u90 90),Z940,Z940⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z6829 u28 28),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),Z4772,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5325 u90 90) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2177 98),(R Z7578 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3452⟩,⟨⟨(R u75 Z525 75),Z4925,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5500 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u48 Z2407 48),Z3719⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1763 98),Z5755,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u52 Z2673 52),(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4583 u124 124),Z158,Z158⟩,⟨Z982,Z5248,Z982,Z982⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z343 7),Z4838,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R Z5363 u90 90),Z1195,Z1195⟩,⟨(R u75 Z2233 75),Z7729,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3545⟩,⟨⟨(R u75 Z573 75),Z4971,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u96 Z1580 96),(R Z5540 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u48 Z2463 48),Z3776⟩,⟨⟨(R u71 Z746 71),(R Z5111 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u67 67),Z5791,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2735,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4695,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z5271,Z1064,Z1064⟩,⟨(R u48 Z2047 48),(R Z6996 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3326⟩,⟨⟨(R u1 Z396 1),(R Z4865 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R Z5389 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z7843,Z2256,Z2256⟩,Z3610⟩,⟨⟨Z599,Z5043,Z599,Z599⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5584 u120 120) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u121 Z2550 121),Z3829⟩,⟨⟨(R u96 Z801 96),(R Z5149 u84 84),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u98 Z1848 98),(R Z5829 u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2827,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4303 u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5182 u84 84) u127 127),Z882,Z882⟩,⟨Z1911,(R (R Z5871 u124 124) u127 127),Z1911,Z1911⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z295,(R (R Z4752 u84 84) u90 90),Z295,Z295⟩,⟨(R Z1123 u94 94),(R Z5304 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z7419,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385⟩,⟨⟨Z477,(R Z4907 u84 84),Z477,Z477⟩,⟨Z1389,(R Z5429 u124 124),Z1389,Z1389⟩,Z2332,Z3689⟩,⟨⟨Z657,(R (R Z5071 u84 84) u124 124),Z657,Z657⟩,⟨(R u98 Z1751 98),(R (R Z5707 u124 124) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R Z2660 u116 116),Z3883⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4495,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z961,(R (R Z5206 u90 90) u124 124),Z961,Z961⟩,⟨(R u98 Z1957 98),(R Z6847 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R Z4782 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5334 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u11 11),(R Z7592 u28 28),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3472⟩,⟨⟨(R u75 Z535 75),(R Z4934 u120 120),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5505 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2415,Z3735⟩,⟨⟨(R u7 Z707 7),(R Z5093 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5759 u124 124),Z1788,Z1788⟩,(R u52 Z2677 52),Z4068⟩⟩,⟨⟨⟨Z166,(R Z4615 u124 124),Z166,Z166⟩,⟨Z1023,(R Z5255 u120 120),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6896,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z363 71),Z4843,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u32 32),(R (R Z5372 u90 90) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,(R Z7760 u28 28),Z2242,Z2242⟩,Z3551⟩,⟨⟨(R u75 Z577 75),(R Z4999 u120 120),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u96 Z1585 96),Z5553,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3801⟩,⟨⟨Z758,(R Z5128 u84 84),Z758,Z758⟩,⟨Z1823,(R Z5805 u124 124),Z1823,Z1823⟩,(R (R Z2743 u54 54) u61 61),(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4704 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R Z5276 u127 127),Z1073,Z1073⟩,⟨(R (R Z2077 u112 112) u120 120),Z7076,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3339⟩,⟨⟨(R u65 Z422 65),(R Z4873 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5395 u90 90) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u48 Z2261 48),Z3642⟩,⟨⟨Z625,(R Z5048 u120 120),Z625,Z625⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5669 u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3837⟩,⟨⟨(R u1 Z817 1),(R (R Z5155 u84 84) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1855 98),(R (R Z5836 u120 120) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z2834,Z4231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29460 ok29460)
