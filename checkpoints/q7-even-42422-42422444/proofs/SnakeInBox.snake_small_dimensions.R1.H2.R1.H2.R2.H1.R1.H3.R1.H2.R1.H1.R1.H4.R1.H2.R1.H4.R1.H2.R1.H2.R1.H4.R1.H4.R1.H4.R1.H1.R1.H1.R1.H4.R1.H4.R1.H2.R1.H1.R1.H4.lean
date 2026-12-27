import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s42394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8781623039076013375510) (lf 57349)) (node (lf 1297054836638023696) (lf 954863182198259723) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14295867589) (lf 9150666019036560490540) (lf 14295867589) (lf 14295867589)) (node (lf 1761439) (lf 1103512759985618956) (lf 1761439) (lf 1761439))) (node (node (lf 1187977) (lf 3391803) (lf 1071975470918910040) (lf 1187977)) (node (lf 12416508041) (lf 1035945568885194763) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 1117021358502264884) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777063) (lf 1103489672254357546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013723795) (lf 3506533) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 1080947480969248792) (lf 16040452267) (lf 16040452267)) (node (lf 16174948557) (lf 8855446063959214129210) (lf 16174948557) (lf 16174948557)) (node (lf 15906726061) (lf 7674521149379438624776) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954912905) (lf 1053925884748972056) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 1008900880973856812) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 8855491115348650704982) (lf 53332287348821) (lf 53332287348821)) (node (lf 1108019663920054450) (lf 828750302298767380) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1597573) (lf 3326231) (lf 972878685588357156) (lf 1597573)) (node (lf 15100813457) (lf 918836583665713163) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 1008908577555300404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709622460577) (lf 134700241125398) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13758734477) (lf 3227975) (lf 13758734477) (lf 13758734477)) (node (lf 58827831894059) (lf 1035951068658057312) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 8633995060882726027318) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908841) (lf 134703463465030) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 3244399) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 8412553050711841521688) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 8634040108973627719756) (lf 6107586627) (lf 6107586627)) (node (lf 132507192090831) (lf 7674755336560062316552) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 963864884028997643) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 9150404810258172526636) (lf 12819325087) (lf 12819325087)) (node (lf 136903762043093) (lf 8855464099248444571744) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023639) (lf 6125039690877872898070) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 1044928579018031146) (lf 2483200005)) (node (lf 1351717) (lf 954875276826345483) (lf 1351717) (lf 1351717)) (node (lf 15638143175) (lf 981901273039798324) (lf 15638143175) (lf 15638143175)) (node (lf 15504007331) (lf 134702523744288) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 1053968763756265483) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8707854109071898132620) (lf 8855446061760190873654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908967) (lf 1103492972668338246) (lf 1908967) (lf 1908967))) (node (node (lf 118209782161559) (lf 3424633) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8486457120597125791768) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531272257522516036) (lf 8412679184486756958292) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129856716849) (lf 8559955859918876213260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094669) (lf 100059182432267) (lf 10403094669) (lf 10403094669)) (node (lf 1507488) (lf 7896161321232462676012) (lf 1507488) (lf 1507488)) (node (lf 190221619183642) (lf 1103463281693196296) (lf 190221619183642) (lf 190221619183642)) (node (lf 2007277) (lf 8781388851895389683734) (lf 2007277) (lf 2007277)))) (node (node (node (lf 188423) (lf 3178801) (lf 972881985465417790) (lf 188423)) (node (lf 56628540137507) (lf 1026937272333533268) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044953874094915720) (lf 1053962166686400564) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9003074085041039229124) (lf 1103496268921569316) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14026940557) (lf 3391835) (lf 14026940557) (lf 14026940557)) (node (lf 129753983303844) (lf 8264916047727113371672) (lf 129753983303844) (lf 129753983303844)) (node (lf 16040714443) (lf 9150503897146556252218) (lf 16040714443) (lf 16040714443)) (node (lf 1630361895557480490) (lf 6051162634893771505672) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48929945329673) (lf 83566373568523) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 8634085116382599184408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 9150611997831264501844) (lf 47834326425623) (lf 47834326425623)) (node (lf 974931) (lf 972854491231944716) (lf 974931) (lf 974931))) (node (node (lf 2080595991) (lf 125353386082356) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 1103512759717183496) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 972878684648833046) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548869) (lf 3260687) (lf 7453250302382673575962) (lf 548869)) (node (lf 10805829785) (lf 1008906381149601846) (lf 10805829785) (lf 10805829785)) (node (lf 14295801989) (lf 963870381587218484) (lf 14295801989) (lf 14295801989)) (node (lf 193520556769360) (lf 1103473178103300116) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 352267) (lf 3244351) (lf 8560262136579375169606) (lf 352267)) (node (lf 15637880997) (lf 1117010364392734806) (lf 15637880997) (lf 15637880997)) (node (lf 1053962173263995074) (lf 8043618185729653817398) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407143526567) (lf 1103509463463952426) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664260774) (lf 7822239225953552613400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 8855464078357723643962) (lf 16175079633) (lf 16175079633)) (node (lf 15906676941) (lf 5903651732698609958920) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307280490633) (lf 1116976278524854283) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466155454618) (lf 1080958476085526572) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287348761) (lf 8855446081551400173658) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 828752501322055700) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3522841) (lf 8781415882289246978086) (lf 1335443)) (node (lf 2886000675) (lf 981886979388424203) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 1080966172666970164) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 1103496267982045206) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3162443) (lf 647179) (lf 647179)) (node (lf 90068884532267569981440010) (lf 1080987064931844192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 8412670160794827784246) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 134705745166440) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 30238650343447) (lf 3408241) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 9150422813661565763608) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 8634058123372137234508) (lf 14295916739) (lf 14295916739)) (node (lf 16175194319) (lf 5903624713299868942348) (lf 16175194319) (lf 16175194319))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564831) (lf 8264979109117012951084) (lf 1564831) (lf 1564831)) (node (lf 14564384921) (lf 9150621011627589025888) (lf 14564384921) (lf 14564384921)) (node (lf 16577650871) (lf 7674566193072293806102) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 8560199070791429079082) (lf 10000343173)) (node (lf 55528894275589) (lf 1035940073541779532) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638077637) (lf 1080980466318344244) (lf 15638077637) (lf 15638077637)) (node (lf 1876069) (lf 1103496268653133856) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 3391829) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 1117019159478976523) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 9150611981338590085174) (lf 5436465227) (lf 5436465227)) (node (lf 16712016101) (lf 1103512763877933126) (lf 16712016101) (lf 16712016101))) (node (node (lf 7896026202252887867526) (lf 3539321) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 8043744270026546003992) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 9150548947436481200212) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792661942320) (lf 675616913140924428) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14832378005) (lf 112159246352436) (lf 14832378005) (lf 14832378005)) (node (lf 5570601027) (lf 8486457131592242069548) (lf 5570601027) (lf 5570601027)) (node (lf 14832853195) (lf 1103472077786349576) (lf 14832853195) (lf 14832853195)) (node (lf 2023663) (lf 7674593214670058078230) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1237127) (lf 3309873) (lf 1044942878038360132) (lf 1237127)) (node (lf 10847144912193109417990) (lf 1053958870097805396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 1035951066443415604) (lf 58829979623499) (lf 58829979623499)) (node (lf 9003074085041038983332) (lf 1103475378334548006) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936836693155217544) (lf 3539291) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3288719403) (lf 8855211858086892765208) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8855392020763685584954) (lf 1712209) (lf 1712209)) (node (lf 131407411962059) (lf 5903624711100845686792) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10330573015638421454856) (lf 837753097467133963) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416639129) (lf 8855464059666025971736) (lf 12416639129) (lf 12416639129)) (node (lf 12618104419557713690646) (lf 8855419057754612645974) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 10805829783) (lf 128651921014836) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 9150566939844758159404) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101288663) (lf 1103472078054785036) (lf 15101288663) (lf 15101288663)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 972878684917268506) (lf 548875)) (node (lf 1319065) (lf 1035927978913873974) (lf 1319065) (lf 1319065)) (node (lf 125907840311429) (lf 1035927976698888244) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401054597152) (lf 1103489670777962516) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 8781695132953935151192) (lf 9887797105876965343236)) (node (lf 127555698213028) (lf 1026940568519524363) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535388921869) (lf 8633913996089433210934) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 134703328297008) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122309) (lf 3342697) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369155862660497424) (lf 8486322012608304431128) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8855446076609906966672) (lf 8855491099955487916090) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1957999) (lf 8560009900915381501960) (lf 1957999) (lf 1957999))) (node (node (lf 119309428072601) (lf 819749693805658123) (lf 119309428072601) (lf 119309428072601)) (node (lf 483373) (lf 7822239236948668891180) (lf 483373) (lf 483373)) (node (lf 66526426865689) (lf 8855464095949909688410) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 101165002260500) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3277083) (lf 891813892429758502) (lf 1089541)) (node (lf 12013838499) (lf 1026922976333217803) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 981896874993221684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181459523) (lf 1103472078994309146) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187975) (lf 3375437) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 1035953267681312868) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301381) (lf 8412679167994082541622) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404901) (lf 1103500668712976446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84022336846697872777953286) (lf 3506545) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 8412634115505134338072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 16040943823) (lf 666609713886167052) (lf 16040943823) (lf 16040943823))) (node (node (lf 14698111123) (lf 1035922479140667403) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 8855274919476792344620) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 8855473108646722584676) (lf 14564368537) (lf 14564368537)) (node (lf 206716307161176) (lf 6272631657866327261206) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 127555697705008) (lf 11074117765)) (node (lf 15369281699) (lf 1080976069815566412) (lf 15369281699) (lf 15369281699)) (node (lf 15637979273) (lf 1026938369496236084) (lf 15637979273) (lf 15637979273)) (node (lf 13134550210374361710628) (lf 1103473179177041956) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 2214731785) (lf 3359063) (lf 2214731785) (lf 2214731785)) (node (lf 3288703013) (lf 1117024657037197319) (lf 3288703013) (lf 3288703013)) (node (lf 7449731147) (lf 9150666024534118629430) (lf 7449731147) (lf 7449731147)) (node (lf 16712081641) (lf 1103512764146368586) (lf 16712081641) (lf 16712081641))) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8634040080386325397528) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 9150566961834990714964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 7453178237092054122508) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120957017735316) (lf 117653515960327) (lf 120957017735316) (lf 120957017735316)) (node (lf 14161584323) (lf 8043744281021662281772) (lf 14161584323) (lf 14161584323)) (node (lf 14698504347) (lf 134702523547656) (lf 14698504347) (lf 14698504347)) (node (lf 16510730430) (lf 765694403246637078) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 9739988966106397196292) (lf 3473717) (lf 1044943977549987910) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1117009264881107028) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 1035953265466703924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 1103489671985922086) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3422724115) (lf 3440993) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 918817891967991832) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 8855401027962940342330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1071986469458690250) (lf 5682272789415183171592) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 101715094462613) (lf 963853892201398296) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 8855491081263790243864) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 8634085150467459645526) (lf 14430134471) (lf 14430134471)) (node (lf 2007251) (lf 8560199054298754662412) (lf 2007251) (lf 2007251))) (node (node (lf 12819095707) (lf 136347495333895) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910645915652) (lf 8855446056262632734764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843415) (lf 134702523580428) (lf 1843415) (lf 1843415)) (node (lf 3260681) (lf 7969885235038023893014) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 7969759141945038684196) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 1080963975187660854) (lf 1843361) (lf 1843361)) (node (lf 56630687883331) (lf 918836583665713204) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101272225) (lf 1103509461987557396) (lf 15101272225) (lf 15101272225))) (node (node (lf 11611021453) (lf 3293509) (lf 11611021453) (lf 11611021453)) (node (lf 127555698196616) (lf 1117012563415990362) (lf 127555698196616) (lf 127555698196616)) (node (lf 1495239061920104460) (lf 8043699250522946633782) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8781695141208057757862) (lf 134704670638128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10268876947) (lf 3457387) (lf 10268876947) (lf 10268876947)) (node (lf 3959857203) (lf 7822257240352062128152) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 8634031101774372962380) (lf 5704933395) (lf 5704933395)) (node (lf 13503521126143398363182) (lf 765686706665242632) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7969822190145161576596) (lf 918828887084204043) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11732412989545260630046) (lf 8412535047308448284716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12691900407449987498008) (lf 9150639022727563657306) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712130791) (lf 1071957876316946452) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 3244321) (lf 1044936279760633894) (lf 4630585349)) (node (lf 15235080355) (lf 1080966172666970123) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 1053954470104891444) (lf 13356277897) (lf 13356277897)) (node (lf 15369789635) (lf 1103496268250480666) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302663) (lf 3490125) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 1080989263955099748) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886822541) (lf 9150566945342316298294) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145191) (lf 1103496271069052996) (lf 16175145191) (lf 16175145191))) (node (node (lf 84023517546408279781031942) (lf 3506547) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 9150503878454858579992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 8855473095452583051340) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 7305577262904345001996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952621714) (lf 1080958476085461003) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12752191648) (lf 8043699245025388494892) (lf 12752191648) (lf 12752191648)) (node (lf 9150593986187843240088) (lf 8855491124144743727206) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1121531563521933496) (lf 7305649325995941199894) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 972891874627551280) (lf 13221798021)) (node (lf 15369281669) (lf 963886877550231636) (lf 15369281669) (lf 15369281669)) (node (lf 15638143113) (lf 1117010363385823284) (lf 15638143113) (lf 15638143113)) (node (lf 125909316706469) (lf 1103486373316771876) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 3178841) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 6862963498122637312024) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712335) (lf 8265060181606887161914) (lf 1712335) (lf 1712335)) (node (lf 61030076604459) (lf 1103509466550960216) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48930482233367) (lf 136348502523915) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 8855419023669752184856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 8855446078252865290324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124990160) (lf 7453232280287582666764) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1302559) (lf 119855827861556) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8634040091381441675308) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 1103492968507588616) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 1071939182068629526) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496839159814) (lf 3408183) (lf 1044946176573243466) (lf 1188963496839159814)) (node (lf 8486322024707295297670) (lf 1008923970718318603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 1053968763756265524) (lf 129206375243971) (lf 129206375243971)) (node (lf 108203214782563847118798918) (lf 1103509463195516966) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1008889885857579032) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 9150566947541339553850) (lf 14027448525) (lf 14027448525)) (node (lf 1071985919098699946) (lf 6272568599774962565128) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 119307817394327) (lf 1008889888475185176) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959775259) (lf 918828887084269612) (lf 3959775259) (lf 3959775259)) (node (lf 14430036119) (lf 8855464093750886432854) (lf 14430036119) (lf 14430036119)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603))) (node (node (lf 1564831) (lf 837769590141796363) (lf 1564831) (lf 1564831)) (node (lf 15369543875) (lf 8634112148975479734316) (lf 15369543875) (lf 15369543875)) (node (lf 1794263) (lf 1103492968776024076) (lf 1794263) (lf 1794263)) (node (lf 3195149) (lf 8781559988681230073878) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 8781695096670051434518) (lf 90117)) (node (lf 10625756950164884619280) (lf 963870384875814966) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369609413) (lf 837769590141796404) (lf 15369609413) (lf 15369609413)) (node (lf 1008926177661403294) (lf 1103464382010146836) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 1253513) (lf 3506491) (lf 1071984267011932264) (lf 1253513)) (node (lf 15637880999) (lf 1053959967663112203) (lf 15637880999) (lf 15637880999)) (node (lf 981897982156300482) (lf 1117024657037197364) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135805324288199) (lf 1103490771766001706) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161207443) (lf 3539301) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1116976278525083672) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 9150593969139103825978) (lf 14027432081) (lf 14027432081)) (node (lf 16175177957) (lf 7969669054559328321544) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715631349909) (lf 1053925882802143243) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 1026915279751774252) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 9150639020528540401750) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040053) (lf 7969714097152671875092) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204359) (lf 3408153) (lf 1044936279626416164) (lf 1204359)) (node (lf 1335331) (lf 954865384644313146) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 1026922976333217844) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1013430876934635680) (lf 134702523662358) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 918828891648401540) (lf 3260743) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 1035951066443415563) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8855355989767643299894) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454243941) (lf 134703731900490) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14295408773) (lf 3285391) (lf 14295408773) (lf 14295408773)) (node (lf 12282388643) (lf 8486340027006813945880) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 9150548943038434689100) (lf 6107586579) (lf 6107586579)) (node (lf 132507192090799) (lf 8560262102494514708488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404224882845061103626) (lf 981879285827190828) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564859) (lf 7527109346167288709164) (lf 1564859) (lf 1564859)) (node (lf 119311441764505) (lf 9150612004428334268512) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023607) (lf 720658406972850198) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 972878685991010346) (lf 4630683653)) (node (lf 55528894275619) (lf 963882476215304203) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564253833) (lf 1008922871206674484) (lf 14564253833) (lf 14564253833)) (node (lf 15772442819) (lf 1103489671583268896) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695919) (lf 3293521) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9150593966940080570422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803301) (lf 1103496271203270726) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8634031073187070640152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522515988) (lf 8486466160781729382484) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129454063665) (lf 8781316788803793485836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832328853) (lf 102263641554996) (lf 14832328853) (lf 14832328853)) (node (lf 1597507) (lf 8043735273822407524396) (lf 1597507) (lf 1597507)) (node (lf 190221619118106) (lf 1103464381204840456) (lf 190221619118106) (lf 190221619118106)) (node (lf 2007261) (lf 828753600967917590) (lf 2007261) (lf 2007261)))) (node (node (node (lf 319495) (lf 3211569) (lf 909834889216999492) (lf 319495)) (node (lf 56628540203047) (lf 1026937269984591883) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874766020744) (lf 1080983764853276724) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9003074085041039229092) (lf 1103500666968145956) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10805715081) (lf 3440987) (lf 10805715081) (lf 10805715081)) (node (lf 129753983303820) (lf 8412490000317058220056) (lf 129753983303820) (lf 129753983303820)) (node (lf 1695943) (lf 7896161328929044070458) (lf 1695943) (lf 1695943)) (node (lf 131407546245323) (lf 6272523563778688778248) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 48930482233353) (lf 819738704125280280) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515703) (lf 8855446045267516456984) (lf 1515703) (lf 1515703)) (node (lf 12618104419557713788998) (lf 8855473099850629562452) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974899) (lf 1044912086343614476) (lf 974899) (lf 974899))) (node (node (lf 4228112411) (lf 125351036878859) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 8486484153190006341676) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 1044936278686892054) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 7674611231267590848538) (lf 155655)) (node (lf 1319071) (lf 1008906378532012043) (lf 1319071) (lf 1319071)) (node (lf 15369543813) (lf 981884780365135924) (lf 15369543813) (lf 15369543813)) (node (lf 193520556769312) (lf 134700106907668) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 614411) (lf 3309887) (lf 8560262138778398425162) (lf 614411)) (node (lf 15637717129) (lf 1008926172358901850) (lf 15637717129) (lf 15637717129)) (node (lf 1053962173398212802) (lf 8264979114614571089974) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 127008828350631) (lf 1103512761998884906) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 7896026202248525037592) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206673) (lf 9150611983537613340730) (lf 15101206673) (lf 15101206673)) (node (lf 15906676909) (lf 720650710391455752) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007061) (lf 94567060111404) (lf 119309428007061) (lf 119309428007061)) (node (lf 104466155389082) (lf 1116987273641361452) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882073) (lf 9150593986731289870426) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 828753600833699860) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 3162395) (lf 101166210220070) (lf 1597587)) (node (lf 6644097059) (lf 1008908580172857402) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 1116994970222805044) (lf 15503843527) (lf 15503843527)) (node (lf 7181492323) (lf 1103500666028621846) (lf 7181492323) (lf 7181492323))) (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 1080987063388209163) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 8855392018564662329398) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800420) (lf 134706147819630) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 47830836387863) (lf 3441009) (lf 47830836387863) (lf 47830836387863)) (node (lf 837769598262853778) (lf 7822338305145354944536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 6051198665889813790732) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550660251) (lf 1026915282100977708) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 8412553061706957799468) (lf 105015911309487) (lf 105015911309487)) (node (lf 136903762043033) (lf 8855491120846208843872) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7969714098252183502870) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 8560262121186212380714) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 1035940071326973963) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027366537) (lf 1117009263874179124) (lf 14027366537) (lf 14027366537)) (node (lf 57731139018789) (lf 1103500666699710496) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3424597) (lf 2214731789) (lf 2214731789)) (node (lf 3020251173) (lf 1080992560946429963) (lf 3020251173) (lf 3020251173)) (node (lf 5436465223) (lf 8855473083357955145782) (lf 5436465223) (lf 5436465223)) (node (lf 16712016101) (lf 1103496271471706186) (lf 16712016101) (lf 16712016101))) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 8265105198911463276568) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 8265123246295321624660) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488242360368) (lf 828744804203675660) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14832377997) (lf 112155286732811) (lf 14832377997) (lf 14832377997)) (node (lf 5033746499) (lf 8634031084182186917932) (lf 5033746499) (lf 5033746499)) (node (lf 14832853147) (lf 1103473177297993736) (lf 14832853147) (lf 14832853147)) (node (lf 16577847487) (lf 7969741119849947774998) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1368199) (lf 3326257) (lf 909835988728627270) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1053958868151468043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081278531) (lf 1053965465221333044) (lf 50033081278531) (lf 50033081278531)) (node (lf 1892455) (lf 134701314867238) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 9150359763266782461976) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 9150539925943575281722) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411962027) (lf 666607514862911496) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10330573015638421438472) (lf 918817891967762443) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 136901614297241) (lf 9150611964845915668504) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564384967) (lf 9150566962934502342742) (lf 14564384967) (lf 14564384967)) (node (lf 1666396739890462770) (lf 972878683977744396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12819112095) (lf 128649974415371) (lf 12819112095) (lf 12819112095)) (node (lf 11953940565911115702338) (lf 8412724198492798189612) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1843419) (lf 1103473177566429196) (lf 1843419) (lf 1843419)) (node (lf 3178761) (lf 8781505945485701529622) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 828753601639006240) (lf 286739)) (node (lf 15100813465) (lf 1035927976698888203) (lf 15100813465) (lf 15100813465)) (node (lf 125908377182341) (lf 1053942375476805684) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305049) (lf 1103490770289606676) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127554490237064) (lf 1035947767908483083) (lf 127554490237064) (lf 127554490237064)) (node (lf 42336231399437) (lf 8855274924974350483510) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 134703462531120) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182836929063844724740) (lf 3359083) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1369155862660481040) (lf 8855256894083166552088) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1728595) (lf 9150639005135377612858) (lf 1728595) (lf 1728595)) (node (lf 62129856929895) (lf 6272631650169745866760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 119309428007049) (lf 837764092583575563) (lf 119309428007049) (lf 119309428007049)) (node (lf 434221) (lf 7896026213243641315372) (lf 434221) (lf 434221)) (node (lf 66526963769369) (lf 9150612001129799385178) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 936849887495585812) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3293467) (lf 909828290939273254) (lf 872488965)) (node (lf 15235063971) (lf 1035930177937129530) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 1008918473160097844) (lf 14027382981) (lf 14027382981)) (node (lf 7181459491) (lf 1103475377529241626) (lf 7181459491) (lf 7181459491))) (node (node (lf 1302673) (lf 3391821) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 1035953265466703883) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 8486466144289054965814) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835916005) (lf 1103509464806129726) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84023517438318590189256710) (lf 3359091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 8486421091800106762264) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 8486529206778466173004) (lf 14698569923) (lf 14698569923)) (node (lf 16040943791) (lf 828743704692031500) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698373275) (lf 1053936879865249836) (lf 14698373275) (lf 14698373275)) (node (lf 12819325087) (lf 9150422824656682041388) (lf 12819325087) (lf 12819325087)) (node (lf 16711950553) (lf 9150621013826612281444) (lf 16711950553) (lf 16711950553)) (node (lf 206716307046488) (lf 738672805482364950) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 130854232637488) (lf 13221601413)) (node (lf 125905692565667) (lf 1080976068271767563) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143185) (lf 1035945568885194804) (lf 15638143185) (lf 15638143185)) (node (lf 1603336999258325028) (lf 1103475378200330276) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288473609) (lf 3408215) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 1117024658043895920) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7822338323837052616762) (lf 7449731143) (lf 7449731143)) (node (lf 1974505) (lf 1103500669920936016) (lf 1974505) (lf 1974505))) (node (node (lf 13745439023113) (lf 116557292929035) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 8855401009271242670104) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 8412724220483030745172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 7969732107153134878732) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120957017735308) (lf 117656804573236) (lf 120957017735308) (lf 120957017735308)) (node (lf 15235326147) (lf 8265105209906579554348) (lf 15235326147) (lf 15235326147)) (node (lf 990912328639266970) (lf 1103486371437723656) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162371) (lf 7969759134248457289750) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9739988966106397196292) (lf 3506485) (lf 1071965575314260038) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 1117009263874179083) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 1053967664244621364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273252903) (lf 1103490771497566246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 954846689523826712) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 9150548933142830039098) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1071986469458690218) (lf 5903633718300100444168) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 119307280507029) (lf 963853888912556043) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 9150638986443679940632) (lf 16711622809) (lf 16711622809)) (node (lf 14430134423) (lf 8855446079352376918102) (lf 14430134423) (lf 14430134423)) (node (lf 2007219) (lf 8560262104693537964044) (lf 2007219) (lf 2007219))) (node (node (lf 1302683) (lf 136348502523956) (lf 1302683) (lf 1302683)) (node (lf 11953940565911115702276) (lf 9150593961442522431532) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101255839) (lf 1103486371706159116) (lf 15101255839) (lf 15101255839)) (node (lf 3293449) (lf 8560181045397803286550) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 8560054952304818077732) (lf 1106053)) (node (lf 10805780625) (lf 1080963973643681803) (lf 10805780625) (lf 10805780625)) (node (lf 56630687948871) (lf 954865381221548084) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101206689) (lf 1103512760522489876) (lf 15101206689) (lf 15101206689))) (node (node (lf 13758505101) (lf 3342661) (lf 13758505101) (lf 13758505101)) (node (lf 1400875) (lf 1117012562409111563) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 8265060179407863906358) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076843046387410583718) (lf 134705744511024) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108257235091) (lf 3506539) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 7896044216647034552344) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 9150539935839179931724) (lf 6107619411) (lf 6107619411)) (node (lf 13503516619794991923246) (lf 891813890416492552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7969822186296669536392) (lf 954857684640038919) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1432179319744348190) (lf 8486322023603420708908) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12691900407449987481624) (lf 9150666044325327929434) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 16712130775) (lf 7674755343157132083220) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 3277089) (lf 1071957877524906022) (lf 1409392645)) (node (lf 12013887651) (lf 1116994971229945914) (lf 12013887651) (lf 12013887651)) (node (lf 14564335815) (lf 1080976068271767604) (lf 14564335815) (lf 14564335815)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 1080989262411497483) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8707854109071898132676) (lf 8412724203990356328502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 1103500669115629636) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 7896161310237346398232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972369429) (lf 9150621000632472748108) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385))) (node (node (lf 10805797013) (lf 1116987274648551468) (lf 10805797013) (lf 10805797013)) (node (lf 1556664) (lf 8265060173910305767468) (lf 1556664) (lf 1556664)) (node (lf 1794139) (lf 9150639029324633423974) (lf 1794139) (lf 1794139)) (node (lf 1121531563521802424) (lf 7453223278585886048278) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 1044953867785797680) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 963886874261880843) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766020804) (lf 1008926169741606964) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 130307766132901) (lf 1103489671851704356) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436219409) (lf 3277145) (lf 5436219409) (lf 5436219409)) (node (lf 130303739125901) (lf 7527046284777389129752) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 8412634134196832010298) (lf 16040730831) (lf 16040730831)) (node (lf 1630363545429098570) (lf 1103512765085892696) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 48929945346057) (lf 774702707851493400) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 9150566928849641881624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 132507124957392) (lf 7969759128750899150860) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2214846491) (lf 119852807651339) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 8855401020266358947884) (lf 14161633475) (lf 14161633475)) (node (lf 1810651) (lf 1103496267042521096) (lf 1810651) (lf 1810651)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10268778629) (lf 3424567) (lf 972891881070067792) (lf 10268778629)) (node (lf 12416508069) (lf 1026938371845161046) (lf 12416508069) (lf 12416508069)) (node (lf 129207314784459) (lf 1080990361923141684) (lf 129207314784459) (lf 129207314784459)) (node (lf 108203214782563847118798886) (lf 1103512761730449446) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 1026904284635496472) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 8412724206189379584058) (lf 15101206735) (lf 15101206735)) (node (lf 16175177963) (lf 675614714117668872) (lf 16175177963) (lf 16175177963))) (node (node (lf 101715094462601) (lf 1008889885857349643) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 954857684640104492) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650839) (lf 9150611998930776129622) (lf 16577650839) (lf 16577650839)) (node (lf 1859795) (lf 7969669061156398088212) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 918834388602028086) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 8855473077860397006892) (lf 117111747289283) (lf 117111747289283)) (node (lf 1794255) (lf 1103496267310956556) (lf 1794255) (lf 1794255)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 6125039693076896153626) (lf 155653)) (node (lf 1297089471455674384) (lf 963870381587218443) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13758931077) (lf 918834384642424884) (lf 13758931077) (lf 13758931077)) (node (lf 1843297) (lf 1103469879568367636) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 3522875) (lf 8560262132181328658494) (lf 106507)) (node (lf 15637733513) (lf 1080981567373705302) (lf 15637733513) (lf 15637733513)) (node (lf 1053955576194228418) (lf 7527109351664846848054) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 128108608413863) (lf 1103496269324222506) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3359079) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 6863008534118911098904) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 8486529196882861523002) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177933) (lf 8559964864919107715080) (lf 16175177933) (lf 16175177933))) (node (node (lf 119307817394325) (lf 1080947480969019403) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816351084699) (lf 1035922479140732972) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603545) (lf 9150666042126304673878) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007269) (lf 6272631656766815633428) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335431) (lf 3424537) (lf 8560262117887677497380) (lf 1335431)) (node (lf 2617548835) (lf 954865381221548043) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1035930175722176564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 1103489670912180246) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 3293511) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 1053965467167572064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 9150503894947532996662) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 134704134553680) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954846693886673028) (lf 3309935) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388627) (lf 8633913979596758794264) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 8265123241897275113548) (lf 14430150867) (lf 14430150867)) (node (lf 16175194343) (lf 5534689831825006821388) (lf 16175194343) (lf 16175194343))) (node (node (lf 10404368998033136959498) (lf 981879282806915083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564855) (lf 7822257251347178405932) (lf 1564855) (lf 1564855)) (node (lf 15101272279) (lf 8634112177562782056544) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 828750302432985110) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 1044936280029069354) (lf 4630814725)) (node (lf 55528894341157) (lf 1026932874287022156) (lf 55528894341157) (lf 55528894341157)) (node (lf 15637995657) (lf 1026937269984591924) (lf 15637995657) (lf 15637995657)) (node (lf 15772442787) (lf 1103490771094913056) (lf 15772442787) (lf 15772442787))) (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 1080990361923141643) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 8486529194683838267446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145189) (lf 1103500669249847366) (lf 16175145189) (lf 16175145189))) (node (node (lf 6715326495144419672198) (lf 3473785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 8855392002071987912728) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 8634040113371674230868) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1657386792662138960) (lf 6051207673089068548108) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14832328845) (lf 102258474123275) (lf 14832328845) (lf 14832328845)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 1558295504352788506) (lf 1103466580228128776) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1941725) (lf 7010510428015306260502) (lf 1941725) (lf 1941725)))) (node (node (node (lf 581639) (lf 3244337) (lf 936856486981271620) (lf 581639)) (node (lf 10846928735012479320070) (lf 1035944471588290644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874766004360) (lf 1117012562409111604) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9003056068993060733092) (lf 1103509463061299236) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026940553) (lf 3473755) (lf 14026940553) (lf 14026940553)) (node (lf 129753983254668) (lf 8486276976612030644248) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040714439) (lf 8265096210403906191418) (lf 16040714439) (lf 16040714439)) (node (lf 131407546245291) (lf 630578717843881992) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10330573015638421454868) (lf 819738698689216523) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12416639129) (lf 9150593950447406153752) (lf 12416639129) (lf 12416639129)) (node (lf 12618104419557713788950) (lf 9150621005030519259220) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 4228112407) (lf 126452897726516) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8634058105779951190060) (lf 55531042021443) (lf 55531042021443)) (node (lf 1810645) (lf 1103464381473275916) (lf 1810645) (lf 1810645)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 891797393312710682) (lf 155659)) (node (lf 15100813471) (lf 1026920779659116598) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 1008906378532012084) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556703776) (lf 134702523645972) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1155085) (lf 3350935) (lf 8560262142076933308496) (lf 1155085)) (node (lf 15637880969) (lf 1008926169741606923) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 8412553067204515938358) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 16443179056) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801122323) (lf 3228009) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 8264961083723387158552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 8855473085556978401338) (lf 16174948497) (lf 16174948497)) (node (lf 15906480301) (lf 828750301493461000) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715631349897) (lf 94561490010123) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816283967642) (lf 6863008545114027376684) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 8486529214475047567450) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 765693303735009300) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597603) (lf 3195163) (lf 855785095410728998) (lf 1597603)) (node (lf 11208532131) (lf 1008908577555300363) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 954875276826345524) (lf 15503909063) (lf 15503909063)) (node (lf 6913024067) (lf 1103509462121775126) (lf 6913024067) (lf 6913024067))) (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1117015861950873696) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 9150539923744552026166) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621361843598311524) (lf 1103490773108179006) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 47832447000599) (lf 3457393) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187621) (lf 7896125281440327368728) (lf 3557187621) (lf 3557187621)) (node (lf 14698602707) (lf 8412724216084984234060) (lf 14698602707) (lf 14698602707)) (node (lf 16040943847) (lf 6124985642184786214924) (lf 16040943847) (lf 16040943847))) (node (node (lf 14698143899) (lf 1026915279751708683) (lf 14698143899) (lf 14698143899)) (node (lf 105015911309471) (lf 8486340038001930223660) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272277) (lf 9150639026026098540640) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264484952) (lf 8560009908611962896406) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 114361557975088) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 1053954472051294284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638143173) (lf 981902372551442484) (lf 15638143173) (lf 15638143173)) (node (lf 1603338648727339076) (lf 1103509462792863776) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 3288473613) (lf 3473749) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 1117021359509012586) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9150620988537844842550) (lf 7449747535) (lf 7449747535)) (node (lf 1908965) (lf 1103500669518282826) (lf 1908965) (lf 1908965))) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 8412679151501408124952) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237781) (lf 8412697198885266473044) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792259289136) (lf 7969669056758351577100) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14832279693) (lf 116557292929076) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 8855392013067104190508) (lf 13356277955) (lf 13356277955)) (node (lf 14698569931) (lf 1103475376321282056) (lf 14698569931) (lf 14698569931)) (node (lf 2023615) (lf 8560036930209727168534) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1630343) (lf 3375413) (lf 936857586492899398) (lf 1630343)) (node (lf 11745419427) (lf 1080980467862077524) (lf 11745419427) (lf 11745419427)) (node (lf 58829979607107) (lf 1080987063388209204) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731273482279) (lf 134702523793446) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 819738698689445912) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 8265105217603160948794) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411765419) (lf 828743704423596040) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 88520954929301) (lf 954846692946640920) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515673) (lf 8855473066865280729112) (lf 1515673) (lf 1515673)) (node (lf 14564384919) (lf 8412724221582542372950) (lf 14564384919) (lf 14564384919)) (node (lf 2023669) (lf 1044936278015803404) (lf 2023669) (lf 2023669))) (node (node (lf 1319071) (lf 131950455947316) (lf 1319071) (lf 1319071)) (node (lf 11953868503918561476612) (lf 8486511174787770613804) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101288607) (lf 1103475376589717516) (lf 15101288607) (lf 15101288607)) (node (lf 3211529) (lf 8781532967083465801750) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 7674593220167616217120) (lf 548883)) (node (lf 1319057) (lf 1053942377423388726) (lf 1319057) (lf 1319057)) (node (lf 8412670172895966150788) (lf 1080963973643681844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305041) (lf 1103496267847827476) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887797121270329483274) (lf 3227973) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1044936279761125512) (lf 1053962166686400523) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 9150422830154240180278) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 134703730999344) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182981044251920580612) (lf 3391851) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9150666026733141884986) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 738665108900970504) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6789122479188201341064) (lf 918828887084204039) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 173726729928748) (lf 8043600165833586163756) (lf 173726729928748) (lf 173726729928748)) (node (lf 12691792317210438565912) (lf 9150621008329054142554) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7986667575) (lf 972878684514615316) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3178785) (lf 936849888703545382) (lf 1409359877)) (node (lf 11476983971) (lf 1035930175722176523) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 1026932871938015284) (lf 14564253893) (lf 14564253893)) (node (lf 15504023779) (lf 134700509560858) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 3440973) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 1053967666190827620) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257893) (lf 1103512763341062206) (lf 15638257893) (lf 15638257893))) (node (node (lf 84023517546404981246148614) (lf 3391859) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680295) (lf 8633995044390051610648) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 8855464088253328293964) (lf 14698569875) (lf 14698569875)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055))) (node (node (lf 102815008776339) (lf 1053936877918584843) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 15101272217) (lf 8855491123045232099428) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 828752501456273430) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 972888576092618800) (lf 11074183301)) (node (lf 11611185285) (lf 1117004866834595916) (lf 11611185285) (lf 11611185285)) (node (lf 14564335753) (lf 1053959967663112244) (lf 14564335753) (lf 14564335753)) (node (lf 1603338648727093284) (lf 134701180649508) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 5435957257) (lf 3424599) (lf 5435957257) (lf 5435957257)) (node (lf 3288702989) (lf 1117024657037197323) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 7896125300132025040954) (lf 14027448523) (lf 14027448523)) (node (lf 2040041) (lf 1103509466014089296) (lf 2040041) (lf 2040041))) (node (node (lf 48929945346069) (lf 119855827861515) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322647) (lf 9150548914451132366872) (lf 135802505322647) (lf 135802505322647)) (node (lf 9002984002601856041108) (lf 8486511196778003169364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 8560027917512914272268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120956615032972) (lf 117653515960331) (lf 120956615032972) (lf 120956615032972)) (node (lf 13624729795) (lf 8412679162496524402732) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 1103489669972656136) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 891795194289455126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188959098322862084) (lf 3522869) (lf 936859785516154954) (lf 1188959098322862084)) (node (lf 15503646887) (lf 981902372551442443) (lf 15503646887) (lf 15503646887)) (node (lf 129206509478091) (lf 1080989262411497524) (lf 129206509478091) (lf 129206509478091)) (node (lf 56631493189671) (lf 1103496269055787046) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 963853888912785432) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 8412697184591615311930) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1071986469458493610) (lf 6051207670890045292552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 88520954929289) (lf 981868290710913048) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 9150666008041444212760) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 12819095703) (lf 136347495333899) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 8855464070661142249516) (lf 13758931139) (lf 13758931139)) (node (lf 1843407) (lf 1103489670241091596) (lf 1843407) (lf 1843407)) (node (lf 3326217) (lf 8781541974282720559126) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 972867685371478052) (lf 1204357)) (node (lf 123705863905425) (lf 1116992772206690358) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027664488512300269574) (lf 963872580610506804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123709890961617) (lf 1103472078725873686) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11610988677) (lf 3162439) (lf 11610988677) (lf 11610988677)) (node (lf 32438613270563) (lf 1026943869403299936) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495239061920055308) (lf 8412634131997808754742) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9076870068535266164902) (lf 134706147213360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 3539307) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 8043618169236979400728) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 8265105227498765598796) (lf 5839151171) (lf 5839151171)) (node (lf 132507192090855) (lf 972878683709308936) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7969822190145161576584) (lf 954857688062918700) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 8633895976193365557292) (lf 12819325111) (lf 12819325111)) (node (lf 123709622509781) (lf 8486529217773582450784) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130743) (lf 6125012669280108625942) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483134469) (lf 3326241) (lf 8560262118987189125158) (lf 2483134469)) (node (lf 15235113123) (lf 1116994970222805003) (lf 15235113123) (lf 15235113123)) (node (lf 15638077639) (lf 1117004865827602484) (lf 15638077639) (lf 15638077639)) (node (lf 15772475619) (lf 1103473178908606496) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 1117018060974129252) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8117504253868195217548) (lf 8486511180285328752694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016103) (lf 1103509465208782916) (lf 16712016103) (lf 16712016103))) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512780695877238806) (lf 8265096191712208519192) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 46734814781461) (lf 9150666036628746534988) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 7674512144379207122956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805797005) (lf 1116987273641295883) (lf 10805797005) (lf 10805797005)) (node (lf 12752191648) (lf 8633995055385167888428) (lf 12752191648) (lf 12752191648)) (node (lf 50033349713947) (lf 9150666050922397696102) (lf 50033349713947) (lf 50033349713947)) (node (lf 9187586568371679461560) (lf 7969732112650693017622) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1105927) (lf 3506477) (lf 1071975465952673840) (lf 1105927)) (node (lf 1026915284114751620) (lf 981901273039798283) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882010476680) (lf 1026940568519524404) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 128108474179749) (lf 1103490771363348516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731940489) (lf 3342681) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 7822194189957278826520) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 8633995063081749282874) (lf 13893198023) (lf 13893198023)) (node (lf 1630363545429098538) (lf 1103512766159634536) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 18143619751945) (lf 774702701744422923) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 8412724187497681911832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587207) (lf 8486529211176512684116) (lf 48934106587207) (lf 48934106587207)) (node (lf 132506990739664) (lf 8560054939110678544396) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 2214846487) (lf 123154362794036) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 9150548925446248644652) (lf 15235375299) (lf 15235375299)) (node (lf 15101305045) (lf 1103500665089097736) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122437) (lf 3506487) (lf 1071971072872398928) (lf 1122437)) (node (lf 11208532105) (lf 1026938369496236043) (lf 11208532105) (lf 11208532105)) (node (lf 129206509461699) (lf 1117019159478976564) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108608643271) (lf 134701583302698) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 1035911484024455192) (lf 11745452199) (lf 11745452199)) (node (lf 16174948559) (lf 8486511182484352008250) (lf 16174948559) (lf 16174948559)) (node (lf 15906726117) (lf 828744803935240200) (lf 15906726117) (lf 15906726117))) (node (node (lf 119307280507017) (lf 1026904286984699928) (lf 119307280507017) (lf 119307280507017)) (node (lf 11584834533905444192282) (lf 963864884029063212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076770979996205891734) (lf 8855473100950141190230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 828747003763834900) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793625) (lf 918834384642424843) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907840311491) (lf 9150620983040286703660) (lf 125907840311491) (lf 125907840311491)) (node (lf 1794207) (lf 1103500665357533196) (lf 1794207) (lf 1794207)) (node (lf 3260685) (lf 8781587010278994346006) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 828753601236353050) (lf 286725)) (node (lf 10625756950164884619280) (lf 981884780365135883) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369674949) (lf 954863182198259764) (lf 15369674949) (lf 15369674949)) (node (lf 53332287299617) (lf 1103472078591655956) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 221195) (lf 3309885) (lf 8560262135479863541828) (lf 221195)) (node (lf 12416491657) (lf 1080981565829988363) (lf 12416491657) (lf 12416491657)) (node (lf 1053962173398221003) (lf 7822257256844736544822) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407143526599) (lf 1103500667370799146) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 7527091320773662916632) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 8634103149472806371386) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177901) (lf 8781325793804024987656) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094446217) (lf 1116976279532273688) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466155454634) (lf 1053936877918650412) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769431) (lf 8412724223781565628506) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007253) (lf 738671705970737172) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597575) (lf 3490073) (lf 828755801064947750) (lf 1597575)) (node (lf 2885984291) (lf 963872583899070522) (lf 2885984291) (lf 2885984291)) (node (lf 14430036163) (lf 1053944574500094004) (lf 14430036163) (lf 14430036163)) (node (lf 6913040483) (lf 1103490770423824406) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 1053965465221333003) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 8265096208204882935862) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642343) (lf 134704671424600) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 8855274908481676066840) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 8412697194487219961932) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 5682263784414951669772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404369013426299748362) (lf 1008900883591462956) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1564847) (lf 8043618180232095678508) (lf 1564847) (lf 1564847)) (node (lf 16711885015) (lf 8855473106447699329120) (lf 16711885015) (lf 16711885015)) (node (lf 16577781943) (lf 7305631311597431685142) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 7969903260431649685546) (lf 9463472261)) (node (lf 55528357404677) (lf 1026932871938015243) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564335813) (lf 1053958868151468084) (lf 14564335813) (lf 14564335813)) (node (lf 8634112179769926238370) (lf 1103492970118201376) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 1117019160485757030) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 8855464076158700388406) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 1103509465343000646) (lf 16175145189) (lf 16175145189))) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 9150539907251877609496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522401300) (lf 8855401042256591503444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1657386792662138928) (lf 6272568601973985820684) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805747853) (lf 112155286732807) (lf 10805747853) (lf 10805747853)) (node (lf 5033730115) (lf 8412670155297269645356) (lf 5033730115) (lf 5033730115)) (node (lf 1558295504352788506) (lf 1103469878763061256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16376496348) (lf 7305658333195195957270) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1122439) (lf 3260721) (lf 972885284000301124) (lf 1122439)) (node (lf 10847144907794593103878) (lf 1035944469373550603) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1026943867054456884) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 1103512761596231716) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027071633) (lf 3490139) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 8633850929201975492632) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 8412670162993851039802) (lf 1958095) (lf 1958095)) (node (lf 130307900137643) (lf 5534689829625983565832) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10330573011789929414664) (lf 837753102634795032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622839) (lf 8486529178191163850776) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 9150666041026793046100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 10805829787) (lf 126450682724363) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 8855419034664868462636) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810637) (lf 1103466580496564236) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 1044919782925008922) (lf 286731)) (node (lf 10805780625) (lf 1026920777309929483) (lf 10805780625) (lf 10805780625)) (node (lf 117111747289221) (lf 1026920777309929524) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 1103486372243030036) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 8781623070961850581072) (lf 9887652990688889487364)) (node (lf 101166211170440) (lf 1026940570868416602) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 8486340043499488362550) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 134702925594672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801155093) (lf 3309929) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 8412535036313332006936) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 9150620990736868098106) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855504637150434525356) (lf 7969714090555602108424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307817394313) (lf 819749699241558060) (lf 119307817394313) (lf 119307817394313)) (node (lf 483381) (lf 7527091331768779194412) (lf 483381) (lf 483381)) (node (lf 53332287332377) (lf 8634103167064992415834) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147447) (lf 828755799856988180) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 873787397950718084) (lf 3244315) (lf 882806693175001126) (lf 873787397950718084)) (node (lf 11476967587) (lf 1026922978682372154) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 963882476215304244) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024035) (lf 1103512760656707606) (lf 6913024035) (lf 6913024035))) (node (node (lf 81605370723245044590002182) (lf 3342667) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1117015860944044043) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 8265105215404137693238) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621361844068098150) (lf 1103496270666399806) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557072917) (lf 8265060162915189489688) (lf 3557072917) (lf 3557072917)) (node (lf 14430134467) (lf 8634085144969901506636) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994799) (lf 6272559594774731063308) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12550627475) (lf 1035922481355735084) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 8633913990591875072044) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 9150666047623862812768) (lf 16711885013) (lf 16711885013)) (node (lf 206716307161192) (lf 6125057705276382412822) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 118759604551728) (lf 10000375941)) (node (lf 11611185315) (lf 1053954470104891403) (lf 11611185315) (lf 11611185315)) (node (lf 14564237449) (lf 1008923970718318644) (lf 14564237449) (lf 14564237449)) (node (lf 1603338648727339044) (lf 1103512761327796256) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5435957261) (lf 3490133) (lf 5435957261) (lf 5435957261)) (node (lf 3020251149) (lf 1117021358502264843) (lf 3020251149) (lf 3020251149)) (node (lf 5302214727) (lf 8855491097756464660534) (lf 5302214727) (lf 5302214727)) (node (lf 16712081641) (lf 1103509465611436106) (lf 16712081641) (lf 16712081641))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 8486466127796380549144) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 8855419056655101018196) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 6272586616372495335436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87971266199692) (lf 116553870114827) (lf 87971266199692) (lf 87971266199692)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 14698569883) (lf 134699301601288) (lf 14698569883) (lf 14698569883)) (node (lf 1958079) (lf 8781397859094644441110) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3391797) (lf 972886383511928902) (lf 1122313)) (node (lf 15503515811) (lf 1080980466318344203) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1117015860944044084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616135) (lf 1103486373450989606) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 837753097467363352) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192721) (lf 8412679170193105797178) (lf 62128917192721) (lf 62128917192721)) (node (lf 129207851638955) (lf 7969660047360073564168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84122774184073) (lf 954846689523597323) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039993) (lf 9150620972045170425880) (lf 2039993) (lf 2039993)) (node (lf 119311441649815) (lf 8486511197877514797142) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 7453376395475658784780) (lf 2007267) (lf 2007267))) (node (node (lf 10671579287) (lf 131948911951883) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 8634085127377715462188) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101255887) (lf 134699570036748) (lf 15101255887) (lf 15101255887)) (node (lf 3227913) (lf 7674737329858134196246) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 828753601907441700) (lf 548899)) (node (lf 15100813457) (lf 1053942375476805643) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1116992771199516724) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 1103500665894404116) (lf 15101272273) (lf 15101272273))) (node (node (lf 9731940485) (lf 3260741) (lf 9731940485) (lf 9731940485)) (node (lf 127555698213000) (lf 1080983764853276683) (lf 127555698213000) (lf 127555698213000)) (node (lf 1495239061920104516) (lf 7822338321638029361206) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076870068535266394278) (lf 134704133701680) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182981059645083369476) (lf 3441003) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691421747) (lf 7527109335172172431384) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 8265096220299510841420) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 828753600028393480) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7969714099905612644488) (lf 918828891043889196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457816) (lf 8855491117547673960538) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2040055) (lf 1044936278552674324) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483101701) (lf 3211553) (lf 972878685722574886) (lf 2483101701)) (node (lf 12013854883) (lf 1053944574500093963) (lf 12013854883) (lf 12013854883)) (node (lf 15637995717) (lf 1035940071326974004) (lf 15637995717) (lf 15637995717)) (node (lf 15772459235) (lf 1103492969715548186) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695889) (lf 3457357) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 1053967664244621323) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 8855419040162426601526) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257893) (lf 1103490773510832196) (lf 15638257893) (lf 15638257893))) (node (node (lf 84023517546408279848181766) (lf 3424627) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 8855355973274968883224) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 9150611993433217990732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868947) (lf 1080958477629521964) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 7896125292435443646508) (lf 12819308705) (lf 12819308705)) (node (lf 16711884953) (lf 9150666049822886068324) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 7231862349700968775702) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 1044946171204288560) (lf 13221666949)) (node (lf 15369347237) (lf 1117004865827602443) (lf 15369347237) (lf 15369347237)) (node (lf 15638077577) (lf 1080981565829988404) (lf 15638077577) (lf 15638077577)) (node (lf 130307497681061) (lf 134702523777060) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 3288604689) (lf 3490135) (lf 3288604689) (lf 3288604689)) (node (lf 11068262641749675245580) (lf 774702702281457688) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 8043699252721969889338) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 1103512764549021776) (lf 1925227) (lf 1925227))) (node (node (lf 18143619768329) (lf 123154362793995) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 8265123213309972791320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 8634085149367948017748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990184) (lf 828753600296828940) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 120957017686156) (lf 119852807651335) (lf 120957017686156) (lf 120957017686156)) (node (lf 14161600707) (lf 8486466138791496826924) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 1103490769484300296) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 972859988790083606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188963496369373188) (lf 3359031) (lf 972888582535184458) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 1008923973335646294) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 1117018059967332404) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808136231) (lf 1103500667102363686) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 981868287690702872) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078755344) (lf 8855419042361449857082) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1062978719843958954) (lf 6124994647185017716744) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 101715631349911) (lf 981868287690473483) (lf 101715631349911) (lf 101715631349911)) (node (lf 4228341803) (lf 819749693805723692) (lf 4228341803) (lf 4228341803)) (node (lf 16577650887) (lf 8486529212276024311894) (lf 16577650887) (lf 16577650887)) (node (lf 2023635) (lf 675621311187435540) (lf 2023635) (lf 2023635))) (node (node (lf 1302679) (lf 837769595309211702) (lf 1302679) (lf 1302679)) (node (lf 14295802051) (lf 9150611975841031946284) (lf 14295802051) (lf 14295802051)) (node (lf 1843359) (lf 1103490769752735756) (lf 1843359) (lf 1843359)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 1044925280483147812) (lf 1335429)) (node (lf 15100813465) (lf 918836587625283642) (lf 15100813465) (lf 15100813465)) (node (lf 12027736546106338197510) (lf 981886979388424244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709890896033) (lf 1103473178237517846) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13758472325) (lf 3211591) (lf 13758472325) (lf 13758472325)) (node (lf 58827831877675) (lf 1026943867054456843) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 8486421108292781178934) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 134703329247300) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295441557) (lf 3162479) (lf 14295441557) (lf 14295441557)) (node (lf 3691405347) (lf 8264979098121896673304) (lf 3691405347) (lf 3691405347)) (node (lf 5839151123) (lf 8412679180088710447180) (lf 5839151123) (lf 5839151123)) (node (lf 16175194347) (lf 1071957875511640072) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822190145161560200) (lf 954857684640038923) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325103) (lf 8855256905078282829868) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 8634103170363527299168) (lf 14564384981) (lf 14564384981)) (node (lf 2023655) (lf 8781343815899115896854) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 972870983906361386) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 954875280248963148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 963886874261880884) (lf 14027382921) (lf 14027382921)) (node (lf 15504007363) (lf 134700912214048) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 1053968765702455398) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707800064226900869260) (lf 8634085132875273601078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 1103512763743715396) (lf 16712016103) (lf 16712016103))) (node (node (lf 100615985504407) (lf 3408249) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 8412670144302153367576) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 8265105231896812109908) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 7969660049559096819724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832378011) (lf 100064618266676) (lf 14832378011) (lf 14832378011)) (node (lf 1556640) (lf 9150503889449974857772) (lf 1556640) (lf 1556640)) (node (lf 190221619183690) (lf 1103458883646619656) (lf 190221619183690) (lf 190221619183690)) (node (lf 1121530463204868280) (lf 8560027923010472411158) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 73735) (lf 3522861) (lf 936853188446388286) (lf 73735)) (node (lf 1368103) (lf 1008922873824018516) (lf 1368103) (lf 1368103)) (node (lf 1044949476048404616) (lf 1035947767908483124) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130307497435301) (lf 1103492970386636836) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715085) (lf 3359067) (lf 10805715085) (lf 10805715085)) (node (lf 95119165653132) (lf 7895981166252251250712) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695947) (lf 8855355991966666555450) (lf 1695947) (lf 1695947)) (node (lf 1630363545428901930) (lf 5460866824533992112136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 48930482233365) (lf 83571943833624) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651826838) (lf 8486511163792654336024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 8855464092651374805076) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 101164465389580) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 123151745187851) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8265123224305089069100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305037) (lf 1103509461182251016) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268844169) (lf 3522871) (lf 1044953873154637912) (lf 10268844169)) (node (lf 15637733541) (lf 1035945571099918422) (lf 15637733541) (lf 15637733541)) (node (lf 129207314800843) (lf 1080992560946430004) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777095) (lf 134702523826218) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 1053925882802372632) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 8634085135074296856634) (lf 15101206733) (lf 15101206733)) (node (lf 15906726093) (lf 7305586267904576503816) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007063) (lf 1026904284635267083) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911276715) (lf 981879282806980652) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 9150621006130030886998) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 720657307461222420) (lf 1728691) (lf 1728691))) (node (node (lf 53328528744465) (lf 954863185621057590) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182403) (lf 9150638997438796218412) (lf 125908377182403) (lf 125908377182403)) (node (lf 1761487) (lf 1103509461450686476) (lf 1761487) (lf 1761487)) (node (lf 3293453) (lf 8560262110191096102934) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p42394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeea90cc7410621485e1e591f6a2ff45fc057521585e245128c0c89f11572534455480380be02bc401894b0fd601d40039148902f205c4a5915e914302bc8c08132900f02bc4018807129624ec3f588a100e6002420e51e9815e200c403894b12761fac45091e90839484e3608694a42301e48d3d1a7040d48360f180872419483e19b915aa41b03cc905c33722d5482628180c4a40f00cc049520581a6133c3ed52038622437c8a2518d8992017c8c6520180be107a8ffc0af1006252c45d84f2a3fb0c0416051fb80be0024039480d901a02ba8f6c05f23d947e602f8157026547de36c8472a3eb469445f47db80be1f6a8f9c1fb077d47160ab91c4a3e3200c05747ef8fde24ec8f7c865062144fe89f8310a3db02bc401894b0fd601d28a4d14904cd47ae86f8310a3d3002403a4935929e24d43b551dd80be47728f3c37b073147968d28864a3c7055c8f0c0d123bf017c03c51dd806e01c28edc15701a20bac8ad51d980be45ca8c5c05f007201ca8adc05f103e23ac42582650026001c8ad481f80be1fcc40f918aa2ff45fc1345161803202bc8b087d690af23ac42b51d780d207dc2b68146912b24ec44a51d5845e0b8a8e9c0f72359229e44688a6a3a323ac4194805900a02ba8b1c37b015e458c0d150bd815e13d485e8802a39f00d402f80d100e6204408951cda34e08028e5c05f0192023c03991c9a34a1fea151c37b0545471e04482a29103253c44051c580be03440ee82010262206c41c51c3918a223440051c190ae23ac3ff51bf846a0bf416051378a2e164489b47e78fce233a8ded0ef0c1523864a788e09283250c4a0480b901602ba464c94f119146ee0f683bea3730d8c1dd51b784320efa8dac6a5215546ce25a80a2902320444a687eca363039c8d7c4db018946b603481f5068a05128d5c0af22c22142427c94b109d46a649d8846a34f20e48d2c93b0fdd468e0ab8200a2d70184057918102711f56152884f0faa45aa8d0c851230e0c328cfc73f06211fe64a687f8a33b1b4c3ab51518c9e1dac8a888f8a3372534428517fa2fe211a8ccc2190781463e031918ea2ef014c0514843808e01240ea47e3914e02bc3f1880c8fbf210c42587d50fbe1fac4529176a32f13640625195900e02ba3edc0af1006201c3ea87db0fd622848bbd17700e9464e49d88a0a323212c47588a4a31f08a4133518d8796107a8c5c071000a04c28bcd179015d4626047830b0ff2461e4a68862a30b13540625183a30202ba8bed17d015d206e49d881aa303206c8bfc93b100d45f640490d7026145ee057874122f3202c18788698fbe21a28bbc009083d45d64a58816a2e701c4496c0af125a1faa418c923106145c686f830aa2df0b0c1855157a2ae210a8b6c1e1026145ae430830aa2d3252c421482d929a20b28b3c22f058122764a5889ca2cb06940579163905a45864a68804a2bf20d4101515d81ee051240ec81d124621228adc13100e2456640b915792961faa8aac83722a72534408515192a224ca8a7c4a5090d45363ef884a922b253c48a514b81b208028a4c84b015e1f7c405514785fe0af28a2c22904c9450e07f81b8a2830c2c057913f90c224b64a588028fcb1f94496513d8e4a1f4243fc7870802178c2a847e98fd221fa89dc23704721e02883c5e7220d44e63c185af0d7a1eda89bc543226b233c3d887e78fce251a899c09b098944c649f886f929e21ba897c79d0f060d9c3dd512da1a600ba895c8cb0a8521de4a88876a2531824464894f11dd449e28d85c0a24b1e1c29285a30bca047c2a95123825a0cea890c79b0b4e447e3c1836f0f7524de49b876a9197250c465511d8f2e1f4288dc107020a1e0288cc0e70781209e3f388269107239c47b8882a22f231c46fc95111bd44563c186cf0f6d444e10c8622a2231704887c76b11c6250c49b45638ac6443646388d192a22342885c38907160c9c15d5109847a0c0415d5107842a026c0e951058f2a1624881c12d0ac944063b790b2a1ff0bfc15c50fd85fa0aea87dc5e30e12103425d50f98a2e148c87bc3ed003222444a587d2a1eb1bfc2ec847b097543ce3d690f18c1243be4a0894311e143b63c286610f8a1542875c5150a8143a61c4838d045e439e17f82ba9a7b138c69e50e587460e22871c5790ae2042285fc4cb0e8642fa85dc3d5217534f62b590ca9a7313741ea848a9a6b34d469bcd370d461aa469d4d379a7a1a9469c4d359a6e34d43538d328003001c00082eb04ce438618690df9086252c43050dd89c607dc2bc8602a1ab432c86a857ca1b7002400280010996157c20e813321b3228c86bc92310391a0e33e86830f0143563d090caa1a708c41198780a1a3137c24550cf89ce0312866c4d9219707b430150bf8012000420e90bf09e543262ef84c48f7f16cc3df50c78e1a1f1a862c3a31a05430e3c187bea1831e0c3cb87baa17f227485ec94b117542ee26e84828c3f187c3e346158c2a1f1a85cc3cf093e135424150b78f1e164c3d850b58ee242ce2f387c6a1630c0415e50af846a0ae2856c4690dbd42ae3d7864f215324fc47dc94f11f5429e2ef87c6a14b11a42e250a38d224252850c0fd020e074284fc4fb0a16031284ec78d0b161ec284dd09b1ab2160c6b9509b8b0e16346a350998f1e1ec284bc5290a5600ba84ac23505fa09e2849c51b0b7d) (q (ReplayFast.packedGroup 6 0x19bc38b52ad811e4ab410152f383be01c2978c14725df0da40a652ed83ca0cdc09852eb828a05342b6819ea54b1bf495252e9858a089c8d052478c8a491a973c02b01f603f421892e58d0e1a343c043d98bca1f1a1ebc3d907ae1e02971c8a70839458e04482f322c546ae04482f306f646aa970c5df09754b7e8ab8266a5bb246447185bea5b7145c2df52d9a2ae099296bc4e308614b56019849525a701cc968d1c901214b3e3fa88c509e94b360fb8144907f20fc12552cb8c6e198237ac6fb0e3e1bd291bc069246d4b26064803300e54b1e17a9194a58b16ec0d452c38e0a1f1a960c5e30f8d4afe1bd82f31056213c95e801305514af61bd81e303454aee8d28076a5730e8406252b783f2433a95ac59f0a4a21fa959c60709e14ac61e2841c8e431c8406252af81ee0532956c7f9106d4aae1338017083d4aa61aa834f0f014a9e17586710e7e1c5a867c307219d4a9631b86f6a547204c3fd52a1807201c294fc82b03494a7624a80909edf3dbc3398f70a5371fac03a529982260e4c04752978c0e080a3eec13321ae1f7294ac7530f8d4a4e16e87c6a5231d0c3f7c7ef00e94a3e1748743251b1fbc8ef50e185d619c439f90e104cd457e47b915ea51700a412e52898a7e0452943c74306214a164348310a50720543ee52818dee18dc322825ca4ff181c5b1527d879a10c293dc2c3014549e63358430a4ef0dd40d15275a1a60972939c07522ae4852938c03700e948fe069923ea4df45343f991dea4db19cc8c8918ea4d719cc934c3c5083d499e26b8430a4cb03dc0a252638c4e42aa930c5090eb9489e1839226a4bf14043ae51a185d24684152525d8dfe1f1a92dc4030e12440433048d791ae1daa92cc8df0b7d495e3f591dea36703848d95255a34a477a3eac15700e10f4e04482c5044e1f521e8c3d307a21e02929c05105ba12e4051523f8e821334279523981a60ba401b82c5044e0a948fb8852a42f23d4304521185d64836066803d05a646221afc35f028d481e04791f70ff5481618591f710c945b60ab916ca4070e3c0895201a29a1fcc03a51f9829e477a1afc7a906b10d5e1ab877906bd46468c8841ea3ef469403a407980be01e28f8c063247d479e02f92108fab0ba43ea5189810a46228a4c063229145fe031917ea1f3148487c51db81b648928e7c08b2409472e17592028fbf01943ef42a381120a8a85fc0d509e125461768310929f022c8fb494d8116485a4a5c2f72419250e07791ce927702148e5493981b642fa49bc1dd23f124ce0ee91da925f132c9004927810a481a3dfc7830f7d01d602f807480ef017c03b407380be01ca0d1c0870345099603182648127021404942a581120a920d2c087034906a604381a888430194210441f80ca107a047c085011d11c60458470883b019420e442580ca1092211c065084509ae031826a84d3018c134413980c204e2099c061026504d60308134826f018409b413180c204c2237c08b08dd02460428090812b021404a492589da125a154c089055111ce0458472854f022415341a7810e069a491c78323cd247e0bb92389233250c49b48d59286235243dc94310f520964a1882491fb250c47e48b3929e22ca42dc94f10b51f6649d87d8921b24ec48648139276204a47bc94b23e11f4e4a587d29153252c48f488f929622a2442c88f110921d6447887490bf223c42f4829911e20a247ac8f711e9239e47b88e691af23dc46b48cf91ee233a45cc8f71171244e4978918920f24bc48348b7925e22da47fc92f11fd1f864a887e092232544489490592a22412446c88d124d23ae446891091bb223446e48c5911a231244dc88d11350e564758394921f23ac49248db91d6243a449c92311b520ee491883a8faf25343eb4887929a224a420c94d10811dae49c876a8fc324cc3b54395910e0e5200cc7e100311f763ee80188fb31f6400c47d78fae00623e9c7d3003101c6068805f00e149461bd81e305e60e6290ac063242945b6079806122d948b60ed922ca2731e6489c4d3d8c3234f2331c7850cc5428e03590a284f301ac13c47b78f061eda2a9c7870aa505160348144829701a40a5414d80d205320a4c0690291051e03481468cc31e1433046698f0a19a2332c7850cc9199e3c286668ab31e1c2ac45558f0e15522a8c7870aa1155e3c385568f731e0c3dc47bd8f061ef23ddc7830f75474e0b891d2a12b01ac84a524f90720802926c7090f8d492e0b18202a49301a40f48177028901c68e68070a2bb07a4034816d22b948b6043922ca423181c90852478c8600ba30fc4b70c3d491603481e902ea0512921c70d05c1479e2d3879b0f6d461e17680d7061521468c38850a19b186c866407981a601e28e8c863061510c60368430a28b1c04171488b91d6222a423c2f700c6078c8f388472289212e8e8884a908f211c49d8888915f223445752418a0212ea415c94b105548fe8a2829f22e148f604280cd05a600f4047523b8056105291cc06b03d20d1c0a2523783d2031291ac02d082948ce216857ca35746ac154513f8e8613d2057c0af0e8244fa918c64b1b61099e031826690132024057522f8b4a188a916c0ef034548ae2da8622a453135c062522789ca031240ac923102948963a084f2a4471b4c3ae52218c3215f290fc08922d5487644e87eaa407017c901521b8512) (ReplayFast.packedGroup 6 0x2a14062942d84420d8c1de542b80d20312a14c93f11f61932a13c78b0f59509629294238f521e02933c46124ce1192a10c5af10fd507e3b38330a26318a432647638d521d8c47f864f0ebe1d9c3d78871a2620cc23b1c871128a0cc43b187aea83b07ac9cf541b8eca14f4329541986de1ee2a0bc7c5282b074c0e8804f0145504e23d84c2a80718d4a0153618c524d8436d54118e2618ac36d540f8e1a0284171540d87f2102c017523b803a48eaa05d02720661b6481d492b91fa24aaa04c7990f71501e4378330a5bf4b7c03a540591a21592a01c6b50cc144f63cf913ca8031e5c36a87b8a7ff233c2a053fd88d2424a260c5e7098125264a487b0a7f71c443e853f98b5a15429fbc7c505c548ce3d29232a7eb17742ce934aa7e718a432753f188d21b6a9f7c4690b7d4fb62c793eb8a2e150a891c79522454fa628a85850a854f9e23486e0a7cb149c2e953e38f8a074a3ddc3710f754f86019930f899e4c3a3f4c33b0fd21eba9efc78f06764f763d887e98fd225229edc03300e6472449353d984220ef23ddc79b0f7516ae3cd85ab0f754f5e8ac8130a7ab08ec11e8780a7a71e0411e838ca3032384477860a88e7133c1e58425230211ca9e8c063044a1f4a9e7c4d1079619dc21253cd81e622829e5c1eb01894f260f680c4a78f08bc15c53c59eda00ec7cb53c38a2e17029e0c6a90caa4efe85487aea77b18a432953bb8922123c79b53b9a63a1b729dbc747276b1f944a252f9a5f210729d9cf3f02b63c929d8c0e701be3cf27e3cff31fea19c47e353af8f36447a9d6c2c5238d4eae01984910121470616491c0a0530bbc81453a980aa04928e0c08f2382471a9d3c69104f14e9641887fd01214e8e8fa84f2a7431814278528980864a229cfc2ff01894e763f88072a737035403948118a7e2044039539981da03cc7934811902204529cbc4b701461c1c2885395820a06e2967d2cf00e54e4e3eb87eca72300d403948a180c222829c7c059005d4e363d3878090a30ba41858851238d4e2e1748227058a0a929c4c4d30cde107a9c3c1ef01fe05328c1c1dd230604da9c2c38321fd4e0e1ce8321070d4e062f380a103ad4dfe2478608a6fb087c1e0537b83f6182a9bcc6270c9d4dde28a85810a8545463139150a6eb0dbc86153738bba1f1a9b8c5dd0aa14dbe3c187c6a6db1dec330536b8a4e21fa9b4c5270aa14d9e37d87c6a6cb0384288536386e21eea9b0c64d26bf23f448b535d8e061d729adc0e101454d662eb85270aa54d5e46488fb0c9a1d942a053558a4e155a9a9c6c50cc14d460d981d4a69f101c2ac534d8a12188a9a5c5250aa54d262068666a68f18dc3785341922222c299dc8ef0c114cce87887b0a663184487787b0a25718ec0174ac5810e022c98c8ac18a2e44ac4714ab3910e22f2551c93f0f612a4e0918556949718ec31c802e936313a430448858b1a150c2a0810b07c2075c26281fb09d21842441ca9311ca244c9a0888313621f1c56087852675220e54988e51226220c9998ab291074d049988a9311ca244c45b88e312822214551808b010a022437e87091582292c37084990ebe13a410c8883158a188a9a0c8850bc22a8a998c8851546178454988e512261c4499a8ac1266226c299ac08b01121b7a996c76d0f8d4ca639580c4842f085c10680c49593250484c4ac58f2e15fc3d88ac8952722145518a350bd62a4a540c4990e7a1b7a533c6a90f5928d6043808b0b85279e1b683c091d30acc3794885a652021c045932d158222143e387870ee61e144f38a6715660e3c9978a351236439447381b326322a4a442d329010e022c442891b1172239c47485c3152523a604580850bae17645338a4b2672126424d8ac509d20f9c9a0875c910b4cb45608a81010e022c04486df0dc21c443b387d1072e176c54985c311d222141be9334a68b062c0e853438c6e198a996d32d265226c69a187c70ee6279c1c78393146a26c41598386a687279c1c79334a6831b14559533f916e2392996d329010e022c04285e50bb6179c5338a9314964c6447288b72672126456284e90e3e1d62994d32d158a1c1c994533d8b5e445299bc22f05754cb6540932d266d4cee9978ab2a673022c042932aa66f022c044933315661c2c37e89b115821b7c38887d107224cd61d18a34a6674cbc56093318e024ca2997c08b01124c6a996c08b010a246c45c932d0e1a4ca64d8839313cd4c962738738a63b250448b4a81a64a1e8454087971592161c3c4808b010a4ca451a87b1127e22cc48a931d07224cbc56253298f422a043cb8ac90f121de404390e5265206cc549532f93621c34996ca4b265713b424c53298b0e4c8a993c7cd07114c963d08a810f2e2b242c387890eda021c98f8a932647449c990ca1311c54c7e2ed87c6942725043d84883810e022c04487d10bd617c41cb83a507462a4c5408a13146a146c18e837d1106171a287c4d90a1e031298ec08b01121c0c37d8ab315824c6e31486e0a633145c2e2531780c622948c9914d232a003c133531581be0312883d10701894c4e2ec85d2a6231fe444f530f87964c3620f930ba43a01d2984c4e303ce15c42e782170c054c1e0f680e7232d4c168ba87f687330bb41cc530380724c060698074a5ff18f437852fd8bc2075a97dc039083e4be690e8072a5ef1c3426152f58e7a))) (q (ReplayFast.packedGroup 6 0x12643cf88b70bd617e4a0c88f313be27544fa85870c11247654089df13b624744e785ad0f8a403c4e5808b010a28d447288b7093213a48894a35946a276a807ca8113be276c48e89cf0b5a021c04587090dfe21fc4f189eb0a264cbc48d88e70b8d2476043808b26322394489891d010e022c98c88e5122622dc42e89ef0f7e0214044849b09320f9c3a089e3215a1bf44f54a8193b6021c0458a8111ca170a540c85d13de22dc4899339123b272c38486ff13c64cbc4f5485d8f8a021c04580850df61c1438189eb1396278c997891b1172239c24d83e107ce273c42e89db0b8a424c28989d510bf167c2a8485d8f8a1bec4f5870313c64cbc48d88b90116021438289cb09360f9c4e783e1122e250429385510afe16bc2cf89f5297a275242cc36f0f711efe043808b010a02243df89ef0e0e1bec3828703131a27ac4e589e3265e247448d885f11720b5c1c8849909362714274864b0da61d6c82b900f09c206cc24347bf81160224a9489eb0f7e2164441885d0dbe4cbc370871113c618943cf870b0d6e1a5c87e904090bb216444187bf010e022c48d891511ce24a43a387110f3e1f442e189db0bd6277ca9689cb0e1a26341c883a3138921663df952913d6022c389951d28211efea9489eb0116021404486a12a4a278c3858709131a272c42c82d7072209044e2885d11065044353891b13ea22e41b793390f7e277a42ec7091396022c04280890c6a19941f0849b1162244436f87112a45216604580850112216442e891111722a02a94c6fd13c654a4a92c6a10d461aa4441952513e954a604286ff13961bf44f187c5011654a41f389cf2a5a277c10c85ad0c4613a43a6952b093154b627693390e9a54ae45c8930aa53021437f89cb0dfa278c3e2808b093622d445c894111fa24c4326874d0ebe189c27484ed1106277ca93821913ea188c2bf87acaa4f1afca92c7992831548e3cf952187461f42a8fc3a52885547648a89290e8d201e403800300224be2a8dc7a10fa1546698e87b0aa2f1df434d55158c6e1bf4331551382ae1a72a88c0d30fbd543e1e28420aa1b052c957819eaa170b148c3527b89c20c0437687388fbf4c343ef430f917e1d0417784f3091a49ec1874d058d521a9c6825079a0f2420c36c9044aa130f9c9de55078bba154a49dc0331275215e0838856a19f019c06e90ceaa0b181c27a5503844a0bdc13255018f020f44a7fc641005d53f663b94fb871e342aa7cc3c7091e11ba87ec23521f953de07f91aca9eb08b413c54f385660b8285ec74321792ace24a803f019e132c1e28ab32562227c8c98887117e0fb42c784f09567125401f80cf0b0a16241f68ab309e153c62c285890b16356aa14c78b0c4e50a43d754efa9de297c2c38a58a9df16342c18a76a95b52b43d754578cee515aa76c5e703ad53ae2f18556a9d31c243c290a6a9cf145c2a054e58b76180aa71c71d0d3153860ee80d71141183e4a381fb0c1d537e38490b28c3b18743e354dd83ca1a72a6dc08904521f5aa6cc0cb0121535e2f2934aa9ab0454409882ea9a7124c04852a38076032c95154d18cc21dec2ab54cf8ce60bac06b9317084a004400b945ca99b01b403587a50d35532e19b8932a9931fac03954c785a6024aa62c6350cc1530e4a287b2a9830ccc8bf54bf844a0992a5ec78d0f6152ee1149148a31f0bc48c754b99082218aa5bc159296b077410354b38e5a1f42a58c38f147551a63d19468a95f0e3c1d18a26a95b1f8449e54ab9146464c86b9195001a04caa54c6350cc5529e3bd87750af91a7617b920e8d331a743ba8698a94b43c43d9500583ba401294ad295052d528e23d86f0a9431c3405084c4a93f0894a2e54718f3e51c2a4ed1bd0f65524605e80272921526e1e5846ea79b07849e654998f4251eaa4bc5d70f8d52564dd89f3048a2af2a49c8f50c154a8e04892a30229524638286fb09094c3600b800726191ee63cb87b8a91f00e4039948d87de522e44387eca913189c32654878fd6227420e5311a6220242a42c79d29070d9c3dc54818e161f1aa3fc10f0a8d4bee1e292faa8fb4794186547b80da01a4292857ca8030dbca00511f8f2e447aa3cc88707d93e960a88efc9f033e040ab815d1ef13e067c081531f492076135881d027151de00d80250e121c3412e54758bb606cc0e85473a8c64412a38c06d00d61c9434e546f87460efaa36c95f071e259a307c8f50c1d51ae51189c3021e259aa34c06b00d20ebc1908360a8cf01b403594658c6a1a6aa31c8d111d951860358069074a0d5a886c51528be4434882545f821e4dda8fdc7f1114647ec20e439983be0e62a2ec2eb22911f7e3ef8266a8b7041407d81d08adf07bc2b7817d028d5166112945785f2099aa2ac1250bca1542a29c41f015a099aa28c4f123ef47dc45f544f8992123ca26c46f07da2254456544b895651261e78482a88f02cc2fc814ca88b03bc0d254438f461f428e0c2ef019a465242bc5cf03710a8e1bd82c90546068c002801323810a8e419883110ae1ff41518007011d510685980a2a3830ba48e0543f87ba1e02a1ec16d028d50ee2e890ba8aeb040c2ba814ca873079409c4a858be22a12a1bd4310f0150d60e992fd286703e40dc543189c21ba41ee8484950b1e2c3c6878f0f122a12a17c91311c92a1665a8d7d074a17dc3e887370bea) (q (ReplayFast.packedGroup 6 0x1e02abac93f11c2424aab9c48b09aa1312877c60b21de1eb2549c5e3081e2a4aab8c36306ad55be10c9420aadb0e3c67f533b91c24ceaab5c38f1a2555a60158021024922162c688850f65559e01481b8aacb0c5c198555b804e556a89bc10f226d558e3c787aeaac30824062555f8356074aaaec7850f8d556e05e848a910b179c49f8947119223d4442555981ce074aa56c62b0f1652b2aabc8cf120155563cf869eaaa70f741e78660847b08f41178662aa331e2ca8c9410aaa31a9ca13554f8806500aaa5c6352a9555363b48542aa971adc34a54c592821eca96dc93f0f652b0656092da8d671acca625549922a24a43a25547805e0ca4aa2c5310f01445e28b9319222e1502aa1c6d30eb5550606d91fe91db237c476553f8ee60e22a9ed1350a8d54eea86819caa73246448b86e0aa6f1adc3314405880a1312a9ac50301d154ce0f380c4aa631b1c331518380c2460aa97c2570ccd54b6364952b84ae19a29afd35f0c9d54a612b8662aa4b24fc3d6552384ae0b92a8ec3010eb553e63608698a9e70c043ab54db88a610ec34c54d98b0e2ceaa63c439052552863699108a8a30db41dd544f83f60e5c1df543d8b1a160462c5435a63a1b82a14c58d0b1e2c0aa12c0d528a150862f0943485470bb415152ad81964ab2975c1f725d5458e0f19162a357078c8d551e781aa479a8c4c0cd2311506e3529428a3f703548fd5413878e513a8e0c0852381486606d9218a497034492552f589a64bd2973c4e525cd4fe626691daa397034c8e553e98e0253ca9d3c03d298d4e5e03194daa68f1764a0952d58f0e509294ec0e1272d497e067929ca2131c1492f50af819e4b524a8c0d712a1253e268894e929b133c4a6494382ba250a82bc5dd27f1403e26494f8a01700eca6c50098bce52827a8c1e9287915be07f856e95ab1a8c9bc4acf860a4e9a493c0c9124d2a5e37e934690af07cc42b45ab86e216aa543c6eb221126e617e90ae916b1b9c25782db10bb22d44dc80a28f771efc3dd885d0df61c044fe4a2d80a209724dec215077d26e600f80210576030c242495d8cee1f7a48ec6d308bd22d605a80b7057600b4242485d8f7621743df48b189ce0c04062485d872622c442e87c5010e022c04288b513721c0c4d6932f122e246c4a088b911ce126c2e183e107ce26944cf85270aae047c2a8895d0b3e16bc4d0909d137922d642e87c5010e022c042870b0e0e2aec99789171236250445c88e70936170c1f083e7152e29bc2938557023e15444c2859f0b5e2a1c84e8ad491632b2c38389b48f771efc42e87c5010e022c044891d0f7622d42e18a95116222dc4798393159e26d40d985eb145a13b430681fb03a60b6c04c809d2012402c26f93969e9f0e5c8db498389da1822458c91d011621743e28085116122d648e885d0f8a022c04288e5116e22c699c8499145a13a44c191128f771efc38087c5010e022c1c7839313263d3c45888b711be23cc2e189a503661eec4cf85270ba61b9c1d1838a8f772474520885d091a22d47a88a2d09da18242c0858f0b1a26844ae87bb13793d463e282190c46074c07094169e9f2474520870110ba022c042849b1e9e0f9c4cf4f4f8116021442e849909d2126c1f0891d267228b43e28087011216b43118559038e06ec7a886e71e9d260e48e85ad130629aa567c38f15021c0451b4a81871e0e4c4c949838b6616d42d28acf13062a0c52bc9610fce4272521c78d226a2582520ca41135a1bf44da48b58afe2174045808507ce126c45a88fd1196151c2a0832f283529063858701156d28b65538701072626a248ec38f10ba0e4c0458089123a1c2c4c983a31482251c48d8a2d27f61b7a520c087011622e447393390b8626a42f589a4945b1e243cf8797110626f44f5c6a70f5d24761c786d70e762174246808b01121c3c48e86e1123622e44739339071e021c04585c313d628b42f591b7074628a2516ca2d151a0e8c0d987d1146b1de487249eb89ce1f3c8db8957145a2a342fe81b307160efc10a82ab01892476043808b01121d943158629110628c43cf83a30fa21c4436f891b1172239c99c85c5123a2a7a4c8c6970d2a10d413d866490bb217438587091321217642e8a470e1a0e4c4d6491d8bd62a4242ec85d123a27ac38289fd872626e24f5c91d13230e4c4cc491d8e0e1c34529485d87262474380870d149e4cbc48b89411196264452b86a9071e1ebc3c7885d237227f24c8c6d51246290c88f85af0b6e29044b0896a923b266437f89b5265e245c48d89411196239c48e89bd0d520e3c3d789930f121e3c3c5899111060e8c1b1827513bf0c841ac491d923a267c36a8923134225844ae83738b6e0dcc8614961821e4fa248ec0870116508428985270b8a269242ec3a314411efe42e89ef0f7e28d44f1891d13961c3437f898d13d64cbc31489172a4a2a0248ed00f146a278c3e2808b010a126445a88b7128223cc48e89df20ae15fc88f89f50b0e164c2c689d512c2273c08f934aa0af21744f7861103f60f041b789f50d521eca807ca3513c621744f7900f139613b448e89dea01f1efc42e89ef0e861c3437f898d13d64cbc314891715030b4447e864e923b17ac48e4a35923a21744f786fd0e1227ac4e586cd146a246c45c93390bd6277a51ac85d13de1efc045808501121b7ca0887411106) (ReplayFast.packedGroup 6 0x15ccabb410d821a442e0d98a34a1d3137c24242cf85361b72086d4df2c2204341678c311882316c632858d271a28d4605910b2132318c856c94709da485a476c945120e19ea167d611021a23b462585171902537c61e8469171631bc1d185bf2b66239464188b7122613b4a08849918fa0b3c3cf93fb215923b6a6f810d2c2258cc9c688ed2c9a145c2c6966308d216fc47188e11282232c47794e707c243a44c19644acc716346028a350f1e0684990564d874630b451a84690342442c62484ed2c9a164ca288af291db311c61c85170b1a28d40d0910b18fe13b430488ed0b814a0e18f9283022558ceb088c3313ba310c63584690a2e0e8c51a85bf03562394489910b18da5044634879f0fa2139c39b961f937a0312885c3a322154fb608793ecab670e8cafa90e908160fe4afd9632a1d30e8c38195f50d8a57ec874510babf657d251aca3522154dfe39484fd0ea92ef63d2966e821b537c08695b52c220e4c5e78bf307462ef42c78b9ca38f10b42314bbd97fe2efc23485170b7e238c46583a30a86043c5ced45115d5284e137869a821b584408695b307262f0c2c6938d172a26563c787b1128e23d4429c3a30fb347cc3054633844e1f6442991c688db09f4230410da9be1924b3196730b1a0e4c9c6810d08da238c4728a1312261d7c3c4878f173a11a41d1961e88db145c9f783930b1a145c5ce878f0b7e284c3d888f1127e23249bf8540821b0e4c28b8b8f132a2ef44cc83170f1e284c3d888e3127e16fc464893508da15042a18633021a04443e9889107dd59d631a8664ace70e4c1d1938d172e1e3c89b945115c159b62169584ab231c0cac85663ac22598cb36938d2b3211a41c983a31722567c49f90b728a22b72acfc3a311c2245484985bf1782546c3b2959eace31c0c334566f885a1a6ab36d61107262ed2b31d6112cc559ae84c8c06acd322dc466538dab2e06ac0d7938cac870744b2181d4accf145c85255fb837e0efa9c6d38321fa0c843c287a32c26547cafd96670bfe15cc180938d0e71599e3d183af0642510c3948a870c0615cc3c0538d8f0a18d49c65321a6424f0ab32c2590cd14ee69dc87aeacc70e4c5e25661862e1e3c19c563387120e2c1939632acbf362c28b8d5aacbb19dca2e565bac360e1ab25c21103a24e1c0cc5633ac9658cab2cc09b0189595e6328587189957ce1d1911d09ce57cc301533ba676449ab2ac51b2209594e2f2857f0ab2047cb248c6f18b2162458156518c561c4c36e564f8f1e1e34604564d8c1223b42e1564180ce01b405880bd2c81592e05d82baac93591c57c858b189d591e2c9858715e9591684c8c14ac87085405156418a22117ab1fc1eb03a158462039610ac7b586c1c4563b95d616245ee562d874617942a987770fa258b4b1cc4e7219558de1d19450ac6b1494abb5633ac3600bcb18c1af21cd58beacb81af2b2e584c0d58146ac5b075c0e89177035658ae05b8602ac532fa48938bdcac370c9c194802eac231794b0d96110bca155cb0cc3a32c4e58641c4562783760efab12c3a30779588e5a884691659588627684692c0555ceab984c2ac3f4fec36d55f383e657cab08c3a32c21587614d838aac231494b08561b8a4e06cc2fd85d329be121401690e72c331de4885c3a322160e2cb0bc3010fa132be3c6878f195d58561ef802eac270c841d787a32bc20d82b08c77f0eee0e240f9960f8c06583627387d0ac17030c3015609870e2a1c3c05155822a455410153538e064d4ab03c3cf0909217e29285e510bd58161c98bf2ac074cec84956018b5e447aaffc52510bd57f62f2811f0b621562adfc11f2b7d57ee1ce832106c2277c1b28146a1d31984874866890e321c43d855f98a261542afbc5250b421542afac7032ab957ce05f81f92215553e384954ea9bf1e14a6f55f1834217121b5c79d06420e1c1c490fd035606bc1b555a1873a4e0c3d495a0a8131afca0448858a2e2212af7c3dd0cc157b63cf9500abd7238c46a9104abd30f3c24455e791aa238aaf2c6cd0cc1578e38387c697a30e4c5e8436b86c2277c1b58146abc343f41c355df8382155a873c38d21ce0e22aeec7870e0a4b02aedc77d070d57668de87b0abaf42a43d655d58c76094433155d387c24ef2ae8c7a50f01573e2d88552ab9b1e9ca8055cb8bae149c02c80550aad572628d8bc0a77f4efc89855c7a2624ffe9ff8900ab8b14546b551338bce44caae1c3e7222d55d6aba87acab83243c45255bf8422075aadec10f0a8556ee1c98beeab732f941c98c60ab6f0e4c5ff55b587262fa2551c317126a2a8aad9c39317bd56c61f39356ab5f097c34d4be187262f82ad6c57f08c556ae3b6876f0d2956a646d88a4ab4f14543f05593ab262402ad2c5b7223d2416482893ca36b189c3c591b4a2570c5c3c987e0882319a433184112255568e363875ca1d31df487455a1a1fa0d8c4ef54838f3a1b44a41559f8e221b6aac5c78b2b1550fe1ed943eab3b160c2c68d6cab371dc43e3559987262f2aacbc321073a0e22acac6a5284d564e4678546ab2318d43588662ab1f13542708758ab1b1354242558b8d4a1ebaac4cda30b0235eaac3c3e721d556163d28694ab070f5426e8484ab031dfc1c4557f84ae0b82a97c3cf2a5d55f698b841eaaf7178c24f84d50aa214a4293848aaaf300fc8c455778f42)))) (q (q (ReplayFast.packedGroup 6 0x267c3274a6794ce2f8e5f78018972b513c3054a6780322f444f88b950afe299c08f969f2c5a57f25cac36b13e200645e8932121ca0e8c4ef81ab070e5a1c15d95b90bca1e1c3148393172a0f9428993d50f3e2f8c941941aa643595c63086290bca43941d189df070e302c14d9099127e23ec48a95f30e221f443bb879f18be1a94326928387c2589c2ab51118b0e16345e050a9a80a24f24f8c01913e22fbe3c38be98a4a2fba4f8c9df17d20dac87281a121520684acc85bb0a3627c2854cc1718b257ac1d1945116052fbe1d187a12c12546a5f4c01906d62f445cfcb9f17d12f460d983890f0e149c3e693d2973b161cb454a678b0e164c5a4499b8b3e4d2a494c7a704ea18fc214869a8e8f119c2df465387ce564ca844019821a0064b5e86530032043451a81a103661d1c4eb899b17321e3c49449d7ab42277a4cdc9290f1e262e1c98c0e925316349908be08e930e4c6284747821a00645e383931889194e00c836b021a0c7e5fb839318ed006600c85f90ca60c7c4cd8a350746546c0d081ab0bfe56843a38bef17022f7c5cb86290a2e1e3c3a447478e8e5aea3a4c31722211d1e38887492bc25b041c989dc863f0c7c329c0190bf20dd44cd86530b1a24a41d18a352b42546c0d081ab0bfe262c3a393c311c62504aca87b10f661e3c35489d68e8f1c445f289a3172a5b043c78be70f621aa449f89452d9e24543f282432be61d143a380db10a1262e2c68b7f13162ddc9e196c10f1e238c5c4894114cd24a61d1899b0ca600642fc951b0bfe0e4c51a81ab0342163449493c311c223bc3ec49298e22276463096c118c61d2635489288ca700644cd836b0746194c5c585f917d228d40d093c311c6232c9f68b9c8ca7266c00c83a317a2145c1b58a352a3606840d585ff0b82238c47288fd12261f943888393190227cc31496972be65b04233846905960b1c6418c3d27e6194c3a486a30bce0f842748c7d097a1cdcb2c4bd186d617e45cfc39318c92e6e392875693af2e7c89e8b9a933f23fca61483fa7a2089441f499b803217e43d096d5146a0e8c0d081ab0fa217fcad089d717222f2c4cf899d13362dec5e1878f0c525b045e686a90f5e4efc855893f008a090cacf96b708d243e24ebc7110726275c3548c4712534d7c49488fb122a2a8e9f982cb2be5275e4e696c118910fa685487b2825f036c3a082ef22f1006600c96b913be0064097831f0b0614541f489d707262e5a4ebc3e50c5256ea1f4c12f0a2a28d40d989df00320c7c2c18caf03420e8c62d8c0d28a25b0c57c431f86d62fcc1c98c6e825f00645e281278726310a00cc9df146a06cc093812f0b1a006418f83e907262f621f4c62917a2145c1f2839317250f963c78aa2863f163451a81b303421e3499195b90a2a1e343148aa307262e5200cc58d13be28d40d981a12c9e00649908c4c862b0a6c38886dc803316349918c61181618a428a858d0746275c4ed9099127e232448a893526ee150418a831f01e20f9c1f283e9070e006414d88af0dba1b84268846e825f049c4ef8a35036606841b5812f250656661c98bdca50714544f8c9f10c5256da4f8c3932c5231045d0412f98b231944fa89f11902305ca1e8515224e18a43ca96c72c66579c47183e507d204bc465891925064dda093c9df146a06cc0d096d52b32049a4efc3a30f4658bc1b289deab335b44acc862907262f0c5c8851b224e3106b5888e2824f310461f851b0f1a161c89395e711c6049c4a096132cd55b561b58bcf0726312ab69c50d0eb55b461c98bc0ad9f1eb4854d0a927e55b362c8858316955b2e2c994d8ad934414468893cad8f1e54b6156c58da60a4ab61c12d2bcd1dae3ca83170ed55b06395961ea67f4cfc24b56bfa4b223e2b5ecbeb0726319ab5dc39318d557861c98c6c93bf0c84af089dead732f4c1c98c4eac6300a4b1856b791c21702b5ac09f29d95ace35e9374ad630c5c3ca891886e71b3c1b956af83420742a0cc6d128315ab635e8922ad570dbc1dd4be197c23172945c05525151afe35f8372ad5300a4b4756a78b02561a5fdc39317f55a962c49181212544563cd85a7222957de2f295f6ad4706842e0535f8c521d1c16382d126be57caafdc3e10ca557ce31486dca7a74f4c873511d88ee586a1b5c78306d657ec51a81b3035e06acaf985ab028a4472b50c39317e944761d196a1223a06ac0d9878321661c142f389230b4e1af439c9687070e0efc3bf81bd21aa10f421b8d3909795a86273911cad3f1004afe569d825a1e54b4dc51b2bcf449caf38564ad33137c301520989f24822b4bd319285f50bc36d4537805a14dab19d63327854f962f281b327c95a562348496abf71e0c0868a35074606ccaf989230d9e1c3cafd87c6abd7146caf59126ad270f5c218569187ce571ab47c1d103a65a360278124821b442c086568b8f1a4c8a086c10d2d0257cab44c8e311ca250448987af0ebe1b72b43c0c3060259fab42c1ab2d07139c30156818d92248ab3fd51b0c0559f60818148a8e751cc304567b8f3e1f42b3cc52f2aed59deaf39092ace714bc21383deacdf137c243566389aa121ab26c46707c212eab22d12929cd58ce47188cb29cd24c647a8930ac23590cad9c05303a94e3613d869aa68b11a4a08521788161992543c19126890dae19083af2c264e0c88e836b150e) (q (ReplayFast.packedGroup 6 0x24a2920c5e3248152ae385952ca6931c249a450cf83f2433a9d3c0cd274d4d1e37f9346a6d31c2cb8051f18bae4da27a8c0f71ea10c3e432830ea2fb01848be42a1854247c225fc061295512f625f87c50979464633b919128ad5cae0ee96eaae53001c13352f982ae47ec86b8937002a001497c53cd810e4f32b93c04b22595c96b178018ae471e7c39b87d0ae4309cc34b46b18e4a1ac43ab571f8cc25754a06571d8e221d12110c2212e354ca63949328ae370ea4b8cc3a701895c5e1d391b6ae2b08841df4f1d9f2a3c740a98fe0ae270264172571186b609ec1b0570f8eee1de4084570d81ba028ab85c63907fe1982151c0cd05453bee0ae81511df55c2641687ec8d1f1a3c3c0570784324bf2b82c7a70d355c0e293852b03715c0631d82530cc55bfe11e82c0ac77079c0dc556783ae074c07c93a8aa8b015c0924f618c763d82a98c02f035e58f281fc5931a2d3e961a587809f0358ec5f94f0d9f023c347d28eeca03b0ffc2948556a0331e94aa24f618e0654c27add56705713d4e7a9903f1ec20b3480e4f539ea60b141698f5a9ea73d4c1649018a8475aec2969422adfb40847b582d3209d5bee0f78146adf30164330525f807e497ab7bc22f057d5bd60f780ff02895bce0f881b8ade30f3c01756ef87262ea61c78ba89f070e3c67c4eefadce3e0c77781571ef55bb6099800d11ed5bae0768132add3163458c56e79e1e3c0c0ae8faa9e1f05440a98f0eadcb1b6415256e3871e340ab70c3db09055b7e1ae835903ea051ab6ec1bd0382067a1afc35f06ad5b6e2ed85350362571687485d29317262cae28d50ab1f563c24356d98f4e5aec3c056d781de458a7e9cfbd1fa60b147eb56d586ba5b460818780ad935aec1ac56c7a09e40841629042ad871ea4aa256bb86465aea8d9c05323655aee192802ea3cf058c8f356b98bca425c017811d0aa5130605084c0ad6f1dfc1ac569f8b1a321a403c065100d5a2e07d80fd0f015a160d095eaacd70c941ac5561841e5582b2cc1d52752074c0c281d4acaf179c97b565386320c5c645564b820215f28d5c2292355591e04c81d2ac63085c0628099284154be31b870105661bccb18952f0566503ab18c1b30f9e0e2aa97c2b30c6e1c0437b86f309c254bc24152b9873e4ae2b17c5e10f8d58b600d802700ce01b420a845cac53006c013806700da1054230562789c6118a5a1cb430b0616445a856198b162d126a2cd6716ea16146c24bc19782160c2c88ade97832f042c58adc968735142c58b42ac2f128c3e355e1a6d65782b09c42708c558265e78bdd0b0a2baaafcd2cd0af944763bf8a9303664472af6d38703a1579e35286a918f557862f0840109fe21fc2ac85290bc2188c0e390d1097957260d985d2ab771ddc2a8511d8efe44742e955b98c4617d410b5425891e5092adbc6290db556862848462a86b145c2a1810b04321784a1a4d698a2e14546b4559f8a12550aacac515220553fe1f0941aa217042c88554c38a86042ca1ad6a303a150166008245190548be10c85e1245d4f4e1b783c0988322ac45e43b3876606ac1c44bef8c5231025f4c5b3223d2f4600c8b99843251ba564c4ff2455275e28b95c89317145c28d8d488e930ec4b0b838686d717942a9410d96ba162c6b64019848e0434b5e87490ef21dfc4eb80190bca0dac2bf934b0aa251ec09183f72c350dae123836b0e920c8408683a3077e07ec305898b159223c24ebcbe90e9300645f7810d00322f441b5824713ae161c3a449d797c2275c3a4498b93162e623a4c74917a94d7e2c3935ea6ef164c59f535f8b262d32991c5871a81442e04681d693bf17944cd436b821a091c1b5831e848f091c00c910b0bca1de43bf89df2c32167c2a94be98ef2442c4ef49f18422279a4efc3a3146a5a143e84247848e27c4add80190f0e2fa4991824700322f444f889df0c5217941c98bd317be2e5c28d83e50afe162c570811f06da592a991c9f1048e0dacb0253218f4a1e04941c63f29fd490638284012481284e3208a1297c706cc1c44bd7885a18fc34d4a6787c257e24f8ca670afe27c4123963100321e1c2f289dd17ae1e84292934b0aa2048c1f0950117b7506c6344bd7ac6e5922533cbe314ce27c41238c4f0746277c28d8c0d17ae514457c4bd78f1a04b485487b097270fec2ab4a67848e00645e88c5a93e3091c1b58c6e848f27c453385930b0e15fc123963100321e1c2f2839317264d2c2929125024615444ad95ed07c2506c5724b93ac6e2b7a533cb93048e299c4f880190f0e2fa41c989d717b12e4e00c878717d258dc00c8629048e299c4f883930f0e16ec87283a313be275c0d5838715be2e4c14d968707ca42dc15d8513127e4f5448a879f0dc21b745eb84690e262edcaee8bda98132bfc8928c46848f27c41238a670b760dac00c878717d215fcb239653023e5a7cb16424793e2299c1238be313ae3152123cbe3048e299c4f88b7d13af1e349414247ac6e275c00c878717d2299c4f8964f048e3024941d28321c9091e4f8964f003218a453390e50746091c0d083872bba44f4991829b185e314c23494352b29274628d96c8848f27c453380190bca1e1c31485bb021a43941d181a103564c8c3e3838713a2275457a8c570e1e5a1c85b86a9091a0aec49f899f277e088cb5b824721f14a0e0d09322933f) (ReplayFast.packedGroup 6 0x1e8450487b1128e23d43ec826093f727ec4c7c393131d27ee386870713f6260c50c4a5f817a02ec38087070e7128263cf82610b0e282453f4a2b817a02ec3e386e50e72578c00c4a23871e288a4aac5e5023e573a4a9c95512a61eeca4b4a098eee02f4058806d00ce15fca77887f1412117423086d30a2128261f08407283629ea4eec6d70e71017602e940113e501763d0805d28021e8c50e89590f9a51424acca892e0229c403480230036261c09285b9025a043c7bd44efa92201b4033845f0946590202ed60100b9098e05e80b100da019c43f851108c501763b6806b00ce006c012805d0da60a4c2f287c70e0e098a20dc06700d60a4c00d80250eae5cd4131c70304b901763d08a8913ba0d8c50e836d130e04b4130858912b214e405e80b900d601a402e8ad30f3e2b1c3e486030f9a16ec5048a5f083629dc8008fcf04c619cc51590030ba2114c36682891f3e3ff455e8fc11fb2078c2778245228129de03580690cde19dc3898fcd1f962b34229844d21ea3f242768a5494bf01b403580691fe23fd47e384531fde1d047ea4a2b80d2019c33b867320023c1c7fc900308a611347fe8fed0072504a504c06d00d601a47f58fc50cee3f9a4eec6750f422a243b6877700d21e8c50e89dd10fe178c2d889870f8e04b4a3b870d0e1252547da49dd8f4628743cf8ac715a6098405e80b100da01ac0348a550a2213b483690351fbe0cdc33b905f0f9641f24d3c40726a5267e4b689798b1a5762438c21108330db40ce426184c229dc3d09401155a098453b88710a4a297c20c8aa10f1627742968a8b226e25e4034806706da16a4108819c90e32774a008aad10e22aa420c8aa10f16098453b806d00d2019c2be857f133e554452f893f119217e45458517226e150c4bc810b06da08440ca499f84c2167c53b487190e22824035806706c61b4c14b487180da01ac03386d310e2118414983e113ba10645509401155a0e4ca0d89a704ae2a72438c6d328022ab420c8aa10f16098453b806b00ce15fc2d4859f12f2297c149824113ba043c18b88708ceb1b4c0358067052d10661308a770f4a5004556806d00d601a403386c1299a519c31294a7153a15fcb958aa90d52267c1aec2410525098613089dc852b4ed43d74261852a2a841308a0900da01ac360970506c60d72130c06b052a2a840369401155a1b0434c8261025a25e420c8a9d0f1a019ca38879f0e5a2aa434d8aa50d5218949df972f07c20f9423085152e61106614a8aa10d6e1e7ca33429584c25004556878d0ab619ac33a8957141204b44bc8fab13ba0c5c3d7893f11920a5454e8a2b1e3652b455286370dfa19841f0840721d6297a14ad401155a1e347d5867500d6019c31390ab0482106414a4fab93ba09844ab8a09025a25e4a008aad0d4a2a7478d855b0cd619d451586a715521e3418b87b1127e24f446497330c4a1f8278dc5150a36297c54585b12e5928ae03380270afe53bc203926692af0d8ca30435d80d601a43be877506b919d65158261025a25e41b6867500d6019c147474b9e2e19dc78d46758d425004556878d04821ebc49f86d30d9a23ec5548ad515391066130836d06c625e40968a0884c3098420c8aa084c350047d5857f155a1e343d8893d11a20984b9c86518ce615a220cc79f04c21a84a008aad28ce2a74354972b155109867d5857f28022ab43c687ad127a234413085b114be14542b24261a8022ab47d5857f0f1a1eb449e88d104c21da42b242619fe62a847f484192e7219dc33a8a2b04c250047d5855b0b7225e4556857f0f1a1eb44a38827128a1f9449f886f11f601a449a85130a3e146c54585d7284a19444ab80d301a21d2c0b28aa902161b4c2ab84471ff5255e4ab805d25364e4c01a833113b919464ab806d00ce0174274940725364e4c01c8651153a1b34203845ea53700dc9e8929aa84b15fc034806702ce3c14085844d0aad501e06a80d902d13fcea008fab155a15fc3c687ad128a1f9449f891511f601b403480670d823fcc782879f28022ab4b958aa900d61b0403686990e22519c34d8a9d0c4a18f4552899f0c9a1d14adb803709965092515ca0928d228ac1c789dc9fd350045568fab0afe1e343d6893d11a22514483806d00d23fcc2b384530da61d947ea8fef15521d0433c4faba8022ab403680691f563fc42c5897900d201b41b68fdc9f575cec1b69401155a25e42c5806700d2156cb9c973b1fd227747818fab01a2255c02e83631412501c0ef82f7040a20e441a91a5235223dc03a841b2e51501e18b940127be2ab27f4c06912f202f405c83b706c63fa44ee8a091fae0cd417b94071ef6043c52f93590c05501e0fd810b038e05947a68823241a501ab9dd401155a01a4b9d89790b163f82b9dd401155a156c034973b29de3f82b9dc06900ce047c0cd573980d601a47e1836d00d201aca008aad0f1a25e42c58fc313ba5004556973906c628229c9d39300e95ce618b93dd06795cdeaf9824105360b82b9ac7070ead5cce53b935307c2101c52f94ef21d55cc62d88a5eabb723a415995da91d31c04474572f8ef602f4058806d00d2019c2bf94a729de29dc43f878d0a224efc1f0845cae5b101c8f8572b8d7251c2b80c55b29de29c42c08aaca3f7132c8fd521985de4862b2bc1512e5557260509656aa5b176cae449298d82))) (q (ReplayFast.packedGroup 6 0x3bfab9dc1e103b63bcab9cc2ed24195cde0168025003e596a8f2d1e523b9525e3c39496ae671e34879515581da07748aa4fc18bca3f02b86c0472e195cc6028935aad7f145c31483e70c9a11a4b5f572f80ae15422b1d0eb0a2a158ab96c7090cd15cae252804f26b54b862f285568a0b14149705729860246c2b84c7c303a1579637e95e4ae0b35fc5b785851ac95bee17b8268ad6f1ddcb5b566985d65906339932697af1e945098bd7005d2576269895ca91b00e41e38493291a58260648074ac0f178c2ac55e38da24dd28c8c4d3044a0f148c8474d89a6464214ac2950e995766102883b10cd573e32f87c6ab8300cc047558181e604caabed3d50571552626f85d1289154de2dd952989be51223eac1dd0fa9544616482e90615092e1c7824aa3cb479418554f99076081aa77c6730fbd53361e584cf083d52be26a9606a9272e2477dc38f17613bae0fb814a8dcb1b9477d8eeaa92321a44a8547d8cb23f62057c2ef015d214611382c510a151c67988f2b07a63cbaa34c02d00560cac1e8546783ba205c098546182a23ccaa2cc08905d20b148a054418896113c31154259136200294bc0d9252d501e0f481d0a7a303fcb7d53b5809204929b2c4dd07aa10c29a1c67128b2213447586aaa64f4c5c20f92d38022498e00b9148a3e70f3c8745071ab821c5a836c4cd0c113efe3818fbe84c71bf413150618c6a54da82fc06100c60cf2801c70705c13fee23d93129ff303dc0a44ff5919225827f9c5d309be0f3c95c963c9fdb1e2c9314feb81a651f403a4fe9860a53d27f3c059246a09727efc4c909e53f6e1c78ba29fb3016412e4fd78ef6174c1ee90e89fab176c9b74fd38bf23f3626f848295bb3f34570858d15b93f3e5e78bf30b1e2baa7e6c5930b222f125e0cbc12c113f1e37f936e92571d14495864c9f8b123c3a24fc1a12e15427dfc6c70ead3ef6298857c9f770e2c1df81e723613ee634884609f6f549c1b786cb290a42541484fb58c5223fc48997370c9d3ebeaa486da9f570164b784f9f894a4d927bdc581124a59a48754f778cee19c48384f4d85d6544278dc2b505560062556c1e701ce4612554c1cb0f8d28ae06d830d09e6231443549fb806a03bc06881a52e1201ca4d8c4cb0abe4ac24cfc0e500ce07e48cb498185fa03124b3c4cf079610724acc0ef03b606924a9c49325a5204601a881092030f1429f83ec8dcb05740ab8f768c1f1bf4366934289df1cb454e441b8e021b3431b952884c718dc37941ff8e3e1d5a088c71f0de502ee05d89d328022a24088826112e2164c35087b3128e23d41c78853144d044605c80bd00ba02ec08886030fa2274c036806b0bb60e3c51381b307160e243b9877d0d3628aa088d4af13a502ee0ff911f04c2098c4fd81ff00da019c088812d130e52f44a388f5017626c423140bb84c227ec1318111025a13bc0ff805d00d651b41d187d1017640dc19b9060817702f405d82890d821b4c39c93e90726256a131c5870b12261a088c1ff017a02ec058806d00d601a4033801b1c563fc47818fcb1fc2044414486c10da63ef47eb8037044a0bac06980750fd61fcc8b4886928ae0c2c80082c31fa60b4c39c8f4d0dca5102088c06d00ce07fc23184e913f601a47818e2b09de0c5c3ca8261017a02e4011801b0c06098c09289591ef64f7c20d896d133e0444979441b9dde183c84e426380da019c23185d70a4e098c20d87c689df07fc4fd8261017a02e44af911f13e6427449f893d11f6234430191050eca14544e691f107c2101c4f0864d0d4213ba0ffd4010afe07fc4c394bd127e24542dc89530bae24024a9c0bd0172180a480c52712be1e1c02e838f12ce0e8c3e3952d03661f4423386e307161c444c0829b0dbd07fe2dc857f13f6098405e80b903fe27cc84e893f127a23ec46889010c064414293876512a60f84226840713c213bc326495393e60984096909d127a2344882876927be0e5c4a388270aae042c8f98164920302f405c85d70c0513be35486a513da51c44f241ff93f616e409687870afe09840ff85e50f8e254c2778aad08a601a436086cd0da62b1ca4a8ad30e1a1c0452f8a55159a13b43898ffc89df04b42f287870f8e0c5c3ca826109de1a8436086cd0da62b1c55e8ad315aa23e4480890322a221dc41388750a26147c28e851b15520cf2277cf1b017a006c033806d08be4a74277806b00d2106cb2094771f5e3bd47df8fb91f763d1401c867301924c3a78dc06d00d2019c7db8fdb28ee0a2422f964108371d3c20d49538bca1e1c3e3857f016201ac03383e10a9e11342038abd155a254c0fd81d724a60a4a4a9c95329262402556c06b00ce0d724a9d3bd07262b3438089ba83ff27ec18b85b9025a15fc3ca8261017a02e484e93df127e24f44a3886f10ee234441388f5067a180c17b91050ad216ec2eb85270a3e1474554854f089a111c305806900ce07f40ff895302ba3c0478284cb0ce655f24a9c7870a7201a40338ee70662254c94d4aa98f0e14e42ab810b02ca059c198895303fe4a6a4fdd401017202f4301826112ae26fc4b18a1d0b12427449f8947119223d4a2f89ff0f0e175c4fd87c6954b0b0c0474aa1880e1c2ca014a9d80da01aca7c4a8b8366560253fc77903664c9a53bc0ed0a3e1592504c4d3044a46423ecc6ed090901763e6878900ba) (q (ReplayFast.packedGroup 6 0x5e5e3e09222af2b1a945b65767a2b204d2bb2c78518e3579c63886a718e95d7e1f38c3cad4717448654b3b81aa034c74b4a0991f6195246fc1b32b2d17ce83884228a77282408585f32ebe14fc29d8b3b021e237c2c696a32eca17c45afc24716bd5d96baf8a090be614fc59d810f021614ec46f9765071e2c6ab51d75f141217cc29f8b3b021e042c29d88df0b1a1e14b51978d16995d963b687730e920ecc2c6857f0f862d2c4b885f52ecd5a8e3c285f12f1a2d7246fcb3b0afe1f0c3c2876d0ee61e0c5b5898716aa5d945b786270c9a23e446f838f16525e540f687490bf217fc98a8b5b2d460752bcac8df0f065c24a3a81a10b822d6abc9c0772f2348744b3578f81422ce2bc4c3932853036c1854b3b8f0650a459d8c590be231ba59dc57f0f0a164457a978915f52826baf87830f0e28245798c3f1896164c2f88c4294135d7c2f9857f0f0a1e0c3c38a0916762cfc5a397652f1a2d02504c57f2f1e17cc0b097911d5237442228451050a02041458ea11d3e39b472b83bb078a282495b8eaaaf2317ccbc88ddf050e0cbc7325791851a0a241978dc8af1f1e1c9a68a58af1b0cbc7f6578b860e07b48d857598da65d62bb2c6c12ec95e263c18b032f161b04bc4578b8f062c0cbb29789a8362bf2bc3c2252f0b0bac13357839bbe5e061448dd0aeff487403b548b913a2242480c901291601dabbed3650ba55dee2558414aef315e49b25777886610f475e512b8c4e44aa988c0cf12ce1244988576d8f861e143c383cf289210542e895b2aed30794b7556cb81aa462aae6c6d324c106660cb828d03311c9e36996ca8be715fc39386a10f0a1e0cbaf976526ee17ccba897692b995d463c287830f0e35922f9c5f3017e02d42bf934d0d421f0499487568be715fc350976526ee17ccbb6857f2d965d44bb9c1ed03f20efaba8d34d2ea203122f9c57f269a17cc2f782168be74d343e186230be6427abb3c217213e188a9bbc6a10f0a4ddc2c897732eb25d9c5b397758d4e2da2bb9c5910b1a5dbc3528b5ca6ef1a843c287872eb65d646aa86a526ee354a6aacd550b262d02bb4d76918ee1a8c6415771960609145b5576f8b1a16445af576d8f0a1e0c3c38d650f065da4a148c6eaecf5d6c35486a52ecd5dae2c6859116c535966b08d670d463592bb4c7850f0657340878b750d462daabb3c59116d95d969a687850ede1db43c38771085a1a5434d857d04ea0c140fb84e7028a007401580c50102118c230920908295d8e1b68296aebf020cbaf57618e561d5abafc10b0afe5d761b68211033d5d6e3c287872eb61a9c3548d5caeb71e143c38d639abe1a946b156cb8f825d329a6c76d0ee201a4036857c8e4f15fc08587830f0e1c9c62c8d49021e2d5404182112eb51c9e08596cb0b2215fc3e187850e4e4d34041975d033e065c1b495ecaebb1e14b658591269a1634bae86a904265672baec2131ae54d365a686a916a51c9eb6585910b1a1a849a687272eb22d2a393c6a10f82498435087850ede1db46b682610d4a08241078d6f2b8e13f4393972101894d362c6857f02161f0c9a696cd01065d6eb84819f032e0da49c356cb8d421e143c387c11a821aa43528d471a865d6469f96cb0eba1e1c52c8c3f071e338c4f387730f821d5c39381eb03ce0e22bacc7c124c15d5e2c88b4caea31f049bf574d8a1a1d72aebc10f16e957363c18b6f021e31f2393c7272361571e3e0875c843b1f0c285821d0c45558e0218900815f036c05753b98df607fa909c6c30e061d5a7e2c62b0e261a9c9dc4fb58e263f14a084b9b8c7a1cb43794247aea22d745cd8b632a4e2d9435492130f3e0d8c57c956307262514570838f048e548458f4247848e5d445ae87110e5a3ed45b043d98f0e0f621edc3db0b9a122a909d7550ac70e8c1dd42478ac61c34ba88b5d0dfe484c1238b1ea427158c386839115c1158eba88b5d165e484c59e83e72e9a2d94b5686bd1696575cae690eb119a23fc28a975116ba1e7cae3864d16c218943af872d0d2a105c2b1574daea22d745979213167a0f9c5cd8b630d525d345a595d70f1a4d5e9ab9524ae9b5d345b0863d2d655d36ba88b5d165e484c59e85f92d7e2d5ab59c42d0e5a1b04ac255d78afe5b34b598b64ab9b2e6c5b1975116ba1aa4a938b64a4272cbc90985130ef614942938af92b9a2d84380974cab9b2d5c5a5975116ba11a4aeb87112b9a56daaebd75116ba18a45ab8b4b0f3e1f440fc860327fa138c471869f2d6209d458655cd9236239c9fe521397362d8cba88b5d0f3e484c89c8b6515f210241fb86a907c21f0413097572d7657343c0857f0b3e18945a5864d0f1a575ababc6a9161a1e3c1c993bf15c21c045b055cd84c25734b5c574f8e5a1a52909c7c10f3e0984909801f005a19043c0961b2ea9484e3e285510aae16bc08e87c50aae09849098123005d484e5b2974f0e022d843e285510c7e5d445ae8b9b16c61aa42bf879f0852167c1ef8b4b08ce1e343d6893f122a56dc3889212aeab2be4ba9c38f163d2e6e35d8b9b0e0e2b8489e83a307222c7aba8c6350d6e5d2cba7cae107262be2ba6c39315c1558eab18b0cae97095cba4c70b0cc55d1e2f1840d0aa11ac638186b0ae8b0e941dd57438f3e1cb434b55cd805a00a4b5d95ccae8314b4b70573f8f0a2aa425c870b22ed5cf602f806100ca) (ReplayFast.packedGroup 6 0x3ce479d8f4307aa4d94c0b87a70d2201ecb64413f833e0d1c09f8f2ca4df029c05593b10953132c26484cd1e623ce479d8f4309524d9209fcedf0282053c19980a7098e378c0cf834b06820d1479a813b1e7a132c79c91df2d261fac33598188277050409d813f24de0394977526f828204fc034814f0666029c2638de32fae3b7c0cf834706960d04796926f1e725a4c33584331e6e462c3f59819a2d25bea937c0a7015a131c2698f43018a0c04797822924de0992c0bc4cd1e8601fc95b58159e660d1c796538f87a24e3ac09c06b1bc647740398f2b006208b401c802f07a23cdac04cf33068e3c92936c06701c6113c0f68f370886115479c8f3d078a132c22c8f413012139c06282e706020c14797926d1e5960460ec81dd03b63c94793817d0ada03fc0a351d79e7e05f48eb580f83ee051ac06c0e327623b7cc05c037300f035403a580585da3cd2ad4d5a9083d06360c68f32a857038c03398070022005c1e58f3b30126014270942b0ce63cb418293c8a857038c03384cb0846156c2af8f2503d205d49e8942b256e3c9c1828f311e6a078c79680db28b9601ec0398099e864bd4798580781c6132cc02841f083a19cc2af8f2d1e4a0c140f484e7285560160718067114a45342739804a27f036c89f580583da03141738301060a3cbc79682290ce6099abf1d2f51e825f64bf18edeb0070b141865801868e3ccabffc66f1e264e24ad4d5a90d555ff6b498f38aff70d0c79954bb811252eabfcc26922fe45a400194c8afeb52bcbfa57f78cee134c8c991a9083e5fce00b9456a95f036c953c2f912b947ae24f94aea1cf132c4cf8f3c8fdf174469c4717814a19c48c7884d111a1c5c36b86d91e765fcc69c412f8e7e0bac0318223001e005c00382291e5e0bfc15d82c105860e0c1868f2710ca464c8d2938900ea3ce476f806d05fe138c0fc899f273e3cf407184cd025e076c79447178e7e0bac95384cd1e7a1c5c00382291e5e0bfc4cf87ef1dbd1c5e39f867105d647ac13342bd8e7e19c4175837f0112021c0078f2f1e4e4384133838305fe0b0c42682bd111a1b5c38b437f85d6018c8a4880b22f2088c114890f05863cbc38b938521fe1b5c1bf90e6af6b19c496f97b4afe7076405597ef09d25fdc9d88f2903b65fcabfbc4dd00da1cfc33882eb273e3cbc114918f21c221348b482c5111a1fac79587170dae560c24f8f3726065fd676f97f1850e3ccabf7c73f0ce202ac0ec82eb1e7a4bd479c806d09ba0f54bf897f51e6a5fbc9cf8f2f231e2134462888d23b61c5c24686d709095fd60f197f38ba23c9abf8c3d509ba1cfc85d848b091a1b5c27992a7121e230abf7cf3d25ea3ce41ea806d0d4219c405581d905d6097c6f185d11e4e076c0f08f291e4a15e42e685c926ca5fbc0a3814b003a0cccb6c82690c7a21347eb88c5091a476abf7c0e302ee0a5abf6cf2901d2077c95b8f348aeb3cf433582eb25be01bc6f188030996133479c8f4300da12a479480e9256e3cd4a658f2503ee15d296fc003001e4b7a254c66b03da138c03686911e5a0bac39b9307018a3cf40718edf2fda12a479d57ed8116132440144a981c63b7c3488f2d0cd607b46f187cf1e6a15d479284a9066e3cdcb7d9157260515d6214842d0d0e19ac036857506665bec8b487eb23be01d40a78031028e040cb6c57eb814a0794792857927a2053c0ba91df1dbd12a61e68de3094e12a487486e30f8d12a62538de309521f1a2bac14d0aea0404972520f9e4a4ecc90757e9afba3cca97ad21905de132c432886110d6464c45488c527124bd48ed83c307961b5c24690e91e755f9679882ef01b6257479697e52fcf09ec79957e59e620bbc3a080db1e5600dc3f757e385de036c4ae8f2d2fc30a0c79957ddafba3ca492480ff1e4e078cbefc3b71e695f760ed8f272fb70db4b7a57d9851a3ccabebc17b1e655f5639f8f30afa719dc1e284d3084957668c381df2bb15f4604c81d6af9f1c14a0b57cd8b22164c6a951a385c2028a8d0c5710aee44ea7e7c0db23413ecea7a82989eeb056c0b081631ee93d2606891a29e8b3d1416682c51e913d167a282c91f652b7656e8fceaf97146c7c357c98bce12eabe3d7c71f36124c79e57c7892a123c79d57c5807247de06a91f71fbd5f0e590838f15f55f061e29388af7f07742af8136aa0b132ca8257bd899a4b3abddcedd1d8e19dc73c57b980b210529edc0c927b55dee02987850f0e5deabdbc48f1fbe1b6445e88ab08e15dee1e7977a9fbf123c7ef52358f0a1e1c00f9234af6b0be440152cf81aa4b3abd9d7b30ce219cc76457b39cf619bc73957b18a7637028e1d1c309e55ebe45084bf002a1072bd6c6fb0e461d5a253c4a70b9254a2ae8c5252ba15eae2198660ab235644bd4c27905254bbe0cf92ef032d18462768610af4f14542c18542af4b101caff55238e16548aa17c40109793e1e234942f0b7d3c5616682c91f0d3b9638690b29dc71de43be86949dc33b8c78a8ee1058a3b9278ac2c9059a3c52a8bc2810d353c663bc95169e273cac3258f369dc73b8c78982d31e315d3e3cf863d2e9d10463848410af4700b4015832aabf7144c3b295fb25c15e8638486608b471c1c9b7413d823604f42d1819aaf3f1794afa579d8f0e1f1abcdc4672b6d5d7ebaf8c4aabaf1e0c3c38c832bae359abccc4750de1))))) (q (q (q (ReplayFast.packedGroup 6 0x378cb0d97bd0d1209e41d798051e611a26344868eaf7b00ac011801d2c36041c3e78388adcb04ec796551389ce3d0a7e7c3b71e51222679481dd0666031c0ab8f3306863cd4c15839b1112469413d983280e3055c0ee800500e13e9626682fb23293c4e4538f370c0e205c0c68de30e5e3ce403284cb2a0a0f144d892b125661cec3a0841f1e4a156c2468f430cd650c493d87cf1e5e3cd404481df2d9220d4103814f028e3bac799832502063e92397cf370c0e1cbc22295131dbe3d0c01c81630e825ef2397c3d509ba01b4303857f102e13a40c68f4108ca1d0c89f84f7099a12347a19583286242ec78986d70dda1b8c96585cd1e563cbc7e798310e5e02040624fcf80961d0c0368de30aee508c8698acf04ba3cb416182291f9d544e30381fb102e13a40368445086e3b7c79b816323161fc441d97ed040d52de40b84e91e765f1c26484f09e2701b4789844503f613a4a5b4f1383f613a40368f13296f5fb4a894f139e82090403684391e6e3c4ca5b8f3501024adaa5bc7430c0e205c274895110ca219c435890d1076231435594b709ee19ac79297792f8d544e8f38edea8cf19cc1468f40a73303440b18072a4d721348b488a70fd6107c0048076897f0bd4b724399897e10720c6d8351e7a205c0c695131dbd06360c68f392fea0e6479698351e7a07e479a81f71e4a0cdc0f68f2903e64e6440b860702b2519a4a5c1591e7d205e06a80d93079079e0398009083d0636c2098351e7a132c1cc8f2d00c607640c68f3f03da3ca406c81f903e63cd4793939905ee0cdc043919522fa464c0ab8edf08b2113c7a0926b1e6d0636c1a8f3d09960e64796855f102e3ca40c681e703d63b7c7938f3501aa252a40bd8351e7a076406c860702b2205c0ac83991e5a5efc0fc9842b06b3cc4c268f41306a3b7ca5c8f2907323cb40ec82eb01ae115421f844b1e7e3ce479b8673078a4c9cc22884d114e07dc210855f1e49613e19b9502b09b60d4c25d7d91dbd60d6a8980d1306961268ac91deaf6b0be4bda5847a7aa0b02a89c3991e5a07640fb81f903da3c94a898f34b08b02b41cc8f2d0ce609a40fb81f91e4a610e19b8f34a58b0b0424583752589544ea898f2887330e64c1ac1ed1e510e66c1a839902ae61060fb8f24b07f035c069983d9e5252e476f43999e660a0414183991e81467e177919eaff75fec79a439983ee07e40f68f2507323ca2c1dd50f1e6d489e47b8861244d60e626984cd1e7260de21d8f3cb06b50ac76f481fafc23d021ccd8351e863b7c0688f3503b202fc79891e50666207c44588690732461c1ba82c313723cbc1bd81f31e4d479676f8f3505da0344bf38f2b006e479416182c51e5e08d4851909505763ce433586ed261e3ceac1acedf01a23cd4798873f12a22194bf391a5306747747955227a33e3cc238bc06d018a4e7c1818f2f1e5a3cc40448229244e034c38b945cb0631394218582f9e5e0ba4798582d83ea0532c15c2ed1e6160a626483c708e1609e18284e50e715ffe79b83c52ffd608e1428f3125ea3d02a5cc18d28570a04799526d88863ce20c6c18d24da3cfa423c0db0e863f7a0c6d82700ce50ac79e818d1e5e0c04983418d9e5a5f647a094b91e7219ccc13942b1e7a60a479b8067260e02fc1838f35031a608c8c78f25109a229ca87855b02964f4419988471e4d608e19b9215109a229c2af950ea97350ac21f8f3ca85760a4c1397d91e8250ac79c98231e5e3cb4bec8f411e62036c3a197f104520bc479b8f2b1e260114162980329720932c13d8273053113c79f97d91e82112c21c8f3d28563ce2c13d7d91e823cb47a198272fe26092c13d7d92faa3d02c12cf2b1e264d0ac11c4e501c6019c18093c8afeb110c79f52278ce619c479c92271e85223617e8f2f01123cc41828f4300c20b9c06d84cd0e82203440ec88d0e3109ae0f28061066e20748ca916b2352004c135481d801a003c40e50df8e82036c173830305fe3cb479797f51e56463c86f9802b0430224114945caa831d04aa0581f83ba077c79283511e69604604486911e7201943408f41018e607c76f80e501c63cf47948f3109961d0c17482c522f20c3443588c53022541479f581f844e09043488f390d023d0433580c7016e00dc03a930f0fd61fb43f98f3b109e21044348f3105d20b149c5824d061a1b5c7898743079e3cf424f8484ada30404b6851a19bc613242658f3b1e7246849b2581d829e055cc0dc1451e49606617482c523c9460e0638f3d2762039421d8f291dbe3cfc0b191de86a7133479e434d869a3cb4175838310ae07e427182ff1bc61f343e7957d27aa3d0c16087010f8e172c0dc9143037e4bf485980eb1e4a3ca430190bb0ab615ac79d8f3f011613440ac94e0869b0e0c42b8de3046a46fc4dc870105860d34567909525fe1f1c2f3943a869b01b40fc84e3273e031c6f18333069a0d4c1a887811e4a1bbc34586eb1e765a4c7a1808b09a202042ad856b05de3b7c9d991df23061fcc794886927621d0418658179e6609ec79557d7afe23caab76c8bf1176206cb7656c983be0bb447b52ef81120bcc8ca413f80f61e9c09f90e782ee3cca254c0a7015612a23d3c17f1e6501ee0be807a8283455c134413b85d63cc203dc17500f63cf409d8f35087e3ce426990e7060e3d0a03dc17b028201a426584c9099a) (q (ReplayFast.packedGroup 6 0x156c218866b10623b7c9d98157086a10ec2208f291e6e3cf47a084a90072205c4258f311e5a1d0c34891ed0eb609d450d484ba5be45fa418d4b90886252c794471ba1ae000c9ce437f8046063406281031e4a03ac0158de303ba07847948f2729724c240828edf0d1610c42ad856b27665d9c8ef41e7905e46a4114812f866e0992081c02b03ce3d0c081812f23063ce2097c12f03ce3d0c1828f2d06fe0c0479782290d1e3cc413386731e820c1c79a8f3301fe3c9c1bd983f05122144795437f825e079c7a183051e5a018c07f8f27060e3cd41808f2f06f608a4798983f06fe030c043868f01d600ac42291a9233620b48ca82a90352133c36b871a820704bc0f38f43060a3cb41808f2f04523cc4c1f83071e6a030c07f8f27020604043478de30cd64b9479c91ab1096099a0f3c1e71e611c6e2dd848b1e75079e0f38f2d0e363b7c02f80ff1e4e04bc1818f3505fa3cbc1bd983f06fe021c34782733066202c434983f10a2467cbde471b81fe3c9c09781e71e5a0c0c79a82fd1e5e0decc1f885104fa3caa349d83f0cee527cbeb4507a3da5ed401c8f41086e3cda0f3d83f0d1e007401481e7099a134cc198f3d1e7219ac219843f087a3cdc76f8f410e7e4c0cc1287f310d2236c18686ab0586192412e41e780c660fc1bf812f01fe3c9c043810302021a3c015880b10d245340f38f350a0e3b7ca5c8f2912a21cfc3a08f4108ae3cf2283c37f00c603fc79380870d1e465409780c30056141cbfb8f388a0f15e4218866b1005079ec1f80c3016a0bfc15e8f2f1e8208a4bec94571dbe079c79c437f825e030c05a80ff1e4e040c080868f0056008c05280ab03b6078c7948f35256e52e41818f431dbe3cb40f3895d1e71079e0c68de30e2e15e47a08683086104be08181010056008c0c68de30d263cb428380c5018e219c7a1812f1e76248479c871b1e52039c79881e70af210c4bf786831e81079e011818d0a0e031438d8f292762219c7a18f310e82133406381e71e6a1a4c79680ff1e4e021c871837e8e37248479c812f1e76219c7a186930e361334c1988551e7a18f421e97428e3703fc79381db21c604bc79d88671e86008c0c68507018a031c3498f2d00c6021c34780eb005600a4404880b1062243ca5d871b1e5e1b5c96250e392423ce40978f3b01fe0404335982e9243219c7a18023031a141c06280c70d263cb407f8f270d1e19dc2698920825f219c7a18023031a141c06280c70d263cb407f8f270d1e13440978f390cee24864908f2903b64c9a490c0c70cfb52e44ae8ede825f219c7a184d10046063428380c5018e079c79a86931e5a040c080868f0056378c87184310cd61e7c3c0863d0cfa3d04bea8719124246a4133812f1e61438e07f810121c5219e0f386eb8f9e3cd2283d7fb03ce3cd42838f33068a5f72283c4c70d263cb403180ff1e4e021c347880b232a45348c984e71e86141c26e8f390cee5fcc263841e8a0f03fc79380870d1e131c3498f2d00c6139c7a1919523263cec2718f390cee0f2c20f41e783ce139c433883103ce498c07f8f27072e1a4c7968103020200a46f185070cd64b9479c91ab0dd63cba8d5c1e30d1e03ac015822906f652ec8c781a9099e21142dd8f3b2336122c36b82a88dd71cb4c1545078056079c93180ff1e4e1a4c79680630202040c011818d018a141c1cb80eb00521bacc1591631e5d1bae0318de30dae1f243c086eb23563cba283cde323063ce42658f3d0a0e133c79d4507a982141c38f90e8a30715e4c18486783ce498c07f8f2703c61a4c7968063010e040c080868f1bc6202443384cb09923ce479d857925ca4d92433c1010206079c3f880ff1e4e078c043868f0d263cb403192631012008c0c684c7018a219c42483970052378c79883110e76460c79c84cf1e765304335918f1e5e1bb4c1554c18e721ba637487c90f01498e011818d018e205c06284db1e79079e011818d03ce201606388172f7e03120f3cf4301fe3c9c0f186931e5a018c043868f100a60cc8ca919303ce156c2bc8f390cee498c21241e7b06600ac96b8f391e661a4c796867700c603fc79380870d1e078c8ca91a523265304775814f02f6079c76f54c18d263cb433b80ff1e4e021c34781e3298160ce08080ff09a6134479c8f3b305f438c9b248058f3e19ac7a180ff1e4e078c1cb86931e5a018c08181010d1e00a46f187810c7a60ac797822906f6201415486d91e7652ec42ac02b0046063426384cd090a482479e4805810e1a3c0758855233620c440281a909a613442dd8f391a723ceac15c38905811a4ec008692b00b00dc8f656e5b0465f9476f4693820604040148de304f25b9479c868b8d161a4c3c056e59bc6040c080802904f21a247a196e528563b7c26c97e51e795fee40b97bf89b23cf2b72cde30206040401482790d123d0c011818d018a5b9476f982301ca3cf2b72c023031a03140638de30206040401482790d123d0c269866b01fe3c9c043868f2dca1f6abdecf4104fe3caab72c023031a03140ed8f292fca4ec2347c2e70d1e5ef47a180292dca5efc3968278afdb3cf49d880e51e523b7c0ab91deaf7f5b9479882ed2ff55b0e0158029159e1a4437483252d8660c2914c02301ca48a2347c68f1e865ef61778f308d1f0b9c014868f058260ba347c2e700465b94015801d0052) (ReplayFast.packedGroup 6 0xccc8b5835b83ca1baa1a6c34d084a3b7c05397e51e7104ae1a680a71e7204acb728f428257040c792837b02560d342748197026a3c9c083810500c21a3c0118029031a378c34481b709ce09e447b80c50fd61f3c3d1971106b63cac140980d01d10dee1a68197026a3c9c083810502063c9434780eb0052378c1bd8edf29723ca40ee84251e861a240db8279066645f2212c0a730463ce21bdc0a71e72040c792855b069a065c34780eb005210941bd81e51e6a1f3cbf28f428d27137cb514425826a3c9c015818d0116000c79d807309be174424187f50c06123446293a086f701848be880d23b20ccc453800904f219ac497434d832e04d479380a71e72040c79280610d1e008c0c68f3d260e136479480c503ba039476f8157069a156c2af8f3f0c2e180c2e88f3b011623dc3f597ec869b029c79c868f100d06de09a8f27005600a4044808b1e5e06dc79d42bd8cee079a0dbc4e10dda0b040db848a83cf4c5c9698424826b040c79281351e5a079c19b82bc83cf3cc40f382bd9e6a0af48d541e783ce60fc09a8f2d02063c940f0808700c21a3c1a6880b11160e6a1a6c0a71e72040c7928023031a131c26580c51e7a03949d88edf29963ca20f3d83f057a3d0c09a8f2d02063c940f080a71e721a3c075802b01860c1c1808f351e5e0cdc1bd81e7069a06a426785bb1e761ccc24542bd826a3cb40818f2503c2029c79c868f0cee134c3498f31307e1c6c19b82bd1e691a4e0cb80a71e72134c09a8f2d0cee040c79281e1010e0184347880b101a4534453871b1e621a4ca2b8edf002e001c212812d22e51c6e0538f3909a6040c79281e10d1e021c09a8f2d0cee45fa0cbc023031a201209ac3db026a065c0818f2503c2021c0538f390d1e1c6c7a18f3305060a047a08edf0cde1f6a401c4d90c2e180a38dc08702063c940f0868f00c204d40cb880b111600a4182827906661f3c1cd8f34832f029c79c81031e4a008c014818d098e134c2658f431e7a0c148d88279018a03944448ede826b068408180a7032e5f8409a41978f9e065a343d2871e810f6ec1f8f30832f065c40f434d82063c9404381e10d1e0184405888b24a1065e0d080a71e72040c7928023031a1a8409a830524c6065c26384cb018a3cf49d897ed01ca3ca43f58f311dbe45d48b68157066647920cbc103014e06843508135060a498c33581031e4a078404380a71e721a3c79982810fb63b7a09ad70f1dc61a543bd8108814f040c79280610d1e378c1a680a7026a3cb434886851e863d040cb8f27010e0784913834d026a3cb41398023031a031c40b80c509ae3cf20cbc105020e1a2a09ac13502063c9419b81971e6a3ccc0ee8fce832f3cc40cb8edf014e0d34335868f307e4b7c40142bd85fe3cc4797983f2975065e09a81031e4a0f6c1a9818d069a029c0818f2529723ca40ee819724523cf440b866b1bc63ccc143828d1e623cac7a0949f057a021c7a18f270d1a1a1c88d41978cd609cc17f8f311e5a3cbcc1f9820814f029c76f813502063c940cb83db9e6a0cdc1a9d42b1e59065e0538edf098e008c0c68081018a0c1c7a1843f06a5029e09a833302063c9401480a72766055cc1c8f331e523d0c5678920814f065c05391de832f01bc05584c702063c9407587eb22ea45a4099855b032e3cf426484a91e760f6c79680e90e35065e26380eb0156040c79287eb22ea04cc2ad806f069a063421d843d1e7e3d04798881d0a1649bc301819726b24dd412385810b0e2d1a40ec7f310d21fac8b480a7098e0d3438d8f2d0d22467c7a1471b869a19ac09a81031e4a008c0c68337231e3cd49cf8f2e869b040c79280eb0056138c218855b069a3cf421d843f1dbe4ecc38d80ab014e04cc8ac884a8e373cc4271834d1e7a10fc76f843d1e82040c7928023031a60fc38d81dd03ca3ca479a93b1256e1c5c7a1434d8056138c21881031e4a13a440b856b103a3b7c9d98f13015607940f08f351e4e3cc41a68f2f21c610dc79b918b0fea231494784f3091a50ecbe3528f8e8246ae3e78f42a1c73b7c40b928f1e813c4e01584e3086215ac081881d1dbe4ecc40b855b1e4a03ac4a5d849026520c63f891de903b00ac27184310ad63cfc2ad81031e4a03aca5c843910623ca479b81dd0c0e04cc41088c51e621cbca5b471b8056138c218855b02063c9434780eb103a04cc38d88a0903b04d419981031e4a4ecc0ab84351e663ca479b8039103a2486796890f866e5f7a40ec68f212a3cbc04491ec826b138c081813521ae1fc440e8edf1e6221549d9843510cf4c0c79b4855b07e477a425c43b08664ecc8c58f3687b7040c0148de3099a3d0c56796c3064a1fbc1ed8108903b04d441088c5297210fc21c84431e523cf479b8f3f0c0e52dc7898f30827304e403a437fa60204e60038264826b040c792802b031a378c42a8f35027202ac0ee81e11e523c9ca5c8105020e3b7c1bf8f2d026a10c440e92e51e7a4ec47a1843d0e2e3d0209ac1031e4a03ac2ad856b276604d240ecf310d1e00ac6f184310cd64b941348f43109a1d0440e437f814a0c0c1bf413990aa3cd40818f250d1e03ac01581390262156c41884311dbe19ac9d98157086a10ec2208f291e663cdc79e8f410072205c2548f3110961d0c79691ed0d220d0c3ad8a1a90ab040c792868f01d600ac0f294390262))) (q (ReplayFast.packedGroup 6 0x52bc97a839a827315d479f84e300d6017c0c68f3105e610c42bc8f25276621548d2868902720312344c81706060bf41828f351e5e3d0c0f280891f490bce1e68f3700720f5479d84e3102e01d48fb87430e823d047a1830505e515d621a856b1e6e4d9422080391e763d04798874323ed01c62ba981f06663cc4c1f80a71e660d1c1a4833f1e4a604c03893d68aeb055cc0441398aea15fc053818d1e623ccc09b814f27660d1c0a2413784f63cac3f98869014e1a2479a81371e4a0d1c48f813903be3ca209bc7eb0d123cd413d8f2b0fe621a48ba80b71bc6079409c833306920cfc09b855b0abe5ff209cc0c7016a04e413c909523423cbc9d8950b1e511a2613d8f2b018e0d0c84a867db0323cba2bad8170a0f00dc239c0c700e91096175983f014e06348d291a923be0dfc0a793b3066605121edc4e9307e15d21bdcf3700724a3c8fb8f3b0fe621a42bf82eb307e4d942bc834d1e6a4a3c188434d9e4a079490742f38fea23143f5888f099210dc79b93bb007247dc1e391db08e21cec4ee8f4284d718dc33341979e823cc479981971e520a341448edf1e5600dc2298f3f0dd6058c97941b783be081a0cbc0e7307e1d4426d81b705e63cbc3f5884f04d63cb4182819685e752e476f80750072112479b426b814e45a490a83332492243c79241b7a9723b7c073875109b606341809729246e01b47928f3908a63cfc9d9855f23be48744b38f3b24f61bb433591eb3075065e0c6806b0d02260413f87391e5e3cac36b938a827715e40a3413980be4254a7a8f2f1e560224179803722e504d638082e4825710f42198f3708763b7c03680a7031a3cb409d812b1e863cc414b93030fd645a43e78f35026a3ca4b948f2f242a0ccc19b92491e4904d6c1f80a7031a077c907857925e104ae0958f3b011601b4796813b1dbe10cc79b843d09ae13a40c684d1026a031406393b1052e141c79481df03ba076c79a8f251e4e0d14bed41359e823cb433884d101163b7c0c680b50e2e3cd47988297307e4c0c28387eb03ca45a4792826906665f72095cf2d08663cdc21e812b1e863cc47a08edf307e4c0c3f98869233d04ae1ea806d027610cc79b8edf09ae029c0c68de302563cc498187eb109e45a409a92090906560ca1886d70dda3cbc114918f242a0aa4335833306ea60c429687a12aee434c19541359dbe10cc79b8f3126061fac8b4830706023cd4797918f242a19ac19b91831e4904ae1ea806d086610f426b829300b60c14348802f241260c411c82372e8255da081cf291dbe040c798806b02563cb2081cf291dbe3cc408184c7031a03140958f2d0f9e222476f810302ae4792095d4cb0dd5040e18283071e5a532c79a40a79bc600ac0538f39026a3c9c08281070206131c26984cf1e863cec2e886e90915040e0818f250d1e03ac011818d027209ac1a68f43036e139c062812b1e7a4ec40728f291e623b7c0ab94e0825709ac1a68f43036e065c09c812b1e5a029c79c81031e4a1a3c075837b1e52077497c81e711423b7ca33946086f7029c79c834d1e8652e476f81031e4a1a3c030813904d6065c0db835b23d10d3613580a71e7204ac7968677032e04e40818f250d1e079c0ee867d1e5109ae09c812b1e5a029c79c81031e4a1a3c1a683db06f63d0c33b826b1e6a0bfc7988f2f21be463c79e884d114e4f3cbe98f3b21723cda1bdc13902563cb40818f250d1e03ac18383011e6a3cbc0f28337243d0d3609c812b1e5a04d479381031e4a1a3c07585d11e76022c1ed834d1e860c1c79a81e524150d361ed81351e4e174479d85bb027204ac79680a71e72040c792868f0cee09ac2398f350db20bfc797413987b6029c79c81031e4a04ac7968023027207740f28f291e6a52e43e78edf1e860e9c9838f3d295e3cc209cc12b1e5a029c79c81391e6a0d3417f83071e623cbc7a18089045259721a6c34d036e0dec7a1434d82063c940958f2d069a04b409c8f35014e3ce4030868f232a4694212812b1e5a04d479381031e4a0184347802929763cbc9c282c322823cc2212c67323be0e6ec258f40869b04e479a839b235504e60538f3902063c940958f2d00c21a3c19b834d07363d0c0db9195234a46a434486731e82540c09c84251e551a26347812b22fe3cb2212c28b1dbd0e6e0958f2d014e3ce4347867722fe0dee0538f3902563cb433b8711026a3c9c01580890116220c7978f3b09be174424586ef2aa90d360958f2d026a3c9c0538f390056030c1a6808901163cbc79d83010ba2122c7a186ef0cee5554441434d82563cb40818f2500c21a3c8ca91a9069a3d0c18092151e5d0d360538f390d1e19dc134412b82560bf479783051e8602243478f31307e040c792806106063cd40f2880d115e0dec47b88351016222c8ca881b018603ac0c6834d1e520e6c450893728c20a0476f439b83ca156c3018605040e04b41cd437b826a3c9c0538f390b7617444a68f3a869b04ac17e8f2f01121a3c798983f02063c9403083031e6a079440688af060a3d0c06181351e4e029c79c834d0ab6157c79f86190d26432c79d85bb12990d36a5c8edf02563cc4c1f81031e4a0c0c79a81e505fa3cbc0448305018604d4793868f01d6063445093b30c3206c4b3f412b826a3c9c083810502063c9434780eb0052378c0cb812b069a3d0c34481b704f2) (q (ReplayFast.packedGroup 6 0x4e7c79782eb307e0dec3f9886930063ccc1448f2a82f705ec1ad8f3d0276079c79c806d1e6209dc79682eb00f63b7c053818d029a051c199814f06f61fac8b4921504ca09a479780070cd64d9493e80c51e763cdc18085751e850dee03d8edf10aa3cc20bdc1e71e7210b40bd8f3506b63cf409d81e71e7201b403d8edf1e6209dc796983f031a1c6c2b592b71e7e4ecc7a1871723be3d0421b837a8e37079c26ec5791e7105ee21281e71e7207940bd442586b63cf409d81e71e7201b479882771e5a0bac03d8edf307e063438d8f2f084a3cdc01c83db23da1fcc04588691e761374062830124323d0a212c71b1e5e04ec0f38f3900da3cc413b8f2d05d601ec76f983f00be0634212919501163cec26e80c506023d0c402866b25bd20160f38f3904ee3cb421b88830ce23d0238dc13b1e6209dc79682eb00f63b7cc1f805f01124654212c07b1dbe3cc413b8f2d06b63cf48d283db1e6e079c79c843508490f6e01c980686b704ec0f38f3900da3cc413b8f2d05d601ec76f983f00be063426b83db018a0c0479780890e3646548d2835a8e370f6c0f38f3900da135c0c680c5060e3cd41808f2f04ee3cb40f181df0e363c9c794921522ae5faa1edcf4303ce3ce479882771e5a01ec76f983f087a10ec2128f4110ca467a179c0a7031a053c0a283411e6504ee0f38f3900da3cc413b8f2d05d601ec76f983f031a131c09d82f3069a4ecc79a939f1e5e201479e83db1e8610cc79b803900e610f43f58f4122d219c48c748059e6209dc79682eb307e01ec76f813b05e60d3479a81e71e7201b426692b71e850f6e79882771e5a0bacc1f807b1dbe04ec179834d1e6a079c79c806d256d0bce0f38f390ad660dc03d8edf0156079c79c8f3104ee3cb42648f3b07b64d9209dc1e71e72029c0c682f302750d6e98184331e6d0bce0f38f39014e063409f85790299079e053818d05e602ac1ad81e70ab6051c09f814c85e709dc79682f31e7a065c79882eb00f63b7cc1f87de8dd70ccc053818d029e04a4c0d42bd82f2051a0cbc677032d079e1ad806903ce133c3758f3a83cf0bcc79e8f3104ee3cb4175983f03ce0af40cbc673032e3d0a375c2f31e7a06348c282f31e7a3cc413b8f2d05d601ec76f983f12ba3d0c0cb83010ce63cbc8c7884d22d2229c3f5842100124c021adcf3104ee3cb4175807b1dbe60fc7928f3306b619ac3758f430fbe473c79d8103100a5f7c19b96fb109245a486b87eb28720014980480585e63cf430d855b219a1a4c2e481d48dd701ec76f8f3104ee3cb4175983f12b90d6e7928f3104ee3cb4175807b1dbe60fc02f835b1e8619dc26982bd110645248bf88f7000e04b4a64435b9e4a0bcc79e8f3104ee3cb4175807b1dbe60fc0c681970d4219cc7a691cf1e76040c1ad8f2f231e45a43f591df26064ecc2238f3686b75ca493d86ed004e442487442f3882e3cc413b8f2d05d601ec76f983f031a52bc17984cb1e861f7c33586731e821bac7978301018a01a4792835b0e5e022c79d86d324f51cbe02f88f7232a47b48f487eb2352001c8ef812d04c91bae13b8f2d00f63b7c79894af1e861bac13b8f2d04520224265807b1dbe3cc4175983f00be029c0c6872f11ee46548f487eb2352156c8ef8265029e0cdc0a38f248e5f132c03d8edf1e6209dc79682eb307e029c0c681e51e4a1c6c132884d22d21fac98091df0012053c0a3855b25c51c6e0f28f2506665fa213bc71b060a3d0c798872f1e7a0c0c79a807b1dbe029c0c697e31e7204e4335842d04ee053479281e511191f6e01b82c524091cbe38d82fd1e5e0c147a18f31307e01ec76f97e11e821cfcbf38f2b25d21a3c36b86d910ca3cec8d291eb10cd1c6e38d8f3d00d606348cb471b80d63cc40c697e11e8203142718f3925ea544a374c2c306191a3e17498028aeb13a4be391f7078e601c38987eb111e11c21a9d81d1e510a8601b920082f715e479240a985de465203dcf312fe205ec7a1806700f63cf4072818d0152135c0628f2b06a65f647a0873f05ce60fca5c8f290ce2089413390e123520b144328f2f12a20bfc79a417bafb2019c03d8f3d01ca063405484d7018a60fc053830506020c1c7968f2f1e6a5fc4795829128e221441508333066e3c940bd8144815301ec79e80e529723ca4033818d1e7202a42ba8f4309b603141828301060e3cb47978f35231e46a4432950b2fad15d679c807b1e7a5f647a0873f2fe2112cbff40a981ca5f647a08067031a19cc3378f2d1e860c148d7407b86a65f647a08743014e06340548f250aea1a2479c868f10d6231489f8579029a01ec0a3468fa9723ca405389511e6a3ccc0bd91ac8d130bac2658673227e22fc8c991a9255502a6175983f2fb23d04a5c8f2903ba02a479c84cb2c8102a634497f5015252e479481dd2fb23d043a1983f00ce020421c868f099a13247a18f3b256e1cbc79a949111851a3e1758063217902a6a5c8f2903ba0bac031983f2fb23d0404580a9001e3cec1ea84dd08863cfc0ac913f117e5bb48d4855b24f2099a344d4b91e520774bec8f41031a18143038f3f0d12022c04380a91e763c9c26f85d10c06156c2b594cf1e711a26a5c8f2903ba5fc4a5c8f290c0e3cfcc1f97d91e823cac112926d099619cca2e4575a9723ca4053860723ad0e6e265926885e73ce479684e71e86) (ReplayFast.packedGroup 6 0x44ec195494d990624ce1c78d149257048c2a796149243132c97c491f82be4a5a487c15f251122be0ae89fa914315b4775488d8c024ca2445c4032e5922260468f451f620b4c7e8486789964c9a42ac71f2a3d212e071941c909303bc408481fb00e132ca43481d83a6013c0e8481780aa01440ea480ba616259a402c29f2ca11f8e38394968fbf1f14ad147a7a30217023cec0830d820a62397c6ff29451c8ebe084d30fc51c8601f80cb274a069238dc7072f9d1c5e1c188568dd7292c33246b589da1d12327c8fb10de507c327469d8e3e1f42349d71f2baa292ca0696648d0f1e743de467d8e0e1d722bac7230e41150e1f3864c8a0f18d435a921689bb1ecc0b28827128d13063b08542895310b4a32447398022fcc2768bbe86b753c41ad85910b2634fa212c4d5229d108ebb78d5486ff137c9e4407180e23d8c7aa82c51eb90d6ea78835b1ae90dee27f90c886b753c42c78d4886970d2c5b28b470b022d521a9c1f32d310d3678e834d1ef2058477e434d82b60554776434b86965b3459e434b8b1a53621a4cb2b165e163459c434585de48321a0c08505d20b248bc433f8d46189c49542f388d24cfc9fe427798f21a9c63f420f8802581a0f3c8130229065e67d838f18cd0636a7385bf07c2119cae4417b8bca154c22392e0827f1c1c1ec413b8722308209cd5ed032904de37f870d003104c638684c082571c2c12b906082070c1c9e540a980ce113cb5c407b81ae02a2038c07120820b3480f407185a60b2480d400f80a65bc2006c00d1e620bb479a82ef2355003609b813b018e01ec76f800d001e3ce403893b10952040c796856b069a5f7c7994071801a01ec09d80e91e52003c79c812b302e04dc792807b1dbe055c798813b018e477433e87f310d23cc4038800d001e3ce409d80c7212a428c3428f43233e3d02038c00d066601c4796813109d2003c79c80ab026e3c9409d80c700f63b7c07484a922b615ac9d94131826e3c9409d807b1dbe4ec479489331e6101c609d807b1dbe040c9d880711e51040e0078f3900f63b7c2668f430d2204e2007c1371e4a04ec03d84cb09a64ec40818f42801b003403d8edf026e3c940078f3302ae3f3a007c00d026e3c9403d8edf06f61fc4007883b1e52029e0ee8f48801f0edc799400d9e6204ec063807b1dbe017c09b8f251e6a07940079195235223dc3f5800d1e5a0cdc1bf400d801a04dc7928f3503ca01ec76f805f0276031c00788f70fd604c479b813f006200dc795822d027602d4058807b1dbe029c13c866b005e5bc41e68f3b239e3ce209fc1371e4a3cd40f2807b1dbe017c09d80c7001e23dc3f5820e826301ec76f8039027d003e0068f35026e3c9409d80b1014e02240458003001e3cbc79d81311e5608bc7d58f37027e1fac8b4812f2fce3cb209fc13b018e01ec76f80a7031a0f6c03993b106a504c609b8f251e6a079409d80c700f63b7c12081311e524ec40bd8f2d066e0d3409f8293089a3cda0bdc13b1e6a04c479493b100f63b7c00180c71e660a0c9488f40826301ec76f8003026e3c940ab92f2801b04dc7928f3503ca04ec06380b100f63b7c053833302f63cb40cb8089011600347978f3b046a079c79b8fab1e5609dc9d88f2902ae04c213bc0a701123cbc11a808b1e7604ec0588fab1e56021c793800d00060ccc09b8f2503ca031c03d8edf09d203a409893b3041e1fac8ba94390ab609a630c8692841f01ec76f8473027504c6098915923b9079e7988197001a0ccc09b8f25027601ec76f81e72762471479441e78276031c79981e70fe621a4141868683cf01ec1ed8ede832f04dc79281e50276031c03d8edf00be23dc3f5883503ce065c1ed8f3683cf04dc79281e5027601ec76f93b11e923ca20cbc1371e4a079403d8edf0276031c05880a71bc63ccc19f8349032e60147954197845a4e3a0bdc1371e4a3cd40f2813b018e01ec76f869d066604dc7928f3503ca04ec063807b1dbe4ecc0ab8f2927623cc409f8f37086a3ce43978003001e4b64980413f80720f6c8f687eb001e45a41324137827e137479881371e5a0bac09f855b02f61fac44e916903ce065c13380170841079e09f855b02f61fac44e8f31026e3cb4175807b027645a40538f3d01d2132c20e801704ca0ccc9248f3282f701ec76f813b018e029c0c6817b23f205120bdc07b1dbe04fc09d80c70162029c6f187a90ae6141c03a91df1e5600e417990d3271e3cda09bc0a7031a04dcc008144826f04fc26e814f0276031c03d8edf24ae04fc0a78f310ab604ec063807b1dbe029c44e8f33123e05fc13d80e912ce3cfc7958f3b23ba04dc33584232a1e134c79b8f4323d660443768f2e827f029c0c6814d302a05ec79c80a7031a051c09d807b027e065c10780e8827f3cc4175807b1dbe05ec79c80a7031a05340a3813f0276031c3ef417b814e06340a387a7014e06340a68147027e053c199813b018e02dc03d8edf1bc605ec9d88f29033e3cc41a3834506960d047968f352d260bac0ef866b2ff105ee03d84e9014e06340a3813b21ce03a209dc1e71e72138c212835b1e7a079c79c806d04ee3cb4798807b1dbe06340bd8f2503ca3cd49cf92b71e5e3d0c3a0813b0dd6472a09dc1e71e7201ec76f8f3104ee3cb4212817b1e4a079479a813b031a01b495b8f430e2e3d041ad8f3d0e82)))) (q (q (ReplayFast.packedGroup 6 0x4adc3bd86f89087176c0718067109611fc2e992b70ef6149c29a872f0de21c04421964303024ed28d5d0d918a9468601a80d102ba01ca8cbc08905d24652374d081204241ec83786e9206d460e95880392efd456e38586c522b64da4a06517f87ce564c2a1517d8ef21df434b5173ae8e1dec9a4506da0da45028b8c58d27d545b639692fe903f0f1440f516b89c2120a773c1591dcd456e3308a4b04b619a28abc43d2f55453e85d96e10af945361278255005d45262929370a2870424941503f8b2240fa896cdaf0b1e359a88ec6370d965d2a88dc05d28f5444e3ab84570eb14426080982c824333e41c78c648237046c090802e8407076c1014f2b8c7a3caa1b8cee306e122be0ed88aea1e31c0cad1412f85ee04ba873c0d92a09438e3c395d0a1c30334a8850df8b5a5782640c0bf19010a8e0f182a2a17b133ca4d50a9891e60a279cc5b11e713d1e3868f469097019c42550a389964ac283bc691304d0af60f482bc9727178c5c945058e0a1412833c3632e89410631e9742a03f18dcaf2501b846651f27ead75b2ea13f460199608843b16d410e4f9f89aa3e7a7d9c6d32da5044637d81109eb71c1c1724f3f8dfa4b2a79dc1ef22850c3e06b830e9e6b019cb934325864a5b52787c5e3223932061d3968698ff034c9874c7982aa3c3a564c5df159131ae7d9829686a717441a94c6180aa44b2101c0cb040531560f09580988f0b24ae046e9844a515c8d48865109a229c33b82f909a6090412f839b20ce311c7b5841f079641dc25586e8988f0894a2b82f91e62413a374d04f051e036c3a086e92e1930e61c180b3016a5bcc7ad80f92fa1304e2e890d095ff0c04376933693d3048c08e9282910b0f9c2c693568f6f179408f85b1269d170631396a70d46555c2a143719dca006213bcf3518722214640879704ee2bfc2db936284ef1704635837118fe13b463c860911e223544428c8104ee31543db89e90d42521460985af220a145462349e98b8231ac1b88c7f09da31e430488f30fca23c446a888519021e5c13b8c550d6a1c44a8f87d11826441428d89e918c11ede2e08c6b06e231fc2768c790c1223cc3f288f111aa21ec4428c810f2e09dc62a87b7225e1a8460986b5220a1c443b48f378fa20e5c8914c79910a32043cb827718aa1704635857f0b124d8c57f49e9910a32044f485fb18f13cd64428c810f06179c80d4c738efe173c8724c098b0e5cca26ec12d09b922162e08c6b04ee31542c38371297a251c47a8c7f14ee311c3c385e51fa21f1a13bc5c118d609dc4428c47181232042c98c72981309dc2bf93ae910b09dc2e08c6b0b1a163c79b427786e230248908c81110a3cfc13b4885a242320460485c10bf2318479a85c118d61c3405083d9110a311a793c2150781302661c8c092242320263cd71b042a4f4a604c5c118d60dc463f84ed21e217041b88f351e761eca3f1c7030d8a5d323dad7351e4e19f235cc79728310dce8de94bc86e317046358f350e0e1ae462a837306e20efc1dd81fb04222bfc30588f112822354a5e8c8106ce3f54609965518c10dc61b88c610b823cd43838fd519021f8c62386b918aa29dc63543718d7231541b985c11e6a1c1c63583710c12182c27481fb0cfa0f046048c810f6a5062604c5c118d629dc1ec8c4686e31ae462a851b0b8231ac1b988f1128223541d28c13220a2bfc10883c121320dc464046b98b8231ac88a8c810d7216342c98c0898e7449457f46b98b823cd44f4904118e6407c88a8c810e0e1a8435c8c79284e189c49f88fb26f2193412083e105ca028461c95b110be311a820c5c11e6a27a4362901fae6a19f4286888c9e6f3cdc640501b8b82431c79a4a778a2a1e342c687b112f224fc49e89471192234447a97a721d6159453b8609008607740a8811301b2204c9274fd18b8231ac30484ed1e6a1c3461c4fcf88ca49f42314f3f9e7e31fa1b9c5c118d6161c2c48c8106e62bfa79cc1210812155279bc5ab15fd309e38680a105c917062e08be919012e1e18e91228d271b343494a35a1521eb22e0c5eb18c217c462a851b0f1a3cdc51a8f3b0f5e24fc47085c103423f3c62385dd0bea27a410c83bf03a60264b8d4a359f9e311c3c385dd0f8e17ac63085f118aa146c5c38391184e28d410c81a10b82238c4a0909d1e722bfa7e7c5eb18c217c462a878d0b061ec449f88c911c250d27d8c70d07b13d8e9db87ae9eab17848894f4d8a2e530a7a4c10b2d5d3cee63f82770d523cea7a3c4031e8b1b34a95488b8d9a222a7a1c2752ae13d06ab382e49e7f1aa4aa78c729e7b1e14a404f3b825631ca79cc7c50b6a188c5c3850b09b227a41c88c2725720efa375c2510dd53cde284922304321c1c5c383bf07460e446134f35970e0e4400c8c269e671c2cabf4f3185a603348b84f2f8bf60312796c5fb0bfa0312795c72d25fe1be438089b89e53176c0d996429e4f136c1dd83c101ce040a792c5e30aa122264448f451e8d0f5ebd183d69e3b15f407b95f89e271b2ca424efda0263f0c0ab8f169ddb0c0c13c4eeb8c4e150a0cad70d03293b8e37f90b29dbf0d941d293d89bc70e3c5d9421b84360f02135c6fd04d535563e783ba9a931b5430289f115b934fe18e8934978f132c2794b3d807e0fb4a1280909657043c5e3472380ca1c8a567c587297927ee2b693d09303) (q (ReplayFast.packedGroup 6 0x19d436686c1048227b44f08fed13c9151e47c854700d601a4033855d06c655c414b828f073a1b343608241071e28ca2aec55d00d6019c2b08a5513fe1d8c14b828f0cea1b343608241143228347f68a108ec701ac033836d12c6043c48182930cfa090412b8a190ec62832481c6a10d9a1b4c3608289071e283450c8a1113ee4fa47d08a148ac301b4033845d08c60f8436686c1141a506c508455d8aba0d8c4c7455d80d6019c00d8025052e0a3c366825c8a8f23e403680670a8e118c366806700da118c350845d07c21e3c488893f0ac2157420085e71206309c386824105121f1c5049199269a5674530490380d6019c00d802504ba0a3c1b68393133a16444ad455d8ac2019c03684630d82240c350845d07c21e3c4888945120e24fc47d831700d6006c012962d0bca157412e89a3051e0db44be92e9258915763c387c70e02265c55c8ab1156a52b4315871325d219e42ae8a7a932f44c44d7456180ce01b423186c112061a8422e83e10f1e24444a28907127e23ec18b89972c5a1e1c2f289ab0ac244c43e38701135f522455f45618f0e01a455c8ab125d21f1c53d870114be2ad4a56862b0e2619e42b09000935726ac4d1c393283626ba4cbc06700da118c36089030d4211741f0878f122224fc47d899713560e4ca4489ae932f01b40358c270262503c120828924f62b0c83790370cee42022a3c8f90f1e244449f886f00da01ac03380270046006c0128a551532151c22f8293052e1054120825d06da4ea405081310bce0e3cab281d528d606cc8ed955a8a8f1e3c488893f0afe295448189450fca245447d86a10d8211342a38a6114da29941c98ad50c4e2674a0d8241184e28fc90b8a6927d2288a2a3c78f122224fc36086a1120625143f288fb00d6019c00d80250a8e265c804825d051e0db44d189ab872626aa4d1c78f072626dc4d7895b226e0e3c4d18fa121ea26ca4cbca511492291456a83930482265c1c78a1f1f424fa452645478d821a8448a88c90f1e56c455c8ab10a8e0904144838f0ac628ca2a3c48d00d6019c011801b051e0db44be8125021e44dcade838f0a8e2a3c3b28a2f242e3ca49f48ab49533295447c878f122224fc437806b00ce1b3414982970482095c1b6956507262674087895a94ab16c4936491180da019c3d787b10d4256b247cc06d00d6019c4f98a3b06da261c9478abd12062a745698241292a0a4c35086c1158e189c47c845d0afe49b4538810f22fe402452a48f9957a019c03582930d822b1c35089f307c2522447c891125221004a588a55017a009c9f48acd090a50449f2846915314a46013801b184e1052947c9f300d6019c366829304ae26ee1c989ba953b28ec1b18a1d06da01b40358067004e008c00d80250c92240c56988750d822a74231845f052649b47ec8415014204c4a0785e72cb21bb4609490380da019c012891d0da64a3c33e8fd890eb2b1c3c989f3062e261c9488ad522a2240c28988752aca042c0878a7124da0daa51dc9f3071e158c51d4f4da6ce006252cc78726e525c652c89710b0625b23a9ca710ea6539c54485f915311d4eb8090ea89df1c143818f4d0ea658a2179c4ef09fe29542748acd0f3e01b4035806900ce1a6c23094a707c20bcc54452f18bae4d52519ca2f236a28ca974c59f29314b8e8b487eb26014b7e265841c9ec71a9c7b152d98b760692969c70b07b10bce2f582f315314b2e88d80baa58b162c53d52c180da019cad04f638f161c4c7b14ac395864f0455852ab87c247c2948c6a90d462b1a947c06b00ce5b12943c6c108c149e6036806b00ce118c14984ff04ae58a2937c0a500e545668ac8c549e9b01b403384630d8a58b24bac5e10bd63d344ba526d8b3e16b405d4a598b22162c52c52698b6e169c2d980ba9fdb1a9c7f648ed8c4e23b2931c7130e89495e203901ea4a3189c351864ca49f0854b235237856e0e32914c0572b650e163c083852af9280e3c6878f1405489eb8d83ba84370db410d4195a70e0652911c709081a178ca684107820e590a90fc5e50ab1485e38991c5a38a1d12907c7872d16152c630488d911a5c6ca8d5111a2222f4c2c18bc4a0bb1cf43a1905c815f13340574f5fa41e3da406d8f5ea41f0334067904ca4170e3c5d24399839e00640dc4011af5e00441cc52058b9a137cb704719899a0bbc3a08718861f1334187520188d22b028fcc5ad23ef17742ac4555a12e155a1a5c35b0695046e08d8554a3d314fc02183f08a6b1e0429a8533005d47968408741209d450e3bd914286f71c341bd509b83ba4a5a823c0890116411a802c4cd0e8213d27e2c1ed0c453e1e31587131f0d0c561d79383062a1f42260c8c909813e863c587132b163e747f68f63128a21443f280db0e893e763c58fc485e3426c6d78d850b02359a152c22905e20a92784cf0903b607847d04f09a00a3e72778d73b1e12077477851dd8e02191415886f29297056c4a551db856645128ebc5832c311f6627087d8a39f14d40845165810e45928e5c2eb01a600047f5495d81922572367c6cf2771471624786daa37b1e1c96051b187460e1a8d7d551263a5942492c3e7124946b60268414a11f0d447764f15899a5502421cf15001911fe0d0806701c6210c2ed847f03d65c6282cd08f0e7e41625fbc55f2061212e5fe8c010d462fda23fc47f0ba6) (ReplayFast.packedGroup 6 0x565c1d793d106c106c60d891ce9dc7139c4e94c618106047c2d8975c97af06840d98b9d1b211cde39b8ad58e6a0312569c11d005d2b3608e8554958f308c1c88b82864b0c94b6f4ac38f8a15424f6c52f13d92afe8f2907a957b0db49be4ab982a2455255ac71d0ead2ac61f0859d8b3a4522556c0a10bce074a30ac5e70c292a761d18a99a1960efa547c8750eb92a2e09f87870bca3d32544c8c705bd29ee99287d094e3178c8634a6d8a3644aa534c81f0aa527ce3cf89f30f012996033835694c347f41714a5f83d2052a52ac3a30bca086410a820b14aa06ec872838b0ef222c43e84a55a696154c3bb8a2294a3085410590cb116206cc1c543158f460c52526c5ff0189292e1d182db28de06f41c54a499492292c248848f1ec9292e83184951ecd29267b4907509264192522c2e9204d28fe0ab81dd254128ee2fb81b89467026c2fa89af236d01b603681d492bf58e43e842098bea17dc1d3895e8337067c0cd8209029907c60f8963e945f17dcb8a899c911b17fc4464a2787460efc4de8a27041629fc4ce87d0944f0e8c1df89bd04162674b3f84d92a85288e1d1960e8fcf517c3f38ace943f17843a3401b8036483a2aac01b0aa922c600d88b0943b006ca994a198036489a29ac01b0a69285600d91428237006c08d4a1180363182506c01b2299282600d915a9407006c79749e9803627a24ffc01b2f1527de00d8f2c8f6b006c3da492b803624aa1bfc01b06fd27ce00d928293db006c9904575803615d2446c01b1119279600d9184801f006c00749e180364e3a4ecc01b1f55040e00d810293a7006cb0f49cd80365b624e4c01b1495270e00d9546937f006c7e049bb80362f5a4dbc01b2e5126ce00d965a935f006cb8d4221803608824d5c01b1fe5268e00d8aac933b006c994469380361a4a4cbc01b1f75263e00d9530930f006cab0497d80365bc24bac01b284525c600d92b892db006cb5c496380365aea4afc01b2c61257600d8f0e92b7006cb604957803648224a0c01b2c3524c600d963c8823006c208491d80365402488c01b2819240e00d941c91f3006c9cf48c780364c5210bc01b042d221600d91068a1f006c287487580364c1a439c01b256d031600d80c490e3006c84f402f803600ba40fc01b212d1d8e32196788ea70b744744747803656e237ad0c71dc62f4234ec01b0bb61c7c37d93670eda1dbc2fd869d0de25c6c2e882152e12493c0e9972b0eb1151e35485468dd70f9c442875f0ec24ffc3264675ab62549230ec2c123fa0bfc3e84615814257240ea84672be107fe2f38fc682231bd40ff81108ac3006c79392268abb11a41f385172d7e1a849ba857f29ce49644634537805214da2a3d5b125b513beba7904109bb42ec79544b18c7a1cb437c43fb8f3e52ca1d8c01b03664f94240963c87332a2ca9642f985ba1e02179c5d71fae0b7600d924684c30ec439987d083ff190c7e640bd8bb2497205dc9310d6902e638087c68163006c375406dac76075a035c3fb1e4901a607b814680cf5b440a3401b803649a488f405d8072207a013c2f912b900961e283ec8047162c26e401b8aba006c03580672ec5006e2ae806b00ce0a5c2ae806b00ce0a4c1b182410036261c50e8023004a29c4965806d0aba019c03582930482008c2308987004a29c42038abd0a8e4b0456982f310e90096036855d00ce11841f089f300d60a4c1208539021e559443988cf004a49e44dd40258a7209842c787528047261c4f9854709d215fc52a8a71021e559443988cf11ea008c3048260804716944b08a8880370d8c2ae806700d60a4c2a38025004e151c27f801b0046295409280b12e0e028c16e861d0eda15fc2d28a030f6224fc47d854709fe142400d802314aa0494120855d016201b403597070c3a028c16c87730ede1e1434d805d13c22794bb2937880bb0e3c8d88a32804f29542bf836309d2098430488ef11e223244a087b10ec21e3c4df89632b7a27fa012c06700d60a4c1b184e9017a02e4058806d00d2009c011801b08c20f84012826100ba02ec2be85f922364d34289812509de12c4288841503fe095cb9280a3073207ec30688ef11e223244a0946d216e164c2a089fe89df02f4058947709de1442258c4b10f8d0096036806708c201ac1498027003613fc01284150f0a197c30a402580da019c230806b052600943c384070bba3f6494980b9043217aca3794208abb151c229806900ce21c4350854712ae158422486d30aba19d405e80b9016201b4011801b00ba02ec28895f922364d342fc83710bce42d409281b9253a075233ac7af127a234443b893f11c2232410c85e1077e0e5c2f886750aa2144ca37946d0e8e0e3c4df8b8713a51d1e51389f70b16440a33ac21900d2019c011801b024a25c4777897512d915864f98547017a02c451d86d30d821b341b1828915a62af450e8875292a309c288821928de52c22aec78f0f161b04508454791f201b403385470aba0d8c4df878f122224fc49e88c911c2234433a836d0afe29544af89cd0ac216e448183e108be247435086cd0d8227b44f089e507ce189c4e487631a7e270c7d08277026e43d4be4874713b11d8e28b87629207539c3b1c5f913b119d6036806708ba118c1f086cd0d822784a0d89e48ac31e3c2bf8a550b4a2734aca89d28abb01ac0338297051e))) (q (ReplayFast.packedGroup 6 0x561423490a50e220de436f44178d524f3c833878f0fbe1e1c2f28b8d26be1ec44a388f5082e2d744c190c716610dce5868372882f1e3c3d8894711ea1aa431f891d062e214c20b4b0d83f651ba20bc78f0f6224f44688877127e24548338b8d0d42367c3cf8d6d025a448c19e839704be105c167cf190d321a6c1c387110c4a0b3a48ed0670bca1aa49e78c67161a30d4386979c8c7f1e3c3d8893d11a221dc8338b8d279e2b5418b838f19de04b419e825f123a1e7c31f491d99de105e20b85688c7f419c5c6838f19de1e1c3508a131e321a6c34c91fd0ef6189431f89e9281e4b841f28409123a146cb6d8cf495ab308c6288b87072e1e7c1df89bd0fa25c8c1058ad4a79f0064563538f882e56ba9afcf650d520432654cb0f271e16442c98ca9197621162ee92f8821b4d7c086413986da084409c463190ee04b4891833d044a0bdc13388450fae18c428e87e0a7971e7c29a41ad816606b29e4cdab1b4235646368d730c520c5cad3525b83f21f3c4388303267d159609685650ed23d3e7a791229477475c8338c15148632d24c8cacb265e2aea2f4c5a50bc21e1492d82191eaa17bc2f4850b236e1f1c4b88f3d282e5bcc00e80f926b65c1a42bd199043218d43cf84fb1eaa0efc3e789908ccb086492d85e10f0a3cf433293c90ef2516cb8b8a7b024a0e8c42b8251065519962f08219003a0964205881d0cca1dd42f5971714f60e8c51d53c98bc23cf43c287c70432496c9e48857024a00a407c9417016a0204bd4485784321784b83964301465c3405a829328de0efc3e6827910ae44ea9e4c5e11e7a1e143e3821924b6197cab383bf01460384b8680b708be1f34b49414982923fe429595069afb35e43528d7ca7835e545b44419aa7607d420c53bbac961e029dbc2af047d141e12c85069593087c56451d7a3ae351c2c88b52a767357c5b48a571af12c36607878f09da158c999836d0b262bea584cb0d0b1a164c58453b19b421a946d353a582160cbcae992f09a871c246a153a1981a16346034ccba0ce331c3528ccaa73f16342c18c4ea73b25c40da538f9962162c587538b98ae162c58044fb89f6142c4d785f72e4621c26b4cd690a814df66af85831af14dce636858d18914dc63c6878f19614db63c6878f19694d8e040935789b214429aad06719561aa4654534f880e59c29a6c2eb1fd54d0e20084c4a67f1a64a6d8697086656ea498c64b26851f7e3ef86a112621f7c350867d0fbe13f499f89af23754d2e3c7878b198924c6286867c836b00ac00e89b312620aac0da80c4a67f1c1c350899d0ead0f7e21d83dea65321d41df532389fa1ca43ad53218d4a2d3238dc0b3041607cc38d52cb8c022674a8d47df8d424b2c381937f0fc626bcafa97610fbe4c261df820b1fe54b2e96585090d4228bc3ad43adab3a0eb2517c7cf145d32ce3c58cb2961b2c342c88ca6a59700649659309158d2b96572859317d94c7628b93eea62f108c3529096a62b16a4b09530b9b3a164c5b35097af9a425a984c6a525894c1e14c829729ea0c0c1dd4b8d8bca449497c4b77971a0e441c78b76a5f31e94216859f0a4a3c744cd52f5872609da5d5c02b0a5f14bcafc4ac797562b1a974cced0b162c7a96dc42b0c051e761b6879ca5971c9489e81f90d420e9c7f9875a89531e942544cb38f1a1e3c6594fbb881a3eea5d6c38f07262eb2962d15b170906561b68194a58311a499552b9982a4ade1c78c92832b1794892811f0422075c0ca81d0a2ab45545c45291a9ce318a601c32f2a792e36601839317194a3ea28821b250717fc4d75201821e480288dc10f0b221ec488d893f0c962324a3f4bab871e0e4c5d5527990ea1d6a936c219003149a6646838f181d499e07b980ea4b302fcb05524783ee180a1fec3fd2f41489e13192a50e62120a236c46d28c9488e028805503ad261e4c381d6a42f108c353914ca41f0a641a18292a4130ed43959442a3cb101c2ee85ad0d4219a48f285509f771794350870924465cb408e8fbaa0af16b482b866923cb14a42959142a1db101c04185b124ce18e429490eca39f1794bd24f458e163d128c2c10f0b22446a8bec70b2c5d2e165c28391003230928adc393071e00645d64bb197622e2400c9155872230a28a6d76b1ab2164c5a25149987609dc2348c6297630e4c1c780191761450e12c8251005d446e3d8893f119221bcaa68330958703f4aa246698cca19a43bd8ac2a23302d40618510a20f44642884fbb8d425c2c3c286610ef61dd47dd510381060da414c50f5aa3a0aea85ac6a112222724330509fb0621d5208dc4070b62046a796cce30b0e339208dc6a12e1619843bd863b0235350e206936d2e8d27fe4ff83ba9a833cb4bab8d409683427c6a1858b1681427e2c88583169d425e5ae858d167d41ee1fb896c8bab17543e35075873a46e2832c01d014506b610585db035a5052831c6fb0e3a1d52800c40908ca01242ac4ff389fa143406243ada646354a1d5c3ab075a03127f6c5e50ef627a42a94fc7ae5e154a7e0c7c50ead3eee50885569f573eac579858b187d3eae2c1859115e93e860fc80c49ed307ec1dc4f6789ce547a7b2cf651ae6162c5b14f658b26161c5a94f4d8baa188c2f688709e5f1c448be4f2d8b16160c59f436586ca466250fca1f1e5317dc4384f0f871e44dc67a43618642) (q (ReplayFast.packedGroup 6 0xb2e16590448c631adcb3a46158e12198a2f7c5ef0b06164458d45ef9632162c67145e980ae10522b2c21703a114be3d2842d0a4a167cafc451d8e6a2862283c725074e49e2217c02b085e14ba254c57f0c460d2a1b9c6c12a2e117a133c42d0d8211849b1845a832f0e441c98c28820f27c408386a10fbe065c1b98267020e065c3ef90670d422ec49b4974b1e8e3d1431c83e1080e244490b96db09524db43d8893f127a23244688d691a9e32ac5a28d592caa351a254c1970fbe099c5d88f450d42095c08390671e6642541498439089e5d2c3859713294e07dc458846da506546a133c1070d421f7c0cb826706e717a483391e50cc9099e3538107032e1f7c83386a1258a095c9b4974b1e8a3ccc3ba8407212a485c149844f089608ac18091fd047f0e8c53d422ba0ba4162083c197020e1a8442b410784ce065c283812b0f0a419c35087ab003208acb3a940304a2041c017832b085227b42dc879f08d9041e3e281972a9e041c08280fb2c85041e0cb954f0c6a1e143cf87c50f025a2c083422b832e04ac00c85070c6a1a841fc8373005e450c137822b047e531c78c4373832e0fe41f0812b04ce006420b906716ee1e3caa786a10f565b6c1b9810501f658443e294a9048212a41a585ee895318d42169585095209ec6aa4373832e0fe4aa796db07c204ac1338019082e419c5bb878f0c6a1e141b990190a3a0e4c1c78c030ac917be28e8393071e15968c28ad88a3b006420b906716ee1e3c89a94e721d6313220bc41716f614661c88c1a882f0e4c9054373832e1e143d5834b0a6255da133c1970a0e04ac31a878520ce1a8420391e50bca59d400c8251103e155408e832b0f3e1e02115d0b1298e1a620cbc197157a1f7c1158267032e31c41c78373082e35f46658a852782162ca5e893d10ee23442b244178b4a3d542f7850b12e246da1b9cd0d0d4a3422133c197157a1f7c0cb822b0be20864542837323ae105c28c87b1127e24544c8946f04cd1466833935514762c4a20bd3b318e90dce35083728457065c5cc822a86e70dcc8db422b8fbe105c1158d04882f419c3549269032e46dc55e86a10be20dcc6a0878f27ba18521b9c5e10b5a3fb492d8f54859f09bc9db41978fbe419c0cb82cf1982333c5d88c15071e324cb1b9067182a0e3c6498cc719962c4c2c9837326aa290c1bc8cb486e717945c6936d0f6224fc48a83730a3a32da1b9d36d0f6224fc4708cb521264ff49998467194613a409842cf832e1f7c83386a91976303c1c78c8d2c6e419c3548c0f0d4e33145878ca9059e4d543f3837919610b3e83386a90d4e33145c683731961065e4f8878f0fbe065c16793b12782164c85b893d10ee105c3528db90c5231c49628317071e0f9488d8d0d0a26358c2b485191af915a62f2859f133657fc7e3811d07ee2504506802f055e0e340e082de882f1f7c0cb82cf27824ec485b893d11a221dc2c9878f1b6231c418b84171af204b4328833c882f17e41c987df1b6a36c431590b7127e245446488b310de164c3d58d9127da358c2f292b50b3e266caff8d3502160f84af484692aca126c82a86e1007a0e561749188859f1f7c0cb878f0d521a9c9858b671b3a426449e8877059e35dc0968c71062e105a167c1970fbe08ac68286a90d4e2d9c9859099127e23246ce8c71059e17e46c642cf8d4e1aa42dd93ed1aba167c52a946e84570e3c63841a78e92274a0cbc78f0fbe065c0d3822b26be1ec449f89151322099c5e88395059e2dc45a9862907ca145428d8b4516b2179428ec1b327ca493c26f846712e2587498d42cf8fbe065c3c7822b26be1ec449e81a7127e24544c88267072a0b3c4ca93c8859f1e3c3d8894711ea214c1674519825a105e891833d05ee1ec44a388f5127a2344999860b0ad203640fe8866859f0c5c3c787b1127a21dc49f89150fbe1a846d5879f1ae618a4096912307ca0cf41cb851b04be362416793e517c62574ac1439597a20b0c1ba87df0f1e1ec449e88d1127e245413b8c6d16020e5462b88a52caa318c20b8a771891105e09693e508ce44142b495b70a3a4e22133c7df0f1e1ec449e8877127e245443788fb0cd6099c18b838f20be2c9c6888cf1223618a467483e50a3e146c67b93a52aca092431842678fbe09dc5808c2918ae2e1c1cb83770f3e4fecaf9422b834e1f7c0cb9067171a45341bc878f0fbe08ac1c78ce922362c9a115c7df0f1e1ec449f8277185231243148d3f0a2e17e463141a78fbe065c335878f20ce1a846da8da116d21aac63a90b7121624244868317071e24fc49e882d113a45a44328d091192245443b81a71af204b45eb9123067a0e5c12f82f704ce463c1c4822b1e5e1b720d3cd090b2619ac2ad842d171a357cade947f27da144c3b285192a1e3644a9681a70366119c80686db24324cca0cbc78f0d52105c84b87b1127a21dc0cb86150c7e2d741b98b4c8c7f1aa420b81970f1e425c3d8893d10ee185431f894711ea214c6a98a571ad918fe6338c4514ee314230ac615071e339c5908a5719dd185656a8afa832f1aa40cb8afb071e0de45904197882e065c1bcc3a30c0217fcb9189d2832f1aa43c79097279e065c1bc838f19ce17e47874379885a1e3c3d8893f0d4209dc6228c2306f217e462e4379922a2384464878f22e2145ca73810b1a7e0f8430a8625186a) (ReplayFast.packedGroup 6 0x5bbc5d2858d1fb518c64858019276604ec9ea915509f61ad435b86350e22346214fc1390c1e00643c793b30bb657d414f851997621ebc4a287e527ae13ea14fc5db0c1e57d409c80190f1e4ecc14f863117621ebc4a287e509f713ec1c783932dde456c5d78c4717450a7e9d9878f0272183c00c85db2bea18e4366891117621ebc4a289470fca23d42fc829f09f60e3c1c996ef1e5a260c5d144fb84ee04ec9ea8c4717090a7e3cf826f298e284a09cc7850bc2520409c857f26da1eac3078f550be22e6455e8d5f09f60a7a09cc78522fa4f1c9d9878f0f5a24fc2f582190be214645e588e1119204e4085946f071e0e4c5d393eb174904e610c85e12e0e0744b8681a102722e641c98bb913ae42945da8adb021e4faa5dccbb927de2f0a5e5c5190f1e4f4c2f58393278e2f2a5f2c39327b114669e393d30bd64ecc3c787ad127e238446485e1043209dc5f28b99183e4f547a48518983f0e4460f41398bc204e25f2cb7b16f23d245bf41398be204e25e5cbe5179644dc55e8ae6a7a71bf49e949c98e16272404e82e4a7df3d249f4c38f174d3f6e7ed89832ddd4f766408a2705814f661c78baea7af101c3185291a52231229eacb79072230627a4d6671e924faa9e9c7852c5d04ee09d8b80a2db17d48b685eb28913ebe6068c15180a304413b8faf18154f2e3d092e8a7931e2c3c78cbc92172d3436387031ec25d849ae844b12154f1e36684070b5a19a29dbc1f30189270e3d289c28ceb164433a53b38d42545408353b1813255629d2c713017528d63c68a349f73255c2624535939214d2340c6811f714e7e670846919f14e4e4ab84629f0317bc7c0536d8e061b1493044b1a40a12c29b1c0b32c554d465ad84691671235e2bc845c902f205cb2147318e661cc406247958f2a235a96dc8ef130547962c996e89a331e7cb3687d10d2a07e496d4c919aae13b468c4c89991232148f2935119213ebe3158faea5d34f5430e4d09874e5c8a680c591163d33a66988d1b0b1e2ce23f4c78f063a1fa266fcd0119be34243758ce89f5f1c4c23484ed1f5d151e671854719a92d0e5a192e8a6bf2f3c5ee858117e528563be8a149e571cb431e842b09be3cacaaa53558a2a1604b48535188d254629a7d5891ac1235e46b96549687164c2c38b1a95c33fccaa145ef8bde164c2c38ade8bdf2b842c58bd2853f2f046a286db0bde0a7c5a1513588b6118426a9134a6171a8479f8106a5e735c42c58b60817702ec30852b399024f1a277c6c109dd44be2d7912e8a5b14b4abb4fcfac4e3f3a952cd4917e54a0e20386cd0cd149e604080e8a4d31bdc3788733278d42c691383cf254935461f38d509a1b09e47768d0c9f4735842c78da29eff42c48a387d088fb11f4785c7310de11b963728f7f1e16054c7d14f8590863e123e4c7c91f9a1bc292dc5f71339488636993b8a41711442a843598f460ed413883588fc31f8425d51e5ad3e322a662ccc70d4e3312796cf2d0b06163467651d78b26369a8ded55505061a528c4c3e124a135168eb8d44a30b5bd40e8517f8bc649728b8c1b30bb614cc24085d2a26b0394288512d9ac6359a864c4ff0dfe432288dc6a316e944262118b6ea20b138c22f50e38b3e0fdc2138460a11b108ca0d9096a107113c2268296a0e710ac22d505da25a2dd282cc4e70189415e16f82e50e02611a82ad15d244140a67e887f310d20c4487090289fdb422c7f6904a9fcb18f48714f4580323d127e0cfc113ff27fc1e04fdd89921244238429f853e3e727a5c5e30985009e80c905502b63f747a580271fc941567b5906f004e420280cd03702b63f0a806d00d0ce219cc839500da06219bc81d500585ba1bca20cc41907793fb636c90909e8b2ca41c88aea9e6300d4019800c9e5f0a5c78cceed0775081e06882069e2b08944ae97849e1f1c248de422b8456424482d8741211912ce25991bc9b73039c2884db5a8c659526c4d073207619cc8414d6d8d46189c8bf4d698bb63cf26afc6cd080e415a209c41302464bc2482c9050f5d355647d891522625934adb4d4f8a4e333c1e785d29a8f4c6caf983c709a25132693c40125e1347e1c782769a1b0c143e84d05980e30343758c0499ef096c2aa46338e161a4a291c5230c6533be31a93ca99b7336c67793fd19e918ce99795b726360bd43194a67a73e30fc2c38c428fc34d9422e464d8c52193453387e0999f149cae24cbb8bba5e9265bcaf30b1a2be265ac7112cf532c61cb967a9953048c08e89c892fb40244be81309927310c33a8c32989b04ac12b870b05c242543668290988f1c4c35a4a4d8c022932428c38f10a1311684a828e980702640624bd79fe61d725c9c0d915712dc60a593871ff2501a5a6c6c72ce12d065988d1f2caa349a587c0c310e9212606488488dd7163437546f58bce1bd256ac0db20092b0e0648c468ccb0364332492181a22482208c3fd0821290e362934e9477152c56149ed8bb64d4231cc02b2db50ff631c83fc932b0d3c88449918a522e4a495c549125525761758f3092a70d9c1dd491d89925eda485c6c72b21219e02f9392868303341a040a9809a02a23edc2e90fb5215e1778f14909300fc4a948118072202a3f3c03725e51f7e0b088488e4b035cb6446df81ae576236dcb412e091a6606f973e8ccb132c959465189be5db231fc1611021)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44aa07ac0970f6624fc48a88fb02520f644e3870104ee18a49f99131048228d461d8c0501ea0e8c52582df05361b747ce87112cf630da07ac78f07c2011412083d90e020b0c3df85e50f0e24f443b893f18320c7469f85130792155c08f8af116f20efc1cb87e9067203d441f4b79821607ec0e3802305be4f2c6174a35812e1ecc49f88fb02520f644e3870104ee44c41f093f304822384630885f2c9e287c51a8b790746292ca3782df03f63c6c6d88f6096f31ecc49f88fb226218a44a388f5127a21dc4a287e5122a2de47da91c516f61c446928af9189e31a46588b8696f31ecc4a388f5127a21dc6368b0118ae30a45ca8b86946b30546928c0c943f46dc2d683a7143d271e09487b3128e23d44e382951866214c9ea429597320a524e3c12907b2025c324870f032a1ecc4a388f5138e2de41d183b117ca214c6068c5b1366313c096851b14692de604b87b3128e23d44e38b7917b6260c5c04bdb812e1ecc4e3894711ea2de41c88b7b930630825bccb8918da0e444298c28938f2e6409482958b5a3d542f585f70a160b3a094c7b3128e23d449e8877127e2dec682878f1926214c04b87b3127e25143f2893d10ee2de45bd8d050f1e324c623894711ea260c60c8c2d17b60c744e589c70f1e0b0c94785ff15e24dec1df8bfb072e26bc27487e90672031c3a2829502520bac8364bfb877e26bc04c927896f7086455e91b728de0e5c5bd8c0518322bc45c38d4e96f756c46038c1b15e62e1c2f88c3e96f3025c3d9894711ea24fc5bc86eb1a0a311c1c8878f19262dec4298c1897b729dc6174b7bab6218445868c1a96f32dec5bc8391173230625bdc2190f6624fcad88b7b072251bc60d4ba9871e2c5a551cb43171a2c8a433c38f19091d6e630875a82cf330418b8aab0bca18a49df864d2d9e0f9402283e30b3e090c6b9832f025a008c28f816701a2219a38dc1b30bb60e6438d838b249e3c6c1bf4a1389da164c30449b38bca149442f859f1f8e0fdc485c9b3131d1d6e2bf85e52c9214942a892f907c22f6a1d8c5e503660ec4091922925e11c9eb2492f915f91c6e0d985db0e3519d633a8c328e370e24194968e8a1b474ca7b81d0859f242c50981b8857f08bc30e40978c9228bc04b86d326460afc4d787cf1f650afe99183d90e361e1c2f29367027e289c89e89bd077e4b2c394967f03f632cc3ad852709d205ec0e381bb02460b3c320802d0aa20afc12e857f00e24cc45d48b80812f025c1aec7070da64c8c33e97610a1a26bc9844097945e289c32492210da64c8c5fd8397074e0ea44d78ff3042a02047d9872701d21c443e5809716ee0d742bf846528d210521aec78f0f5a24fc49e88fb122a21dc55183932cc24f6412f835d27e52a8e3758aa304ed2fee3d58a2713e20eec4de83bf2596082c1a585b9029642145bb905b1ffe0cdc81e89b904f60a0482590250fb63c8a5f6c6ff0e625e625efcc210b1a306a4d9c2b713652f4e396863d1a312e5e35286a917f6579a536cbed172e2f4c5368bde988b0db404182e10f3a3112517ca2f2b3d2bb62c98aec9e731becae6413d8f0e1494871813d0f4a434c79c802e9fcb1fb403b454587ce15124e6c63d13993d0e35093b9020d14be297914c8bdf17bc662c3932c912ad68338cc48a5f15fc7b28525246614bc0808fe48d771bec35d8ab494cb40fc2c9867486b30e943d18f432a3e0d8c399827106b229927a1c36304ea3d0cb35980e843f087c1b680830b6a106226ec3fb2e9e41042f583a309b9456e1f3953ca1db2e1c6144a8992062a22558cab12835353e2f88c2e999f1f3c1df413badde04ea320c5d71a9d0b3e2eb8cce81631904167401f803e02c2856c7872c6911f6321847ca0cb1e1c8bf406b8a5201aa2b4c5250ad129462738a5092570474495495b8d4a5e322b2c5e10ac9141e283913c923b0f1c48e47298e52256a167c327059d3f6e36690ec9f5f1e8c1b0472183b61c82054c3f701511f6e06987da9f4f0db43698083260d3d267a481d29ec309dcb2490ef18b6313c9fe8c329e93075c07c96f29e5b1c04b8989f69b6317f42fd89d29b2f03849ad890b003a5bca699cd9d1b621ad46994d8183b2180a623cc4718752fe68da8bf88dd72e045bc86eb16f5349685687b299b336ac6c08b9d1b2d32a61c78cd8991f0e3c6724c89965e44dc6924b51a5e6161c2c98b508ceb310c33a8af8988f31b43758c4897cb2c044c18af897975e8ca1f4747a6c622c2287c5e10a1e1d1a5dcc34705312e9e0a98fa6970b1dec65492e0827304e41d291b90271290e2f295be94274194ab7491197ca09da485c2190bc25052318d1f323e113ee4a287e5003213ec5d8460facd6603c1ab451986c60a3a1acc3630eea1df41d2835914f504e63c281390bca5204485413982724ecc30785191222242c6b48631257204ac7d7838f1912323a4e4c29b1f39244628c860f0f0a1c0c7b0931f12164f74801490b8c1e04e428c801916ed14663c285e1290204e45cc8b7688170e3c645429f88160fe44c7413992161464307829f0e1604e47998c810d9a5bfa485c29f0c631c2c3c28630823304640e846318f8e0b940e5946e8a330a7c307863913921b34ba4429f82721e3c9d9860f00320a7c5218518853f183c09c8019053e1e3c9d987af128a251c3f288f5121618c45d8838f0726) (q (ReplayFast.packedGroup 6 0xafc88080a12702074c07c83bf2de61f3c39742bf87460ecc3a48ee30fa102be2f3870d265a503c15f8c26812f008c2f380af042a082c23d9101265a025c3988bed067326bc3e84097812e00640578211067207ec211447b812e02bc1088339004607ec09b842388461e3c5bb4423a1de04ea205c91507260b14af9827687c7030c1bf43c981f25512124c5fb037102be1df83a30752025c01185e70f5627c405787c10dfe1c14124809b096e12bc4d783e307921eac21181d12d1e55a401490a128b62ec42ff85b908161cd4360822a8847451c3d581a12de64e54014802b214217fc2dc840b0e6a1b041158fed19b1102e32486470f9a1e021fdc915072609dc5778b01100a2bf21f1c09b0bf626ba124c3a30bce27c41d494ed03a603e49da81b90bf60d244d740af80460efc1d483a7012e1eac124809b135e02bc1e4c5ff069502be01183bf0746440409485e7265a0ea41d38097078214343e38249013626bc26c8f7f0f561ecc49f80af0e22355448840af88da137c27185b91d8a411c7158e4b1da63a6476d806503ba02ba124c5e729da074c07c824882530e8c1d4812901362fb44d741298bce04a4a7643b1842a082ca0782ad018a11d427c813086f311eca964349813654d219cc7ab15ba0e4c14accb70b22164c6214249aa8a3ee2104cc1f16fd04a60e980f92a8a4d1c0dc4097804608642f585f50bee46dc4d7946f013655ba036c5e50f660fa449f827711f6193c32a810b07c24bc40364023812e008c094820913e215fc07a8249052a0f6438083391952164c5d442958f5640fc1a4424993e215fc07a82490bca0f643808339052a164c2c38379127e1ebcac5878f16224be4585437991f60e3c5938aa3168649441f0885e867351bc52a81b30c8247c214ac5e506721ebc49f857f052a55b219cccaf25f24f2214ad6530bca23ec205878f0f5e193449e424993e215fc07a838f0492091e8f28246849327c42bf80f516121e3c3d789450fca24fc48a87ab0696453432483a30c02546c4de83790e2220fc211908d0e8a3ed41f38c90848f340467242098252008c2bf80f50f560e4c10485e5032a3e04292855107c2506c5c68ae4841315fc07a87ab22224a3c56e4129804615fc07a8129186616342c98c2d18c22bc207ac16701e904a6011857f025227c40b39649041217943ad85250b261544a7f872684134e8465b878f14c9059e10c91b70bd651bc1044129804615fc07a81290f1e1ebc49f80230afe03d4094878f0f5e25143f2809711f6059c2f281950eb659242c9852516021c9c8c4855082cf15fc07a81290f1e299c3758c4707222f7c1d1951b251e1c4435a867482534e84606819515d903d610c8f550bd617dc8db946f1b2e55ba011c0f5012e1ecc49e88d110ee24fc48a88fb0252059c12389f1052a14e41ec870106720e8ca378a4b03f60ec43c7831720be15a41e480230c524fcc898932f07ca0904121824905be0a6c87c8d4680472cd46909655004634a408589ec87932cbc6978d1d27e60cbc01143b1922a23ec6518ca127e6090416f829b2be63e74388967b193d0ce62f28867071e0c5c3d9893d10ee1e3c82f8539127e23ec5108cdd0c524fcc898864d07ca090c12483c921ee167c28f8cd4852b04a44f880970f6624fc49e887701ea059c123894711ea232414a83a328de1c6c0fd83390f1e182c6448d168673325c64d8b0727da326214ac7b3127e0ce46548295071e334a14ac8c9071e2c5c9f68a570a8e17e466b424784322af48db946f072e0e3c58b8c85062e448c2f88cd482cf04a407a80970f66251c47a893d10ee25143f2893f122a23ecad8829507620f643808247074651bc525945103f6082c1f18167130615a41d183fb0c524fcc8988fb5238a2d7c388832f0fa2008c3cf8d6e87f72d846b88023021627b4511895b0f3e36920b3c7b3127e23ec48a89450fca251c47a893d10ee56c414a83d90e020e8ca3783e30f1e5144413937b1b56059c5b143e387c6260c65f862922623ed48e28cb519790f8e9bd8cc0848f0f6438087b3127e24f443b95b1052a251c47a83e3062e0fec4c1838f0f1e179449e8877128a1f9449f891511f633fc31491311f6a47143268cfd0e22167c630879f048e3cdc67643fb91f60e3c18b878f0bca21dc68893f30c9a0cbc2cf8c6119e22c9c891944f00450f8e95b838f1a4a322a1d8c0970f6624fc47d893d10ee03d409495b1052a0e4c4a388f5122a0ec41ba83a328de514438d89bd03f6082c1fd878f062e417c3f489831a9620fc6ab862927e644c423483e504920f8c291483f8e62576a3f4c60b1ab10fee6558983194d0ec63d9893f127a21dcad88295128e23d419c838f1306339219cc649071e337a14ac219157a46dca378397071e287c6438b19062e448c2f88ce282531ecc07a8393128e23d4094829507262eec1c7885317450a565c783170f6624f443b8295176a06542f88adb1e9e2eda14ac219071e2e8c2f89625176e0db452b8ada8253025c32487b301ea0e4c4a388f5127a04a41ec870f052a0ce41d183b10fd2260c41f83fb14d920fe1d189b28fd3214c5f843398f660e4c4a388f51df6260c09d4295812e03d414a81298f6624fcad88393128e23d449e8bcd172204a44c18bc4825356c41c9838f174a0e8c2f885eb17a20fec5e18bc913ae) (ReplayFast.packedGroup 6 0x107a576c089258d2b9606891cd23c12b3639e84f29547034406a8fa8952733440118cc6910b0e4c4424a6d842a0312532c123103d295e54b90bb2a95290e1d1870b0fa2290c18083bf15520b8a521d52f14f5265e38183a31f7e43c4aea976127720aec4cb465584ae1952368c36f0da21ed251ac6350d6e185630a813884b71b1c4fb935c84a7096c129802e94673cc40394a0d880e4bc24bac14712ea05124fbc70313ee283250fc38f165128563c090d3020a2762506d58d23d657ba4fbcf3f094e57d24f4c0650116133c8ca49d785d652fa4e3c2d3061526ce07b83d1142125b635183ee8c03075c0e980f927690146833802280971b4c4d9837900960164010822f00a2142487a846520c61bec2d289c680a326cc1bc805500a225b411789811e3618024e3d09f08bd180630081cf270a0efa300c20b042a18024d9c7850e0658bc362822f13023cfc87889b31e360a7c0fc8ff2937f05640ad8f1093671b144b6498180325bda4b6c22f05725eb4b7b495b8b0e55d24a9c62907ce150ca8486a1048219f4b9a90031eb613a4388829b011a57cc9a0849c902f068440b49358b5a083a488c4ff2685241e21687a51e3922165818c6f0b1e312a433c1070f5d214e2b9857b21a5210e4028c41201d209e028929d263d1e6e3cd87bc900b132424790be8fd300d4987475b81b645e48ff82c3091a5c321c0c38127291d5601c80732d96034480a4735a526205a250c4a12c2d1cbe7778f750e5e31e40af8ef28e5f3dd47738ee88e4f1c24853471b83ca47b2375c88b0271183e3d183a50c1d1ad622c920a8d3f139c570468b85d24832192d77115d509763bb8324803b00a400e825c8cf346641a546679b5236bc6c5965f1f0e36b231dc70b0c76094c3334675941a0b7a32acc270271193e14d96508c8f1e0c77246019fe61802320c27707c23cfa300c6fb0aea1d522fad181224d147620090092b9213a428e4593801a210c1698f8c873b0e744a945698da62f5a2b0cf670c05151e2cf840f881e1012297c5e5024648a4970447588ea5f22207c12308124b82192c77b0efe0c92035c06b12da103c09185588a47320c3518c7c8a3f147c5c583911855147e1c98de28a3b119cb0144dd98de50f462544bd8ba6180a1acc5f12a3e0e947b385f7285a496c1ac80c48963015412e447ba00a1bdc270810288ef522c012440b80b61012157c2af2e6d09563b98ee480b7027412a807d0812048c02d4405a0f626fa1fdc5e1042648aa1f4c6ff08f20fd4be443c98142179c9c083c903a50f8e2f3809f08090dee2f3938103a603e4aa2837a87630974117928086f308bc12e434988f200ba184c24f04aa2b345064119a3923f4207ac6ff0bce566c1bc40af8a0644ca011c0af0046041c79c80230c9202bc55e8119020e1aa435080f50be213742d68d7d2bce358c52b93c0815f008c7a18023020e1a943548649015e27c418440af93e2008c0578119020e1c0435083d907620d24af343b19a122f4c82085fb1e5a09ec2b043498d521eac3248d371996358c9e0878f021e456a057c0231e8602ba184c52f23ae4f02057c0230232041c3508b970c7a1e7c684872d2e9e2f4c82087d10bb627dc13783a3042a43fc37984b10f821a2ca2d80ae8493192cab2412981421bfc17285e70762559a08cc9f10046041c37f85e7265a0464094820b042a0edc39887d08253041c37f910107b204a41df41198782082c10a86ff22022fb450c4097835e0462036c6c120e5008e04b80231f6201b2078d06521bd02be4c0878080db025c3c380230dea01b451985eb0bee55ba036c09700464ad404b80230f0e1bd405780f104921ddc5499065042217bc3d9893f122a0854105840129d604740e3891100da09041f180c50692119cadb931b0e220a6cb3f830908ee09b40174349841608541f194eb0376179c2a883492626114c22a967f060a0a4a1f1c4d907c60d2625e81c729d509263c390650dea08442f787b3127e24543e8871109ce432c693852703762444bcd931281e302bc10a83a7149a02bc10a8097004626bc1db83a70422082c1ec814b01e2147426c837f09c650bc3cf85e7013e071c0de84b9142a1554137869e81e302bc1058023074e025c4ab8401042a0dfc25e87cf015e084404b80230bce071c1ec84b90ab2027c3c386f50aaa088c2ab8513095e419410a89af0416136465992c30bde1ecc0a59147076e0e5c29c848d09c609241a4907901e21164b9e434984ee0e4c1978bf881e31ecc49f891511f618a41f49131265e24d402280f121ee0f1c1e2906a84933e447c98f990e820fea057c3bf012e008c95a8023012e0f643c386f5075202bc2f7840b0f3e008c04b87870dea0f641d480af0bde102c1e083a907b211ecb81851f049226bc04083488a3f179c25c95de88f70ea41d385e703a222144f4873509c646f2205c0970f0e008c2f392c30f6624fc47d83d90dea0ea4057839720ca14e4246847b29124de40228627196625143f28907127e24441fd87131ec63e74931840b0cf20ba406d8025061621a444c43fb927a21dc49f949307260fec60a90ed18ad11ee49e8877175a2bf46088c53170e3092124c5e729da074c08e8248815f179c08f8a4303a212e4b8194ea812f008c2f380970e1a431c9968773057e02bc1d884238bce1c3499690c70ee6))) (q (ReplayFast.packedGroup 6 0x1bb439484c920650f4616a82051e2e1c6481b80e5206a02cc736814f203205847c5806901ee15ec2b983d11422134216ad02b040a3c5c0729035091a124424a9033205e0f3c8f9952910060b5449d4803840a3c5c38c90371cda053c80c81611f16015c40180f705b9200e059805701ee25d227bc48d09222dba102c0dd1eae039481a8803205e125410290310e3240dc07190130c0e40ac063925f1002231427b8743088a40e2401c20505f310e4818420581ba3d5c07190130e3240dc0729035018e39b4401902f009a2e54246849120660f3c90291f32a522e042dd900703b608144ac81a51f1603ac07982f91f8615ec0b7980e840b181c415883504092e5607290350996038c80980dd1eae1c6481b80b30cca22fc45e91930ff2402c7c58b91001210742ad855f1f8605bc0344b9181ba22a47ab480381c6404c06e8f5701ca40d40638495007e199445e87f901211c660729035018e200c81887191eae2e448158b95205e125401f845920721d0c5e388bd0ff222a25cac44f17231c647ab8f17172240ac5ca8fd0972f156c8514b958fda1fe416a892689a340ac80b84d123924e9a5c8c7191eae039481a84951593420c817452d9eae3c5c01980e5206a132c06381fb0a5a2b341aa87fb107222fc857902f159213c4101848d09222e3e8038b6faa9240ca564c0e5206a031c30293631152124481985d1200e076c10048a9818e024238cc0dd01be3c5c809835523c2039481a880301ba037c809835513c240bc81587eb0fe622a44348ac9089a40e44a8902d0f9e40ec8068718959b156c2b689211f852b2640180dd01be0d544f0902f2056039481a8743089a40e24f0c0df202640ac06e8f1701ca40d481884cb00ca031c05b80b500724bec039866b0fd61fd48d2888f118a278439d874120761f3c39c902d0dae077c97790a9204e1bb481949e181ca40d444e90a30ab6037c809902b099601940638fdf09ea40cc3028353200e021c0ed872512fb01ec81689118f9e40ea1aad01306aa3c5a401c44110063d5c06e82969007200c815483f899a2b32401c435205e039481a8495011a39b405b8441207215ac3a184431e2e03a4394861921965f14266903320764d942e692e48e53039481a80c720723f443a193a28ddf046449346e788a240e2296c03300de07ec07290350166464c8d292c92732053c77e815d206e3e2c07b80690ab6428c5bc902e89a33c5cc059016846710e478b414381ca40d406384f1091a42ec07290351cda2b5489f903b207219fca18852d26c9039607080e51eae3c5c11992c9028640ec07390130a6e13422e5d3db274e0b0c164901715fe409a29bc1df0f9e40b2268c7f1107608cc0739013018e0802119c0e51e2e039c80980b3029e058c77e815d206e3e2c2b680688287039478b80e11eae00cc0739013018e050c81b823300e60d560a78efd02ba15b49338f8a846708cc81884d320560bbc0728f1700be03847ab808501ce404c06387eb06aa23dc0ed90068467050c21d90368287031c07280e11eae039c8098143205e3c5c019939904661fb43fc91a502c6017c81580b506aa401c0ed88491586023c3ef91c12066409c1618f8b09a64cdc02a90310dde1b9c8ab837886ab1fb43fc87eb028640bc81582ef01ca3c5c02f80e11eae00cc04280e72026031c1aa872511ee40b40ee8fc30122124c81985d11e762b0c1c1902686ab134c26890312066140ca1d42338fe621a481582ef06a9050e81582ef01ca3c5c02f80e11eae00cc04280e72026031c73684332062134c0a1903727321fac3f9889d0e4a23dc434902d03b607748038fc304660d564e39016846703fc07280e70466067c97593d10f520d3c42989e0846703fc119855b0af615cc20e83c3142108ce07f80e501ce02cca86899506aa27841e8823321a6006c2e78536828710cc81884d320560bbc0728f1700be03847ab8033010a039c80980c70166050c2e591c1234a47648d0814f1dfa01a47c545cb81ce404c07280b31cda077c0ed81dd205a401c7e18803270e27ec2e585cf255205ccbe8901b051d050e0739013028607742efc56d1f85050e219903109a640ac17780e51e2e017c0708f57006602140739013018e02cc8e091a523b246840a78efd0bbe3e2c0a18b788bbf404c78b8efd02ba49947c545699c321f1a1bdc21901421c342ef8ac912220dea208c25702710e8607a801883570ff48a1841081872e3c5c88d0f018606ac1d0839f0e0e15a20d5cb8f01861c1c5c88d0f07760efc0d5973505123d6c0de953f155106ae06183bf04161ca2061cb951b7a2e446878b8f20ce06ac05a80c305560e2ca0791b7036634ec2888da91b2a13b441f8211037606f45b796f5228a0b7c6dd8487077611a47fb82871f36054c790483f972251bc68741af8e1a255c1f1897c83572e548338ccd18fa0c5c5c88d0f171e06ac4e980b7107e36ec53d87790eda1e2453f87a1236243947728d951afe0a6c0d78d3b0a3611a4a9c86290c6636ca0d5c1ab07660e2c3bc82b314f52e565c883a31a1d2e461c78c7c971f2ff41c98c7c8beb16242fa4b8d81a2457a5c0c5d11f992dee26c8fa082131dec3be810896f3153caa24b1198da1a8c6334b0b8b0a160457c45238a4631da476c78b11da562a2c9c5931f092c26269867724d6515c00b80072efe) (q (ReplayFast.packedGroup 6 0x406001848d014640e481582910e861d6c16c8a4481cb021c81c902b05221d0c3ad84f305da0ba445e902d204e20b411782d924ee43fa063c0f9024a070429c8f570167125459e407f829e01fc7c5815f015b40dc83388a080ff053c07b9067259901760fd806f02c60d5481b400f8b76403a001c00f205e01740729035000603748158f57092a497c40088c527f240ec3e783b8800b110c8184003801e40bc001800500ba404c0808f1700fe4a82033c1a501e63f0a007c00f1e2e019c227903680cf019c0078f1701ba3d5c001800500ba404c08080e5206a4a5c41e88c5015a02cc1e683cf206240cc2488664815b039481a806700ba404c001800502024a5c41b87f90c0e003c78b80dd1eae40ac06392ad012202b424883cf206504060ef81dd205a26547e140b381ba3d5c00187790efe39b401e803b202e3e2c07d8f3480cf0174809800500061df43bc80b31cda053c0ac80671f85003e02e901301ca40d403781011f86003c81b8105206210dc14b41058abe2482007c05d202604047e181dd00de01fc02f800301ca40d406384352062132c296902b23c246948cb90270476050c04580872066401c082800e828701bc02e9013086a40c4815805f02023f0c0ee80e5206a132c03f91e1234a25f4037805d202610d4818902b01ca40d4265807f00be1c943f58142820301bc03f805f00ba404c002800301ca40d406380b3132a0404c07814d205a0c8c0db8f8b033e00d421a807320621fac265852d001e40ac819808b0e4906de001800502022654816980f00ba404c0b9903703be03948f3903480ff017400280030efa1de40598e6d029e019c77e405d800a000c3be8779016639b40718f1700ba40bc03f814f00ce3f0c80c81530c323e2c2a785b9089a1ee203fc05d205e02dc05a902b0166231c7ab80e31e2e039481a807f092240cc1e7893b015b000c05a82c305a60b2480b9027046201644a082b880ff4b243f687f9006622a202ec0b7016a02cc4638f5701c63c5c0729035215e02cc05a80b7118e3d5c0718f1720560014001877d0ef21dfc736814f00ce3f0c80c81530c323e2c9b180fb00ba0b0c16982c9202e409c1188a11057245c44c0405d81ca40d424a86ee800b039481a855b00fe40bc02e80ad1e2e5b2c3f5889d22ea428c818856b0af240dc0028fc2815b017403f902f01ca40d406380dd01c602b47ab9013206215ac2bc90371f86181c0db87fd040b20eca5a41b781ca497c81a405d80ba038c80980ad206215ac2bc903702b23f0a056c07f205e03747ab803f01ca40d424a855b2146227c3fc8b9080bb156c03f902f01ca40d478b80ad00ba40c2056c56b0af2406203fc55b01ca40d403f80ad0156132c8188437086a15e481b8fc308723c5c80c903900061df43bc877f01ca40d406380b7016602d47368f17036e404c4638f57205600cc3a1894b1fd603cc16182c9200e0e1481341b79e2e039481a860702861fc441d924a8287478478b407f81ca40d403f9037089e3c5c0db8215202501fe10280030afe01fc78b814302c640640b09013069e45747c5407f8afe000c3bc877f00fe10e42be407f80061de43bf834f020215e403f95f8828708142ad800301ca40d40598f17042a404c0a18fc3069e04042bc903123f620ec94b81db200e511c1c04143842a404c00290d70fe24782002c215202607742ad80e5206a031c49b8005028508162ad80030efa1de43bf80e5206a39b481682051eae3da480980e31e2e40ac17682d5206e0f440f181e5200e3f0c2bc90310ae24b243f5889d25be259c1e190331702285424684d08ae305840dd8f8a87a33c5c0198085018e47b216ad02d1ed2404c81582ed040a3d5c0718f1700660214063856d0e363f0a102c0e5206a037406f8f172026077c0db91e7206d06de2b58acd2061050e3038163234e4e62001c0e5206a031c38c9037040a3c5c16a8f5701be404c3038163028640bc0018571036e0f449cc902d0fe2077ca7c45719cda133426584c9207640c481985710aee12aca1b43d185aa3d5c38c9037040a3c5c06f901302c6039481a8607205606dc9678741122106de001855b028640bc16a8f5701be404c1028f1701ca40d47368005006a00dc7c59017036e40c44908fc30af615cc4d941b78006156c16a8f5701be404c1028f170e3240dc06385791f8607744a540038e3240dc1028f1705aa3d5c06f901302c6039481a86072056017c06383d12062132c0db903b05de1d0456a92cf1176000c01a88f71f16076c0e09006836f0b547ab8719206e081478b80df2026058c8f080e5206a0b547ab8719206e081478b80df2026058c30380c70fe220ec3e781b720590f460a1902f0e3240dc1028f1705aa3d5c06f901302c6039481a902b079a4b5c335843720721d0c03c87f311b6081e35580510d5d050e38c9037040a3c5c16a8f5701be404c0b180e5206a181c81589e10eaa1fc43fa883b118a201481981430156081a16ac2051e2e1c6481b80e5206a02cc1e8902f05aa053c80c816115663e2c818857900d10b561e8902f05aa02d481582051e2e039481a92c927b61fac3fa82c305a60b2444788c5202e409c91f933720761b5c37690a920650f4616a80b52056081478b80e5206a0f4496493db0fea0b0c16982c9118a405c813923f00b20de499b903b0cba) (ReplayFast.packedGroup 6 0xfcc41f81070d4a1aa481d8b330e3a2cda03fd4790fd9004608f80ad077a40cc21083eb23e240dc817807f00ba004486084a304ba3d5c2498b2f0b0e2ce212ec05d00fe0ef481980ad07d647c42108011094640dc0018e6d009e07349ad8551027e0974288967d09ae2fdc7e144a3ac462d22210d02f078e14e402e855b2bfe07347ab803f09260fb4448889b113a1fd44b392c9206210fc78b4011a06e40cc02e80030842115c21e8f172062133c26c90cd0c06499c288901303b23f0c38f80d12056157c81d82ef0021108600193b926ad0ef61de903707d7115421043bd80fe000c26a8511015a15fc8f896e12cc642ec2a89031077a156c2af92471f850ef60e68f57206240bc02e83bd08ae1d4478b903b2592134c3f5889d25610ef62bf84612f5a07244cf83bc86af1cec36b9031000603142ba82e72076403426985f281e7071c7ab40ad8892112c14b407f80fe03cc81884b3205e3c948f8843f1e2e00e43bb85250efe1dec81b848d0a7243348099399015a1fb4251888720660f1c1f640f380fe40dc246853900ba10048178f2523e20f1429284f90c0607640fc81f303ee0d5c8038fc301e6157c09988191042221c46e83eb0046165a25ccc55200d12de2af834faf224b2203fc48d0a72017422a854f1e2e40bc01c843b00fe40c21a2d3cd1f850a8e5a7932116a902b627c90370bc6123429c8e6d00724e643f68887004a0fb481883c7087a5a4c819933f2af61bb45cd407f804a226c3fa80792055017603f903500ba404c30d8e6d0006053c02e901300fe40d40568f57069e3c5c25b901903d240dc0b08f8b205612e47a880f70376401c268902d05462c3c8138db9136e4ad481d93a9068a405a268c05d20260d3c78b84b7206e05847c59019074a457225cc0c90e7613f40e487c707761d3c47c9028896f0d3c03f90350843114c14b434f80fe40d422a807f206a0174809861b206e01fc81a814f089640bc0568f5700ba404c1a78f8b08ae10fc81c9031078a06ec80384b7276a03ac07e80f71f8607842af84b90b76069443a882f1066464c434902b084243848068301204d12e603f903500ba404c26c90d4896f0174809807f206a217c8f890cc869f40dc03f9035089640bc02e90130006042c0aa8fc303d2487c1a785e7096e40cc4f284571f82446225bd037015a3d5c0a78493207e4304674434f829e042c81b81551f8602b40ea97452de902b603f903500ba404c0e381cb1f1602b41a7848d094a12dc25a9033205e0f1c25c8f1708aa10fc81b820f2062133cab18891113a4dbca78841c8973017480981c709723e2a1a7c05d2026071c7c5834f1e2e12e60b09037029e054c1e8c3d11f850d3e056805d2026071c03f9035029e000c225970d08aa115c90f9037207240ac3da851105aa136c39f903a815b017480981c71f16072c0de807f206a39b4310861f206e1cd40b08f1708ae0a4203fc07f00ba404c0a781c71f160d3c78b815302c202b47e143d18ada183c45043859e2e035473687c70006494c25c901722ee0b6c8159459204d0d3e03f805d20260d3c10c83d1040f40e481580db0e860e1481d900d233e21ac475820687a301fc02e9013038e3e2c0de900701de021c1a7903108a21b5422c921f206e53c408b4385a19e0eea08bc06508a20a2c8179017078a010c29f90a3113e221c8a987d723d2090c08b438183961f1c34c84b923590d3e03f805d2026053c1a78443088a071c7c5903702aa3f0c21c921f0432430c2bc834a869f01fc02e9013069e071c7c5434f9e2e058481b834188820a5a118d0670295050e07b8b7880ff40ac03f902f0286114414882311f860174809807f205e113c81b81551f1610e4818855f099601940a7845120721d0c7ab8e6d0376401c0f08341204e08bc0549569069e46b4246893904750d3e0e495ce85ab4534861905c846301fc8178143029e114481590390e860a4402e9013089e40dc02684e91cda08c416a865f0cb20944ba58407216a03fc1a790c326ba0d568a6905c869f100c2f0964285ab3d5c736814f00ba404c03f902f02861144148903904623e2c01d81e9087240c4265902b0e8608ec24682d5028e00a4054923a85ab3d5c03f902f2056050c22890390e8610e481884cb1f1600ec11d848d0522113c2ad931120660f3ca6b97b88477033c8e18090846301347a880f7024a214c054414380fe40bc7ab80cf00ba404c0a78e6d1e2e0a3c14b8033300e016432e87ed0ff2050c81b901902c23e2c7a8915d14761ea4552927482872b2403fcf5702863c5c1ed807f0fd906de24a87fb115a22fc49393a727f20b0c16490172076409c1178aff06020aec81986d73051050e7ab814308b2111481b8ab32061050e81c8f57092a0f84067902b0e8606dc8038231028613ca118c4e9099a132c264903b206240cc1ea8b810fde179c37184c4836f1d0c24a80cf00ba404c0018143108e4fe427990332076131c081902d06fe0c041519026828722f403fc7f924bd01760a7805d1e2e01fc7e1815902a240dc7c58443089e012422a9031205e40d41e2845901b240e4063900701e6050c7ab849524be02cc39088011582053681588c5108d050e03f8fc3029e05447c5805d1e2e01240ac9037089e40bc22a9035088640c41e280d9018e401c079808708b2132c0ee806101ca)))) (q (q (ReplayFast.packedGroup 6 0x33c9e6910905ce416480640f3a06a003c817802500f640dc3039013018e07b400184e3040a03142ad8d0924f9031e02e84cd09961324275903b206240cc81584391e2e01e43f687f90b9603ca012c00f205e40d400880c703123f0c01284cb206210dc21c82968313015c0b6c0f702da0492012c0c703da003c817807b206e000c012855b0abe40c41e684e3045e4b5a012c0c7040a40c40c481e1004908160f6800f205e40d402e80030872138c78b80d5018a0b9c9e68024831301ec81b903500ba436c09987eb11b216640c4939b1e2d0626063800f205e01ec81b801100ba39b4228818120722d2c8338107039228ec4839367242d031e0089013018e05bc0c48fc2826722748ba841d002a04ca063cf17206a404c007902f036e031c7ab41b781b2017401992c90fda1fc43fc883b01224eac101848d171d031e78b807b206e40d40e0900703b6479a007c3e100f640dc81a801100ba003c80980c71f8606dc0c0911f038e06ec33c8f57200e156c92f930518a906de0079013206a0bcc78b40c79ea205bc46b400f87c201ec81b9035002201747368607018e3f0c0fb816f1e2e117423296cb21ba15e43f587f10b76223c957883b1086003c819900707aa4d942e682030d063d5c027896282df03dc024816f0249031e0638f170313020c0ee807b206e40d4008805d276a03ac94b883910364304099855b0695031e81a807b206e181c06c805d2d9608143f8407ba06a017400180c7030a06248098f1700f640c421a8441205e40e4b6587f3234a21a48158743036e25447ab902d009e0c3c192c8732075003e271835303e640cc007860280f7031c0c2901302e63f0c0ee81891e2e017c81a80d90b52132c1929007010e0fac8ca902b000601ec176903b10e640b21f5cf1700ba4952192cf1700ba0d4c0f9903324aa000c4f482e7018a0a8e2738143a0760bbc81540c7a06a004402e8325202603640a1902f05463c5c221804908b240c41e293b5018e03dc78483eb04010fce8d590a287d720e48c987b92146156c2dc42a380ba050c817806f202642bc7ab81c1200e076c1514143a0260fac0a18fc287d7113c78b80d900ba20c441d80a6864b40d4192902f089e40d478b80d500ba071c0dd8f57200e00cc96487eb0fda20ac3fc8091275612348198b79028603ac7e181e12a6e0692192c2f31e2e110c22c903120720f1426581c71eae00fc24a925f047609243fd839b112a25b2179c05d038e42bc7ab42a380ba4a8478b411f879627a4a66847105ce1c5436b93252075041602e84b5093e3d5c1a7903280cf01748fd810521ae404c62a80258376401a008c025206e004481a853900ce047c179902f23e20fcc818845d07d60a8c1928f5687d7157c1f5816f1f850fce02e84451e2e5b2c3fa88c5077a20148199365217619fc246903b099a42fa192c02505e647c4817811f00ce40dc00890350a7201741929031088a3c5cb6587f1112616541dec6072026138c865432585e640bc0129037002240d429c805d21460c9445142f3823e019c0129037002240d429c805d0802152c1fb8451086e3c5c81882f31eae071c80989550c0e0fac5a542f380ba4b243f887f510762314179855f1f863d448098607040619948038491170240ca179c05d25921fc444987eb22ea0d3c2ca90330c0e404c7a88b8109723f0a08fc067004a40dc00890350a720174736855b0a4a4ad408f903112aa048c08e885f08a20fdc78b91fb21ae224c2ca86072026071c0f681bb1eae401c1a78c5520663f0c7e682f312e90a8e851803f092a11da08fc43710bd019e08f8066845f34240624067804a00440018067045e101c1de82a308723f3c2158a18854740e40129037002240d402e903107d62cb45a584ed16a6430c5aa82a329c6041a1f5c55f24ce3f0a1dec297023a00943cd855b0022019c11783f7080e015c81c9037206a14e402e8439137640c412e83bd1fa640ca1dec05d12ce12444518f57064b224c0e385950c0e404a12ecb3116721a94599422fa06e40d402e902f23e2116c85d9033091e2cbc303901303da138c42f860280cf40e40129037002240d402e8e6d0bc621fc95a84011a8640043bb881f205e1ef48048f8100ce405c117902b204e1d0c1648f57038e404c961927e80cf192c0868324804b14e400890350a92153c817859f00ce12340128f170886153435a9039206216c4124839b00ba16bc7dd80ad0e0a1d72124d193117e40ac06d8743178d02b603f977516d501fe352911a804b017473680d500725b2c3f687f5110e231401283ed07e640c41e183c7088240cc81c9365107e192c81d901725ce1a34508406780ce153c8178011206a01742d8859f165a12547ab81c70781019e2a7902f0afe004481a853900ba156c2d885af00ce40c41e280ad16721e343d8893f10de092478b803900fe5b2a124c05d0b5e16c459c854f205e15342a4810b0d6a40e4083906715e23cfc5838249166102b62a7902f0ab6019c81884cb00ca15342a484951eae071c02790130382401c04381db015a3c5c35a8100815b076c02e92a080cf16bc2d8854f205e152429c805d1cda110c2208f172072035401c96cb0fd61fb43fa882b110e23140568495091e3d5c81981c7009e42ec1ea958326ca404c0e0811d0b76273480392cd03b6019a056c05d1672) (q (ReplayFast.packedGroup 6 0x40dc02e80030c0a181c2c084ed20260dfc5c082e705aa401c0ba8344846740d481884cb000a003c7c5803b0476114481c82038e8640aa0f3c015206a033c0078f8b00760174819849101221fec4098115000a01740078f8b007640d481b90330922009478b80cf0122200446284c909e2160498882f8802b005478b9035019e003c7c5803b011a01745198113861e24ea00ac44f000b40d4817925f0ff6204c8c9805d215e3c5c0078f8b0076079c81b80150a7a02cc089800524be1fec44a91930fee1254042806505720f14851839b07de1f4c3c882430d460c6c8a840b3801e3e2c07680ef1f86401c0be856f27a22e5c8184015a4be1fec40980cf007602cc00a811483cf497c3fd8813019e14fc9448015016506de81a80cf001e3e2c01d805d053a40dc0db902f0a7e497c05987fb002a079a0dbc73b206a003c7c5803b036e40cc24884c9047506de101829d206e40d420c90130c0e06dc119441984060f34119825b801e3e2c01d805d2592009424690bb170216ec063900684070a7481b873b206a033c0078f8b0076023402e9031099608ec246849120660f3c1019013094e2e049029529200e154c2dd825b1e2e031c519425b879e096c8d642038996003c7c5803b04761244819848d00ba181c87388c11076080c5c090068573132c20c429d853a001439d9035001e3e2c01d84cb057240bc20cc49504750ae6227829d8e7640d4067800f1f1600ec02e8f17215e40bc96480250fd61fd4246849110562314819829d086a40c426584f50c0a0d4ca9490070b7625640639012853b0f3c2ad8435089e111c8188f17206a03541f588bf0bbe01748fd90d70996003c7c5800318aa5da4803902d170221cc246903b244a40aa063c00f1f1603bc3f587ed10561fe406381a48347003c7c590071e2e032401a805f01de021c02e8003205e42bc3ef9035206e135421d86210a2240c422983c512764b2481c87eb0fda227441587d30ff24e2411180c7207606940d1874f0b760dd414e958f2f5a0ae481340c78006078c81684df1206031a187c7ed22a60e4c08942f385e6115478b42f3a0620bcc3f587f1113a20ec02e8447205e114c81c97c1207614dc18742f3801e46847c5404b801e3e2c077805d206e0bcc944804b1e2d0d5e0ed834f80ba0c3e100902a85e7003c7c581db123e40d406887df205e42e42dd88ae845f16ec85c420181ae0802102c05d03ee07b47e194b520250726b6591f51009062621f9030830b00e49cc417388963c5a0b6c447206d031e8138067958640aa025c44b205d00468d292c8801f4664736800f00ce12840084025a59203249684011801e019c26a805d000614440638f570022115c0254011801e019c26a80030a2200447369039004a404c0e4816d206e05cc21f816f030240c47e1855f2ad207b41ab848482e7135400185111cda4a520b6c45525290096007806709aa000c28880c71eae0174012903708aa012e78b893b058640ac16982c9202e012c8134025804a0044007806709aa031c0b6857f08c2430c0b781732e821e842be4173802201ea0b6c1fb2176176ca1d81d2820b299c26e40c7801e019c26a810480f7020c1a54067804a40bc008806702de3c5c01c903300ba01ec7ab92c90192124c968407b80ce01ec81b80f702e60044b46407b80f6003c008806702de00942bf846109ae031c7ab8105809e4a740e680f39cda1f1a063c07b20720044033816f004a3c5c8179033078e0174064849327b6523c16186490c96405c02a8379204e0b24815407b8022019c0b78f17004a40bc81983c7001e017421e9031099e01ec7ab92c909260d3c3f5855b111e11bc26c81f729c901ee819800f087a40c42678025205e000c008806702de3c5c01c805f0116071c0e09013200e03449cc81db0fd623dc26c81f705ce0312033d033001e3f0c03d8453087a115c81b90311e2e157c033407b9f8640cc063807b206d031e012902f001e017422a843b1e2e40c42679183001e115478b8025205e00442ad8a3f202606143dc85b880f73f0c007807b0ab6157c818843f1e2e15fc8198025205e004402e88491eae071c0ce90c3069501ee7e19033004a40bc007805d00f610fc8188967113e228c3fc90d718aa401c0dd81c120263d5c01f80cb29a501ee7e190331e2e019e012902f007201744248f57038e0704809900722b24e62012c00f0022017402b8447089610cc22490371e2e40c40128fc30abe019c819834f12ce3d5c45190d7038212e2033cf17206240dc7e1855f020a000c0334025801e112402b80110006009424f8067879e135428889f708290096001800f086640c42258f1700ba40cc01281ef03823d5c964834f09b21fac2ad80c50c06223c9c392090b7642f42468510804b000c008800f0312404c80381db086640c481984cf08963c5c068844700ba009426c81f7018a0b9c403855b0832180c1da85db2d6e174a012c00f08963c5c00884490312404c0688447206e10cc012834b0d0e3fe2012d0311e2e01742ad8967114e1fd48ef400f802240d403d9037001e40bc02b80250c0e404c0b68fc3206a01ec81b800f205e03cc818855f018e11440338f16818f3f0c03d903701e640c42af9035001e40bc01286072026031c0f6801100ba000c81c84630302447c0e381bb0cf228ec7ab90072466) (ReplayFast.packedGroup 6 0x404c052902f002a003c7c5802b0ab615ac2b690311f86132c958803ba1b2595a015c047202600540078f8b005640c485d943b0b76110c80388af1e2d00ae0238015001e39b40158f172e1a00ec30981d101721744b37403b80563c5cb8682c3016640d42658065008e404c06c800f1f160d4c80381d1010e03bc0ed85db0c06121c0fc902d22c6409c376903b20560bec8bd402b816640d426580a5205e0f140328047202603640078f8b0086119c02e96cb25f61fac44e882b21461e44015860506a6401c04380ef03b6250c0d2922d0fa6424c28d83190c5e443a015c05d016640d4052902f2d961fc441d84cb00ca011c80980d90006081406282e7018e401c2e88b81090e00ac01083dd0075031e04381db171902ce0239013002a10ec1794047801e3e2c052902f008600540018e6d018e3d5c02384d5094a188421d8511206211542299039019640ec05997c081971d3c55440b39e2e0174bbf4047802a40d402380b3068240c2059c05d014a40bc0238f172d96469406a805f028a005400180b31f8605e406581e90296401c04380e503c640b41da837e81cb132c001919505ce031427081428167132c00a814500ba029481780471e2e5b2c8d280d500be000c30c835306fe401c173808703c24652023c0c71eae029481780150006110c22c9031207201941e284cb008e0924059841f201a1384081902d2056036c0de900703c60392023c015031e031c7ab8047088640c4265806508b206f48038087020207841e84145814a40bc02e81a30fd65b2c0a28f168347156c052902f002a2274851856b206105162ad80c71eae0294817801500ba110c81881bd200e0fcc2ef40c7802a031c089c4550009031e063808d002a3c5c064856b1e2e156c052902f002a003c7c5805d206228cc3f5889d22ea4ac405596eb0bbd031e0078015014a3e2c063800508aa3c5c817804300ba009449d848d0586068a063c269002902960528f57018e0012065c0ff0579031e2238014814b137ca2585db000612ac8bb83cf028a1212025c439205d005600a8f57009602840078f8b206e00547ab804b095640bc29f96070196105a025c4df001e3e2c025900701de00547ab903700ba000c089902f018e028cb8680211e2e4a243ef8483101e02942dd929e818f044c817920509be003c7c5804b200e03bc00a8f57206e01747369289101e20ac06390130396051424386391fae16ec0d280a503c2078c31f8fc3205a3c5c9549244818f003c7c590370096401c077805d2512204c06341459cda02e2089c0151eae000c7369177094e02e48f940cb809600547ab9037001e3e2c00180cb0b9a17240a281130a7e40bc02989aa828b032c2e485cd0096003c7c580030062010c4d5902e82270dd40078f8b0096401c077805d0226404ca6a800306fe032c2dd8375001e3e2c025900701de06a40f1839f2059032e1ba84df0096401c00a8f57206e003c7c5805d0006512c81780430a7e044c809837f03da032c8688d39084a121c0159031206a1234ab18891113622743fa89b121465b2c7e1855b1e2e05d40a3411381de535491640cb8dae003c7c59037002a3d5c26f944b205e14fc02183750096401c077805d00060b9c15a9027022a203c42792bf02260a9c8168223044e0b0c439901704c628b2025c04b206a40dc00a8f5709be1744a25902f001e3e2c29f804301963f0c0de90130c0e2e4a089c6d705ce0dd415a82a9204d032e0f985d109be00547ab800f000603fc79d81bd01964bacb6e832107560d7a065c0151eae06f480985d11e7603fc26f944b205e07cc00180c5009640d481b804701961234257811318260ad448588732009044e0078f8b0a7e010c1e183d507da40c4088c895117e1992065c0151eae011c2e88f3b01fe137c0f980032e1a121c3988752809700547ab8003094a17440f98b81084a00ac0108643007706e4051873111d1005681b800f1f160174001808d0076005480980cb000a135402590070ba207cc85c89e5205e14fc0888fc301da2ae49518605091a0d4c3d0914e8223174426a94ed1e76121c15a92fd02224462025c0152026003c7c58005206e03bc0ed80c71026243c025902f106e42e441692d8818f20e41ab4015a06e003c7c5805d002a3c5c06492c90226401c3ef80c7000a08bc8174113802a3c5c02e9037022640c496487f111261fb444387eb113a003c7c585d1000a42e4866902f0ab614fc1e292b12a1e165c8f484d30d4a23b2089c0151e2e0f5412d4015802a10fc0024015a06e003c7c5805d000a112c22b902f207214fc00a8fc302ea430c90f8b4720ce041c0118f3f167d005681883c5001e3e2c29f80650076021402e800301da157c0f680152562543c055900d2dd61f7445888191042409c44388dd044e47a48da8596802b227c8a99288800b044c78b8005001e3e2c00a80ef200e40d401d805d09ee0092089c00f1f1600540768fc301de401c07581ef0106419c0a24015801e3e2c01d805d002a3c5c08992c8802b001421c800503ce003c7c5803b00ba08cc2468015022a203c41583cf001e3e2c5c0952921d2401c2dd8959288a404c0f1847f2059005681a80cf036e00540f38005079e40c4265823308a208ec81c8203206a40c426580cf001e3e2c01d805d09ea22fc45e88130ff24a6211dc539091a))) (q (ReplayFast.packedGroup 6 0xd402e8fe5001e3e2c00890370a7e01740028f17002a40cc1e380350016404c443915307da124c7ab81bd00ce4a22008c0051e2e000c0059013002a40cc02e843b086a40d481796cb0fd6223c80785bb1a7900160018439002240dc002903500060054819800f1f1601748178043078e123c29f83ed2826224444b85bb111e224c85486d7088a40e4083859b0b2e18142ad83bc8023110c0014005887e000e0059013002a40cc0078f8b00ba40c4267800300220014009844b205e115481b92b1113e454c944906701d64912009cf17001e3e2c01a8011002a40cc818805d2f25001681a802b002a40cc008903112ce229c3fa800b202600147ab9035000607a40078f8b00ba4e4478b81750462004c247902f08a2081a009c00b2026000c02e800f1f16005481980112062259c45387f527223c5c0028f57232622fc0de900701de40d4267808b09e6080c2b69039022e40da008c55b0016404c00181e90422183c0a54003a0623f0c00880030abe40dc009845508b2081c81a401382263d5a001c0131f860054819903112ce003c7c5801520660f2c267805d000639b444f88a31156435c2388c552ed21b5c803902d10e6502c38b83830f9a4ba2008cfc320620054819800f1f16017478b8035002201fc4b34011814a3c5c0098fc32062156c2af90370016404c30c81ed001e3e2c01a8015206640c41e584cf00ba004481a80d500e61fac3fa889d111e2314a6690bd08e2012c2794011a062002c80980152066017486680470b7612d485e8f57002222b2052c00f1f163c5c01a80131f8600548199031099e002c809805d205e02942ad855f206e18640559035219a16ec85e92bb115902ae005901303da005481984cf00ba5b2c06a87eb0fea4bec44788c52152403c7ef804b8e2616ecb41903a808f002c809861903da40c400a903300061364866851108a616ec81c90bd115a26748c9900d2999004e0078f8b1f8600548199031099e002c809805d1cda004c81a8047205e124c7ab804b1e2e136430d80a50ab6432c413828e814b010c958807f9146229c86b87f524de5baa025c00f1f1603b400a9033099e002c809805d037a1154803903703c2157c9448133101d011e7e18013206a40c40238f5702e60054819805d088e12dc81b40479f86004c81a8015206640c4267800b2026003c7c5805d037a401c0f0902b08963c5c01a80d302da157c03981330fd5004e00a90330016404c248848f1eae40bc0de81cb200e004c015c0db2055004e0f090310016404c00a90330026206c4f482e703da0a8c463401383c2003c7c58015206640c4267806500ba5bac2af9037089e0e12005c02b001640dc0078f8b00263c5c01a93990fe220ec055834e80270054819800b099e40c4264807e8017004c81681df005640dc00a90330116003c7c5800b1e2e00d406880a50165002e009902d008e002c05280c6801700ac81b80152066003c7c5800b00ca40c40659035087240bc29f848f0095032e0328188818f004c81681df002a40cc04588f7106a0d3a059c05f125a4e6203fc43f2069012e00a9033078e003c7c5804300ba0fb444b88150229011e06b902a802700ac81b81fb002a40cc007800303f2011c26c88f9204e004c81783c700963c5c0cf805f01a206143f591a5111e21cc81d8aed129e076c0ee85bb200e3f0c79d80ff07564b32025c00300960c92033c0ef200d012e00981f90006011c26c88f908ae40ac81382f5002a40cc36c902f20721cfc0c497c10cde41c2009c04702e6003c7c5803503f2000c02384d911f2409c015903727321fb43fc801300ce3d5a009c7ed22a61fac427800f1f1600d40fc800309b223e48138015206601748d9887316f60b0c81d940b05ce12fc15380132405011e0159037001e3e2c02e8003206a181c439903b008e3c5c01a92cf0e8240aa023c02b206e40d406c80152066003c7c580472062012c817848f022201fa025c02b206e40d40018873207603640239031002a40cc1e5804b0dcd01fe247956280971cf49c49193117e439a023c00310e640ec0fc80152066138c47c902720561d0448e804a8077254439288608057011c81880152066003c7c580b300fe00ac2ad856d12ce00ec7e1407f801e3e2c059902f00860054819804720620f2c267805d0c0a185c2d985b5206a036424781c909e23c5c45f84592326225481c839b07de19ac324807f0a0a0972059c0152066011c81883cb099e01940078f8b00ba000c223844f089a40d478b903901b200d403983eb0fd6227420f900d10e640b40ef92ef204e22c40fb87d51f8500ae00a9033008e40c4267806501160174001902f0056136422a84531e2e40e406892fb231640343f5853711ee0b9c06281f7147e3f0a015d02f002a40cc02390310796133c02e903501b2123c01584591e2e5b2c97d87eb0fea4694335889d111e23148078471178e16ec39d87132076139c6c0811e805740bc00a9033206a123c06c9031207200ac80381f304062f1c45f88bd232622ac1cd900f201a16ecb41402b802a40cc81a805d0056076c460883b2295011e00a903300ba10d4817843b206a110c2208f1720725b2c0a687f48057211c8154015802a00ac7ab8005087600ac7ab8047202600141798014814b0bb4815402b805612bc25680f28057137c0599035008e) (q (ReplayFast.packedGroup 6 0x1e1c2f280b901e60e3c0c78c8281e733cc07996a4833f3d9c1d28a98832f36d4305418d8afe16bc2cf85ad009606140cb818d0b5e16b4b02418d8afe16bc2cf85ad009606140cb818d04161584acc860b11e223541c996551741065e6378c590c1623c446a9655032d061608f85af009616b42cf857f0f0e06146418c590a36063c0cf8c3d06e2147a0cfcc6f09da51cc0cbd067182d063e2f2859f0b5e31642d68c6f0afe1e1c28e80b9187a588413b418583f6047c2cf85af0afe06140c785e50f0e0f6486380b928de0e3c679819719c213b468a4197ac064cec0d081d3149603ca0c7c1fb031b51bc2d7851e830b07eca3785af0b5a5b8a08fc13f0b5e16b4545851e816759dcb2a404b8b62012c2d78073143e16b4545857f0b5a16c42d7804b16ea02cc59c859f00e604cc5b285e516aa061408f8b72830b260c477838f165223849fe8b5b036617f42fd924f02020312059c5b10b5e167c2d6840100e6012c5b28b550afe02cc5ad851d02670e4c57540b38bca1e1c0a290c71e89016e0b68aea809704cc2d881850096063c58983210b3e2d4c02d805116d2101c3c38b85016615243d1878081672e140c685e525e24b8480e8b590a5602cc5ce8253102d063e2d8804b030a15fc2cf8b530f1a01445b480ff0f5a24fc437840700e60c5c2f28b85031a09041c9833115d2042c31d8cf6831b4d2409c41338b620614025813283131bec1ec4185af3e16c402885ad15165f0a0b6c39300e5016e2d885ad00962d8c02d816d0c6e269a02dc5b10b5a012c5b1805b2f3e2d7202dc5ad0b622d84083859f16961e342bf87ad127e008c48a804b16c6016c2339241165e11a45ab807327ca5d4a02dd31b05364e0cbaa404b8b5a167c2d8857f00b62d2ca5e89450fca06140838b6116be1c4c315951924c601cc02584e904be06245ae8023071e1e8c1b08b1e8313119c2d885ad21f60e3c5978b1f08d24f945ab41858b62016c2d6925702db01445ae405b8b62016c92b805100e60e4c571811f8e020f62058c2750045016e2cf85b10afe016c08f8b2d0bc602c208fc1071a4902c62d8805b0b3e01cc3c38393218e2b7a02dc5b10afe1e3402d80b102da01cc0c28393023d06162d8857f020e1eb44a287e500e624fc48a85ad071e1d142748179030a2ccc58b862b25a60c540118b30830b1004804417980e60e4c00c8ad882db15fc2d8805b016216b403987870726047c3898b3314e24b1208fc787166a29c457340b1820e1e3408f405b8afe041c3c687ad128e23d44c1878d0b6205b402d80730bc61e1c058838f02e7014459040b1a18e2f4202dc5b10afe041c3d6893f11f62cc459a802327e609040398393071e2b6c58b892900b60ebc058898e82db16b42d8954f154201cc00c8ba882672c9c093c38f00e502962f58f550bee4d6cab7407380e62beca6f806780ce2bec039c05128022c0a033c06716020294581813904ae2b5c0098072814b019c35c8b0080cf019c581885900ce1b2c58140678d9a2bc4093813315e6019c13b85f115ea3eaca5e893f11c217ac98e8af680cf049c5788133014a2bf42f88af315ea3eac033412782da2bd40998af30a2a0a5457c8acf127e23242a083e12616049a0b6c133052a2bc457c8d25020e1a9c31b96b315f905362d093ae828b4d1c29392f103823fea0a1d1292d4d04ce8e784072616357c093caf50f1a2bc457c9649023f13b4879411782ba2e9a089d35116e50446b7c866281e74e7c68940e592e20e1a063c7c70ee60e1a055d4f3057501fe28383c08037006c8aa865501c9006e07280ab04ee1bf400d80c70f0a58bc9b9807f127e232494883e11e7e09ac065c2890ac502ae07980cb0dae02ac07240f38036032c9b986d7020e1ecc49f88e11892031c631851701e5032e36b8107018e03943c287272292006c62480c718c6145c2f885bf18ae238c2c194c4818f031c2f58c6c818f031c06580e50272181412b8bb08197176c07286fd2ab9031e07280cb018d0406155839f0715032e38487851e8e58bc1d040c781ca3d1c8aa401b80a231d42f2801b07b23cf437e8bb08037032c088801b0f6e4e2a00dc101022218d406381390b3a4fd43d283ff003504460658c75004617c40884101819631ec0808c7500462ac4088c365271504060658cbb1fb64e2a065c0cb0bd6318a07fc407261503ce8a485be8197032c072c05118e9032e2f88c57018e30ec9e98277020e1ecc49f88e127f9031e3c38ee517121bd40cb40b38f1a10349858c0912b613a423390fa81573d1c5d840a58dfa45b479f407fa132419c60a407387222bba033d5510d4e24fc4a288c9122a1f948758fb50c81017628b818c80971e2c482867a808f31c429140438e963c7a00ac01518860dbc2b18c8e80571c0478540159ab6005401580231aa500ae6ad8127178a10440938f47178900561d28f670f46310c1c78ce506421d241d989d280271b1c4cb40118b720d2c76c400f89ca136c22d400b8f16041c27d87ae800b00147bb8d888007002c8098013091a00448178003086640d400a903309223d5c1e6805300ba001478b800f1f1600d406a80730fda454c0de900701de045429c86990829004e02e80051e2e003c7c58035000600448178433206a035403987f5118a005481984c9086e40e410184f28023003c7c580051e2e) (ReplayFast.packedGroup 6 0xa9c023810f05523f5408585e51336052408b85e5133601440a88d7d0d4e35da0a8c5e51336014415390671966041c2c581510d4e1ec44a388f5043249746ce86111a6905462f28051008e041c05c96a0829305443548149199505460a88ab5025a35da0a8c6a50d4e2ad40a4c12d1af9045e08582a7008e043c1549067057617944cd8cb301b2014455a8317029201bc0b096e70b5a1ec49ef893d10ee0cf417b81170aae0b54289866d07c9045e0b0806f2dce10d422381171f522a8c26594ee82930144833899b19663bcc0a4857f021a51048fb4149854e05a4414894881b30a9c023810f0552042c0fd815f02a205740a4817b20ce17944cd80d926b20ae415e40d983f6419c15d85e5133632cc02382a701b24bc416a86a50d4e2ad46d08d7d1b2227443d842d5a5e217944cd82bd854e014455a8d9d1aee3634b4281d081b310d4223844f1dfe3c0426580d900a22ad43d88317127a4f7c43b81df067a19cc17b9326857717948c2417b83f6052406185e505760ae48c281fb01860a9c079852725e205ec21a844f1e025cf477f80d9099619bc3398f071dee42547f486e51df23bd43a1945903fa36ba15cc5e513360dac90f967d05710aee06181fb054e0aec15e921f05733c0c7f0828105710af615e844f25e203ca15ec3631e190aee2f2899b03f64f440e841498bba266c8fc906702910ae67818fcb087219cc7f841498b5a17740a494411e050aa6833912d1aca008c3538d5c854f02b45b68b67053b1aa406141b18362097a0ffcfc90cee3fba0cfc58928e505e61748227275905b60b6818f17d205ca0b6c17302da2c943678179224205ca0bccb1b164e05b4592817302f207fc58b4179857a2c8c0b68b2502e605e458c804b223d05e6276829d02e617042c08b210c6e1bf4364866107c243ac7bd88cd08ce1f94b8e8a9682db05e40b68b2282f305cc0bc96ad163505e636b817302f22c843588b27054e1c2c9698f470d662c6458b83e105e905e636b860502e6067c58b864702f1067e0b9829d26aa44e458c416d82e61e5c0b68b1d05722c6c28d819f16420aa458b855d1f0e2c6499e8b26833f05b458e82b91636146c31586d7033e2c9c7c38b1708060b520cfcb1b02e6484c0cf87112f962c5a15cc16d163a05ccb408173053a2c841548b170aba11a458c95f707c244549b08713164d05b60b685f916350aa60b98647055105b62ed816d1e7a0a9e36b82a682db176c0b98783164205b456c8ee50b462c5c59384ed0e26170419f8b1900964aaa14ec6a102e60a740259374853b01cc15c818f05760a7459042b985720aec1798b2085eb2c943028f7b02f211a46b48b1c85e718140b9823302f10b563028173295605e215dc17305aa2c9c35182ba85ab0ae4592862916321a840b9948300e62c144918b1b0a2a1dac46795e3294215fcac38b16857b549c0b942b98d420ae49dc8b2685730ae459086a302e60aeea938b228573106c154c2a900e505ce5948173165201cc1c9865515b10aa61c98ad8853b0e4c14e8ad8854f18140bc42a3a2e604e214ec5e11e79009601980248403077c10040cf819e4eaa135c78d12b501ae2f2806a803f00a400f42698036320a12fc7850a6909763ba87c884b71e14677425384322942124d7cd1f45090e01f82b8847b00dc97189d6845f136c1df81b503962982103c38f031d081631593f08407076c63780cb0caa08120edc1db18da1b4406541db83b631a4a93820683b7080c633940103b5080e065820304ee08bc88e8c6e845f08bc4a2823b8f1627aa117c22f040609dc63790670046319c20d80ca840f31bc8338023040e319a117c22f040607fc13b422f840609dc065822f223a319a117cc3311fe08bc11d8c0d047a150cb008014847b18943af87650ece189c63486bd0f325ab489c86bf189e00540398b0b025a56c443c88d3067a4e3c2b3423b86ce44bca0480151dd631a2101d0670196080c633823b18de04ac79989c918d108ee065820318ce08ce79982571f6d080e0118202845f192439d8b112a4e31a202ec8c911c20172103c12b0197032c101d40118dd032e10282030f0a1bf4065813b29be0e8c98f81392162197411e829e8197537c09c8f3f019604ea102cc670f56076a101c019027507be1fc940283cf26f41df81ed0e6d076e0288c6e839314942a341b9a63e0e640d989ed116a0e2a0dbd71305be1f1461c93e283535e8c3b1418f831e33ec833813b189a19541b78d02831f308483380511a06569488f836f0b4e063cb5541a38caa04ea0cfc6c30a024d720c7d653163e322c6768397224621e47fa80150b5e43020c6caeb1716043c5e74185871e2ecc444811f99e62ca40968c9481e703cc08f81fb0b5e31941c7946f19f1047e2d780f318ca56d42d7811f01e6366c2cf804b0b5a15fc3c38a711b1634ac30888ef11e223ec4128c651ad61e1c0cf8cb90bca4b4c09680b91b2605946cc810b065e18a4afd96b081e716bc2d6859f0f0e06347d880f31aea31bc698851b071e340c862946f0bca4b4c10580b91b4615845118dad19861de43c4862908d20c5c1c3829b2a7103ce0c68185023e3ec42d7804b0b5a167c2bf80f30bca3ec43c394810172063c6918d7b1b0651bc1058a230f3e030c6c286a32749063e2fa81a121ca51bc3bc820b144503ce025859f0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c04293ed071e25a41ce837112ca25acae1932b12fe26142d3935312e618943b5422ba23e08ac2d38a748457276cad28977045629743dd83d884570e3c514839d221a281a0edc1ab155e2a340ed838f031e447c2bf839d1416076c1158a790b4216ac00a897b021e2b12115d11f0afe021cb4e85b712f5083e04580851ede3d62103c391131907c60d985db010e022c04280890f8e1dcc7198e371bce137c15d87d901c21d620d5c1ab13ea07241c78a3c83930e8c2fc8a7f0fa2094ca3741ab8f061eec98f418594ee30720aac5e70dfe5f24262809f069104fe70a8e0b0e82386a08fc207040503f62cf85250f0e217c89280fd06d61e8478e8439086e04741fb81c9142244ec1494117a3aa0b9207dc02d0e02191415880fa81fb03f412781c881fb03f496a81c90472217c28c845106c60a4207ec323039103ee379916b0ded037621c844f1f7901fe4df82a280db0e3c1988417021e05ca026c2af003101263338d30808311b43998a4c803f008c84b400f8776038c439400d850a0a04006807f001a0a0400f8273001e01241dc80811f420304020404981c6082c062804192ae01b2007c00d04de09cc142801f001e0a0413e911f089610e402080e3041e222c1fa85632e9e0b041dd924303d626bc39b91990bfe56ac1a5822b07023d4a020c2810781007e006800f050209f488f828504e609bc020970d2332013402487c507760f0479381d503e24e1450e80dd003e18d439b85fb1a3103760118139212e413c8108f6b0d16410a024c04d23325c3483080490046425c7ca96fd15c62cac5c14049a332447cb868049110a5bf200fd70d003e01ec7ca96fd031901f670687c6808301043e287c307822aa41724041809a4664626911f0082007c03d8ea70f8d01060269199189a19ac88f83bb07821eec79381f11512131c215801f16e201ec7ca904f20423f84837804100c203b403e83c3083e227c3fc87d7247a089c7b582db208501f621591ad10ea116a00fc01f0f4a10ba026c5e50099007e03e8405235a099a006c00f050209f488f9095050a03ec014823704da007c00682c305c21c0416f8f330f8a0eec1e080dd037a07c49229199071a2a2426385ff022e036483f813f01f9045e7c88f8f1f2a3df47bc808905d201ec0f08061243e450422580db1f2503f67cb907f1fc60554093811e803f0a0407e400d803e0a140078281223e0034011919901fa06147ca811720fd061684b89df0219003600f8285212a003c140827d223e0034a50820f030a3e5c7c88f8f1f120b14425418581b206341659022801b007c1429095001e0a0413e911f2e1a00340c280d901fb03f41dd418580e23db48289045278a0e5207ec0fb04da0a041e080e303d61a7c062400d8b263e447c78f89001a2e2c0668850803f03ec11c8029050a4254007828104fa447caea801f03561854a8a87c507760f0494180fd2c2249b433c85f92de503f67ca96c7031903ee1408f1880930634024404d8ab2013453440a983da4162024cadd1f29003e14083c101f60124140827d223e457407181c7050a02a407e8a3b024a47c433485250a5246640dd820b005e09bc1368235018a0e3416f800f15c20614866822a830b0b7c4448071008e0a9c0a4818481530a1414081c701c6457413e80a9276a082c0148f192332447c91982730cf20314215856300fe5d3c3cf87370c3a552c26c82df1ea608aa054c28101c617942a8844b04fa4a0c07d8285038e082c054826f04da08e411a80c507760b7c8cc8787223e4c8c85687810f9608ac0388393008d08ae88f8f81045630040118bf481f701243bf823701f6515402480fb0152049215ecbdd00462f5215dc97107110a8e78281631f5905b61c7816c832f14c49dd4169839e4e1c397415185be46fc14940a5827e2af4052413f827e1eac0828151075a05a409c839304ae44420b4cf47072644420a8c0231dbe029209fcc61014b04fc0b4857f02a202940b38bd1158d029652c85dd054653a479e865f23ee015405241518afe1eac086964905460e4c12b8f80814b2f44052413f827e2d4413b839302a2162c0b38bd882a3059c573413f82a2059c0a8813f0e7619240b490df0e1e29620a8c7ab0576592401181690afe05447d79383046a102a09fc169032e3d9409f81970bdd0aee6628f8085731e8cacb83af270607cc3a387d0832f18a43d581690afe041c2ee8197150a1ebc855893f127a23ec326832d04d1065e011857f0bee4824287416982d205ee0288d4082d31eac3758fab04ae0e4c5e04151871e2d0a06cc10b054e011c08782a901b2045c0a881690bca266c6c281d1034205ec6d785f51b3651d4499417b8bca266c0e893d102f505a615485e51336030c15386a303a206849e881691b4605ee8fc85ad1eaa112c39741698bca266c06186a31af60a9c2fa8d9325e2419c0b48cc882a30a9c0858047021e036408b82a9054e030c023815102f636dc31382190bca266c6c283171b5e065c20482b91b3624cc29385e5036608544d542b9abd602cc2de8794832f155c97885130f2a366a0bdc0c3055217944cd82a70d4635ec10c8da30b1205a497881971b2505a62c480c30d46011c1f084011a6a184427688ef11e222cc1c788d5092e342cb2a846727ca364a0a8c15120ce33220a8c0c30d46419c668411781b2) (q (ReplayFast.packedGroup 6 0xb2474940ff83d226da07ad28b2751032e1538355262e092435180c2818f031c829874320f9031e39e873f209902f63cb8a7f0a3d02ce2ec924c81573424501408789b24eda02dcd411af5012e03980ab00b6021c0598527071e05cca96804b0c6102ce0558b73010e02cc5ad811300b601cc1c9838f15d605cc07e85e51e7a0ae45aa8b6b162a146c5f79092810f016c2f1878700e6431c099405b80b602f405085e7010e119c97b83c9041601cc0b681310e1a179c1d1932d04aa13640d340bd810e119c0558113024e05cc639952c810f016c0438b75017a0a6c5a380ab16e6031c5b5931b122e23f44a994a11671031e38380ab0fc6282436280290cfa1d5c27e939d23f9021e0558b73017a0a6c02d80b3168e2d940398087122e246c47e88b9071e05cc06382ab2a462dac06589251671032e2f3870d184e559c120820b277a0f847dc40c781662d94046932b2f1d021e0558b73263659440438b6a817b016c7998073071e05cc5a380ab16e62dac31483a323620e2c3bc81a10fa21c44b4b81b316b502ce0b3805a815701cc1c9838f15d605cc045c3a323b60accaed8099071607cc39840898bd617e41a540878256030a042c0850166419c0118a0f0f1e021c05e8f430f5d021e04380b3046a0216043808513de02cc32a89fc810b031c05986c721e23efc32a80cb010a041c833930b0d7642e421991b311063fa41074085a1e202cc32a80cb1f7e1b1c0458085011202acb988f5d15fe3dc2055cfbf21e2136c38186c72baa02cc32a80c7011602241fe93b9091602ac82440cb8d8e02cc0458085276604e45a6849f23663dc2043c0b3017a032c8338023018e021c3d887af0d42041c35386d7110603d407f8a9102220db40418393135a2af454f8b9d0b1a29f4531813d14823112088ca0f016625fc85b909d0b222a7c53e884514c503fe05e80b301961ebc35388830f62062408387850c7a15fc34980ff0f4a10b40cb40ff8166032c05e87af01fe1a9c44190670f62008c07a812b02220e4c4d04111819602f405987b120ce42742c3858312de087c00a40f58166041c31e86a10f7e278caea80f50f0a03fc08881ef138a273c4e1858313a9032e059878f0196419c4e040cb81661e2c441878d0f1e1d840638087011602241c79067140e28144fc83a32a36171c388872d020e5a2450b40c78166419c01180c7017a032c55d8a1b0f1e046c0c4c0b30dfa219a08dc0b320ce031c0658a1b0f1e008c55d8785017a175455590b70f621ebc4c2858d023629ba065c0b3017a032c11d8882819717e40599067004602f40658a7d213a2b3c4bf821f153d032e06587bb016628d4128825903de250412d40cb8166419c01180cb13c61efc3c2931e81eb02cc9d98257040d032e05990670046032c05986551501031e83380bd0166008c0638a0f0f1e03d40838f390d762a7c7d390b712fd03d63d780b2818f1e14381931e817b24fc05e80f5046e031c0c481ab0166008c48a932f10aa08aa0d5c0b311be008a0c4c0870116021404481db2942176c0d987bb0f8e379c0f887731c6e38cc26f917117c621744b882d92e25031e49f88e10166021c0458189018e41d401181ab1521062649f88e1122a02cc0c482670472008a133c08701122a4455b95dd148e42943b293e68473245499790750455032e1c78a30818f2384043808b018e08e41c780ca84732384512838f018d08de059823580a22aea07ac0f5127e245445980b3046a1954009423593de27f4385808b010a02247a3952f14a62b2c24d86e107c218aca01888281eb1e1449f88e1010e022c07a8a390e06170c98f8a2881eb1e1449f838f0f7e2384043808b0b864c7c4ed40cba63228a2063c087011608da05ec93f11c222cc05980870116419c01180bd0586032c52080c71e7a03d4a97823507b235a41c7823681eb2384459808b010a08e454a85eb0bb203d211cc08701164c642e2851b14d603f454140c78586290455b89e3071e28c41d191db05660e2c0e280c681eb2a9c9958a4e8197245404580890dc2594499a87650ece220c38880b3004623844408087011602243cf87d1072e0e8c2e3837d145235a451840bd8166008c49f8915011202f4b28933511061c4406589ad07221e7ca908a308197245404496511106553c05981390482245499a87110112594444180cb131a1e7c1c787d10746264a065c915266a22cc42d808b010a022416b8741072612644e540bd817a4bd44da40bd8166008c06589ad148224fc4708087011602f42e189a4817b1e1449f88b3017a266499c85d5135102f63c280bc81970e4c0598023127e23844598087011602144f187bf0f0a0e444e2962f01964cac4e580f50b86276a11bc9cf2632276a11ac7851e8e58bc5109339031d08ae68f8a3683b728c41c789e283574c6453140b381662fa44fa81ab071e0e8c51e41aba36e02ce0d581db016608ac4c482352c6e28f211ac1ab03b602cc1c789f48457076c0d580b3153627d43dd822b07b229ca115c10f0b1e2b12059d11f2b4a08ac11a80b30b5e25ba059c235046e0e3c88f808b0b5e169c5128a5b073a02cc5004237a23e16bc4e742358f7608d403982371396179c9b74237a23e15fc04580872b86278c2d38f1313aa02cc4e042358116021c98c88e5116e238c465911f0afe445c1f088e70a2e) (ReplayFast.packedGroup 6 0x1eac02e8b9d07260af200fd067004608441b69625158d005600a802b09b2019c4f8801e80cf179c21182150165007e83380150e020f640a3801f0056028c1d184e9004600fc277934b00cd0056015814720ce008c01f801513e2027408384e909b2180c07e94a5022d019e999811e80bb303c62e8c512caa019a00ac02b09d200fc77282550eda0afc00a8211155a50cc9c04015a0ce008c0a38fb1020e00fc04e87b3127e251c47a86091b0e017400a402b828e419c011803f0056028c08380e903f6084410a809d021259fc07d895f116203f4a4e940f022f080c6c38d2d16ba367c900801481f700fc0a3802b021259fc3889067014603a4108809d042a07ec08380230f561db43c487a10f3e3b943d6893f128a24f44a389150fca234447a81b71a6603ec6c38d2d040a367a084d067028e00ac05180e90422027410a81fb020e008c01f87ab2c1a06dc3b687a10f3e1ecc772893f127a251c48a88d111ea03ec6c38da11a5a367c9a28d9c81f703ec5498b691b2259546bc40fb8c222d0464e40e980560efa051c3bf0e020f640a3803f042208543988129011b1f44b3f847d04b900ae161814720ce008c3d5808d042208541db80a30e020f644d7873100820eb4263802b14be16e40e581bf209e3f848088abf21023d7c03081e105de0482051c08d074608440839067028e02743d9894711ea07ec051409d814a03f400f408d8746051c8338023007e03a405b8117011a02840db809d005617fc9b880a50f6224fc45988e102d20e3c66d8d06805702e43b7802a813b045c04e80a101d202dc833803f0f8a07140e681ad008203ec4f3814b021200ae26f802a835b03a405b81b7022e028404683a313e217940a39067004600fc00f81ac81f703ec0d841b7933a550a0d6c1070f6624fc45981ad071e05a60b48202835b32346118cf519ce2c843c7913682d3317400d8277258230d208bc0e9016e0e8c1d3803f1e9205a40e781ad0f8a4fdc172811722ce01540d8c47d005d06b6074803f07463d242f285e70f8a48ec1e082e5050e0a248824169807e0e8c7a4814720ce008c3d581c30bca1f141d183a707824fdc17291670082279c14385b902d25f0a074c03f135e0f0404c80e9050e06da0a3c16720ce008c8db83a3158d02163608bbc807f072401f906700462b1c2fc8085007e419c01185fb0bb607242f58147077e0f041d387cd135e026492785cf023e06b4b8987c120ad06b6052937101320a1c07484e92665051e0fd85f9010a0294083803f20ce008c9b887ad128e23d40e485eb0147182c08f40858bb617f42fd8085014602ce380932d0e620ce2051c1c9007e419c044c023158d02160e4803f042a0efc1d28023010a1c045634085842a0efc3e785db0bf207242f583d9263e1dbc37886f306a6493c87f821b2d5100fe059803f0caa02240d68084811302cc09c906704a200fc04186cd06da3cba01fd06701461e1498f865f261600fc3d585db0112196c2f594df0dfa17e42dc86391ad206b40a393a9003257d4324825904a20cac0d885eb037607cc14387cd077506eeac19134837317e42dc40b38f0a02ca051c785016604e201fc03f1e1e04e201fc5d71e7a1e142f5803f0f8e1bf400c403f8bae1e1401f95cf23e100fe50685270b3e0474a6f85d70d9a153cae5979f0f0a0944833803f06560a1c4f9825f0f9a17ac2fd83bf1b7206ecbbe845e807f14e432a87850c9217aca6f931f1e4e104c09c80a30cbe1bf432d8981261618e48a183c3208a41a47b6803f07e2226443490e120a105961b28358809b04b42c4861111e2209443d88d502ca448cb2a810b072e06e4026413183be0bb4100883b026107ce8458f23210e1194a46935b1ee502ae101898327a9021610d80aa8077021401d41f1810a1d6a0f7c0850e45076e0428fa48357021442b41a7810a45820cbc08523d90626042929a82db02143e9413d810a2032098c0851011049e0429194824302148bc411382263a9a009c12700260484a008d9a82431b4c0938013024250043838b9e8243049c00986b924c24dfcba6888d153a0482009c131027a1b149dc816d002604cc104417380664d320b6c7030d8a4dfc3f18f3d2e6a19f49b489af045e282209eca2f144e419c0118c5d071e33d2098d0670046364463183930caa2f9a093c131009a049c09e8655071e014467a413d874646dc1d1873b027a1f440f390750046022c11f8c8124b251bc79980fd03f6361c9a589791a9904f683a802301161de43d0879f2362029414d86551b1e46bc6c6404d8262049ca00813d1b3205b467c83a31732013483a8cb9062e05cc3bb87790f121e843cf91b101860a6c3159651122e24644c580f3081d05ce5cc8d8b057e095469584ed02e623ec15f82551a560ca41d187d128de079c4af8633018603f46c98d5124a105ce4778b0d0c1905b61c78126827b022c7c14131824e500409881332b6a0e8c3758251077e0a7c80f926c82670e4c9f4413197c2419c01195b4824f5004632812700a23172093d06718ca537c618813118161e3c3d7894711ea049c10189f1142601ca093c12716fe0864a378c1e824f419c32a81268263041c35486a70262317462f954f0f3e295a098c1070d4e1cb462f41278046317208dc11b059a0b4c73e411b9ca60b2472a41138a763832088cdf71d06))) (q (ReplayFast.packedGroup 6 0xa9c025842d02f501e60848865234a01e4981815b1c490426069830a81e702ec3e187850f0e1f04079843d2eee377c74d803901a604242b4827b1cf20bac98087f310d20db48b780f482130424086c36d01750426079843d08763b646ef81610f0603ee005804a81e702ec3e187c101e603ec2308e9b1d7a3b1c01c83c5021a15a40848e2d02fe09ec08b87ed2601045e74d80d31d8e1f0c3c38e79254e3b7408b8e8924e64e5c19980eb24925bd4b4741178f0603fc0058e4d02ba012a086ce9b01a61e143c3827b031603d473c93a905864c0407587ed272e1fe4744808f05b237fa084cec7021209ec73c410982a63a6c06993910fd645d40768b0925da3b743e78eb282031dbc3b6938c81f70a2405d40f381760a246ef40c18f0a1e1c1e7849f082902ee06087850f82374474f80f304fe08b47548fd908663a8422380bb0cd619bc7ea8eab09b60c1439c80fb2ef649ec17140fb9d4e0b0c6e88e8d01a61dbc3e08ea30dee0b646f880331016161449d40bb9d3e10cc7508e8d01a61f0c3c287870f8202ecbdc83cf1d461fa4a66807d114e55a43fa814f00f102ee74680d31d3e127c05d93e11d4503ce0608e9f08920a5a074c2eb02824c02066c76d1a1903064ff87c30f0a1e1c3e08e8d1ba23aac177803901820a5c754822d0e7e4c0c7f587eb0586227451684b12f8237c403e8ea10592135c21d8e7f1d4e0bf429f8161130e2d12060cdd113fe09fc001843d1d1a034c75592a71d4102f60ee81a681773a7c25a8df0816f00e401b8e5a81670eb49a740ab8f9e3aaa051c175088a11640c08e231d423a9c2af811280231e0c3c38010813b053c6ef893b1bfd026e6ef93db1bfd0236453813c80a31e143c38051212d01b61c9884a809b372c6eb86771bc101260958f330c9e030a021c0cd138d00fe1418ea6804f0c9c91b401f801a51ba00dc0190a3d00361d1945104325004002800b001a006c01383a304a61f4200dc0fd003100360068005074617e4b37951b0e221e84b06801903da50040fd800b042a289c83a82bf13a6079c45881b500921dcc3be8101148606840de86752ce6109c5d5801307c215fcb198d671a360aa405d400da802002c025835b074600140fd8a2704a61f443bc879f14fe43944c5804903421e9c0094005800a1e7c39687d1076e08543cf872d0fa20e8c7958a18800b07ec005800506de0d8c1b683b7009600fc10a821904161cc43e8876d003e003400d838f19e6022cacc401b83f600141b7836300160db4025803f04320edc10a820b0e621f443b6801f001a006c6688cc3194a162430888ef11920e3c4b08c95195a009e53f806714a9006e002800b076e085410587310fa2006c2ed85fb016602f200dc00506de002c1b6804b025a07ec1b180c3007e08641db821504161cc43e8876d003e00343ba8a5f2196023492c90cd09c61c0400d9095004e0e4c239402783fe3ff2006c00b18b2305c0068c3c803f1bec34e808c801b080c005826909da067c3b4851b009a004c28f8701263d001600282150bf62862002c03f043200143d183a512bd0016002820b042a1cc2002c211007e297c005801f0096001410c8067004e071c1a6828b08ae1144222800d0dd2487c1ad4027842200fc00f800b000a030c2b18043004e4d9421e8437149230f41c78ce08087002c13f806c804f297c005804b0432019c2b1802700860a2c036c1350a3d019e07985b8807f0854020401f8daa001200ac6770005001600587b90186005483383bb074e0ea463580e3135e1cc48ee827909c6001200ac00b0f72005200dc37f0df100562b1851e8017005432a801529be006c01f801f001602dc06082ce8017007c0338015003604e40058785007e01b41d48221013617c42f0962f2ade488c32d865f2e1a4d6c22f83d725ad026e00a863500da26bc09c800b0d6e3c9c13d87cf0d2d01b68db801a80cf005400d878502c9006e01f80150272007c959800b0f0a02741d2801b0dfa18dc9348bcb244d006e01f809d074a007c00a8139048227c43e78fbf00ce4d8c8e7810701361ecc49f894711ea01b4055801a80db21bc3d5806d062e2dda033c015013a1f3c4f8803f074a007c3c2800b00ce041c1d3813925661eac4d78b7b149a138c052954b29ea028c1ec85b90d9a412c8459091207a422411483cb0e99028e12c82510f8a196c32f865708b616e44958554813b005400f800b007e1f441df89f103f6082c10a895f0e62473c083809b293a068a04dc295071e091a00fc00b07461f445cc801904c251bc10a80a88017002c3e691b68017007c00a94df0272002c37e8775007e49a4959922704c6554c3e5921a803f005400586fd0f0a1f1c3bc90e5037e51ba005c1070f420054005979f0f461e7c01f94df00322ddc962813b082e007c13b93d501360e440c2409b96fe2df4234826a803f041c099838f062e0e4c28b94ad175d002e3cf92c5002a537c0054015aee6051c8338023002a007c9e740679796122200fc01f0dfe44040a3803f00ce0e8c1df821500b9019e00f85e70dfe44040a3803f00ba085404d8f49137901760208bed0c05007e8338023003e0054563401f802a007c0a3803f0746288c015c9bd0081007e3d090670046051c00f810d0f121ec449e88d1003e1e843bc814720ce008c01f8ac721ca0684b5e802317c2) (q (ReplayFast.packedGroup 6 0x3a0474183c5083e134c3e78e8a817f397472d83c5083e134c3e78e66816b227402f8227017e3a4c74883c52a1e05b42ad855f01d638841a8982c80ff3a6c73280d3006e01fa04dc05702520144032843d08663a6c732804501a601fe03a87eb0fda45a43fc97871cf20c0c7328e9b16f6038491e8dfe80af019402b8433008a04a421e8e9b01a601d43f688410fd6213c33580511cca3a6c9078293212a3bb47448223058a02d202bc12900ca1f0c3e0812d1d3639942308ec701a600dc03f855b0a76202c2b48ecf00ae030203fc12d00ca19ac02884611cca3a6c3e0920f05264254776830305c23a240149235272646cc162982d091a07ac03f809a825b19ac02880650f0a1e0c3c387c1025a04cc1a580b3020a04d4147836900460e4c95282e505c2038417f8b7a826b0c0c1418135033a039c0f580c4826b07d4847835100524abc0cd4133825a019402884490f9e1db43b8855b0afa14ec09a82830266441a09ac28f23a6384c7038e111c12464470d413380a2140c4d7412d80a2142c4d7412980a21f3c6ef843d025202dc02641299bbe1e0c36080798016030a028c07900a2114c6ef41179bbe02de1418dd080a301e4028876f0eda045c21d84530d3656ac74d830501a649c43f9886910ea02dc726411f9d265e1c739411780f201942298e6480f3014403280790d82399203cc05100f21b046ef4079822e014403c86c11d8d01e601b8051022e19ac3b7876d023e112474d8eb30d3656ac0698079060a01d407387eb113a0dfca668ece823f014408b928680ef01d49cc8077019238fc0b081c71c1504661129452822f0144032843d085a045c3ce8010822f186c1df410d82324e9a080ce911d2639548c88e6a8193034c0648dee817f034c03a87ed10821fac42782c5044e02d6125817880a3136403280b5008a014475e8ddf1d36399475980d305da02fc073861b0a22123403a87eb0fda469444e888f0ff2221c9d38dff1f3e3b3c1e383ed020215fc21d8ec713d22044a6690bd03ca078c3c8969a82031f0c3e08ed90a7e03ce0e38568817f014474d8ddf00ca399406980b5008a393403a87f310d20a4c05bce9b1d660bb43b9950b230e010c74482c31bfe0bf44dc80e1010e0e22028c051077d01767318ddd1d623b1472580d305da077c03a81970fe6134c26788691db63b34a85927b1d0d0146229843d00ca02d402288750c36446424680511d223a4c6e78e9900ba382c0e38def01924b447e8405d82c22402028c43d00ca02d4022805d00a2397202ec065016a011405b80d300ea1fb43fc88750c3644642468453087a4e9c05f8ec500ba37da05fc065016a0114028405d8142017205bc43d00ca02d402280511bad011605b8dd5008a3722028c8750c3644642468453016a01940288dc91cb6398c06980750fda1fe444395631c0e024405dc1c71bd1014643a861b2232123417380e708a602d405d80511f3e028402e8ddd1d763b34069807510221fac2ad888f24b216ec85e405d8c3621d488c81ed01ce002c3c18785063e1e1c3b78783254a091408285f900ba006a028c48d0f06114c03287c30f0e1f0417284c31bea36fc6fe83c501a601d43f6888707de014495282c5048a37b4082927b08d90146028802306d237c205dd3a70ffe21a402140b5886611240328ddf1d3639947598ec701a600dc03c88750c36446403a848d096a1fb46ff87f9274d01e66ef80371d360bb472681df00f2133c767977b2e7237fa03ccddf1d36034c0cb40658f0a1dbc3b687830f8202ec03c805908660304144827b0d36002c06180e900ca0ec437b82ad00d31f3c994406580f210cc05d828904f61e0c3b6876f0d36002c06180e909b61e143c38739017e019422380b50ce6375c762836d02020a9c0658e1302b617c40348e26816b01e405d827b0eda0a243b784330d361e143c18065088e002c06180e909b61ce405f87871b9639dc1b68101054e032c07f815b0be201a470f4065817601e413d876d05121dbc219869b0f06002c06180e909b61ce41838301016a1f046ef8eb300ca144425a82e3003501962238ed91d36034c02c84331d8e030476784cf00ca186c7268163026103a6bd997ba80f3043405d80f300f21a843b7876d0f0603a46eb827b0d36045c6e541018d421e143c1810101b103a60748eb70d421dbc3b6878304f61a6c73881178016042633980c281d31a843e187850f061e1c080827b01b2011c00580c301fe4ea407a80f905864ec407440ff9c2619cc70440e98ee61e0c06197b309b60aec0748e930ce639aa074c7850f06034c98187f310d20c4c35194fa80f301e407980bb0f0a1e1c21d8ddd1d323aec06993030fe621a40748e1704f603d473b82c305d60c2a074c0390f0a1e0c06c866b085a03a4715815301f503a674c87c304f62dc473b833301d101e607986a101761e0c3c3857f08c2042403c8dd501fe370429d815f29e208646e340ff9b9e1e143c3827b275203d46e580f705860bac6e181591b8e071cabc8dbe80f304243c2878702b603fc13d93a901ea03dc1618e211c3e0bac03c40ff8212058c0b0815b0f061e1c7088e031c0a09ec1db8e0901fe186c1a540ff83d2045c3c287730f061e1c21680cb008e3f5406184ff0ce234d470d838f07ce03fc1c38d0a822f419c9bb842d029504263c287830f0e) (ReplayFast.packedGroup 6 0x602c3f9827511b6019201fc0091b9e008474b80d50d4219ac3e0873d1d3a1a44749845f007e09ec72a980b006e1fb498787f91d2a5dec6f782e500ae026c04740578dda43f201fce8d001319ac010803f00121cfc3a18ed70d2200843508ec308be2cec029803724e24c3c3f68ecb0ff25dec91e8dfa801300fc335802104ea015c177806904f6019459d866b121223ac44e87f500ea49c400480531cce24bc3488e5c80d3015c177866b007e008413a8ea500d23aac48488eb0d2222743fa8ea1300e002449740578cd600fc010827500ad01a6335806480af2cec02b80658d5e008c3554057921a47ba029ce6104f63a9201fc0211bb61d0c335803f001637740108ddb0e861e143c187c10d5e36dc484889d1ba209ec6e4809d280a10d41728dd700a35deca668dd8807f1a8401087c30f061e1c2bf8463238e10ac6a282f11f8a087413980c480431e143c1878700ca00fc350806900a611840108dcf1bba027414980510d0210b46f0873f26fa36da028c065007e1a840348053004237746e7809d05261e143c18787001636dc39f8de1060a3ca402b80ca804301a401f86a100a6118403280450f0a1e0c3c380511d323954748864b00ee1fcc46d8299052601b401085f106da032a010ce550c96135c3c287830f0e1f049b2843101663a5401084ff0a1652346f7805d234501b635084610f0a1dbc3c187870f8219ac3408429085a09cc35680b310e2041c27f86f10bda3f32028c03f0d420194149805100ca014c02280d3007e01d43f988db00d21a8423087850ede1e0c3c387c100da19ac340842d010e1cfc7338ebf0c961ab405981071a8213fc37986f121760bf41098f4c810f19ac35780b10d5501b601f80650f061e1402387c100ba002c170806c80ff1a8c14e405da0ce4252028c06500a60114069803f00ea1fcc46d886900d21a842308e631d76192c02e8ecd00a201fc043873f1db641dc93d86d724723a1a043c68f20ce4254743407f8cd61a04355873f1db5017603280691cc600fc0298ebb0c961a84a468dfd01c2017414982fd0fb63a1a02ec87516f60efa029c069007e0194219805100fe014c7318ddd1d323b1401b93010fd622740438ecd079631fc9c4866b10ea3b6c3e7805c810f5dec24f80be80a700fc219805100fe02d402980c1246a021c06680d110ea38fa043c065019200fc21980e10f0a1e1c060923b246a014c05a805100fe034c0738037015a043426c80870aca1442086c0e10f0e55140e3814f1c8a1f9c5bd8eac81cf034c070805f086601fc3c38e5d099e02b401a8e072a8a071c0a78e3b02622dec72c40c9818248d402980b500ca00fc219805100fe032406680e71cba37a401980ac81cf032491a807f006e4c043f687f9015a48f46fb40ad8d421e143c18c7f101619ac7ea82790b0a440c05640cd80ca00fc028807f0d423a4c72a803710164c3c2af866b1c422ee413c40c180a602d4032803f0866014403f80690d421e143c18787091a13fc27c84b5272603240ec80c11d26395401b880b261e156c17886a30165030606480c11cba37a42678033032e0bbc1768e670f9e3962060c03726021fac3f6888f0ff24e9c6fb8c7f099e0f2c335866f08e227747004053816a0194029848d093e12d472f8e95021a37e2029c0b500ca00fc219805100fe1e143c380c101c25dec0298ec11cbe3a5420a803726020f0c3f587f1113a20ec9c48ed109b614440628605042e07649258e46818302d4032803f0866014403f80c9017e397c74a8df924e2472491e40bf8f861e143c383cf017d02d601f843300a201fc3e187850f0e02d46ec83cf2ef6127c05fc0c10bd248a44d181d680ff1a843b7876d060a1a5403f40b5816a373c26c80bf01c246cc28880c50586181410b8dc70dbe07e46e940bf816a48d42198dd700ca37246e78051007e1a843c187870f820b946df82d3247a1fec8c994cd12ce19ac2ad827922062f0205ac4331bae0f2c26784d900ca37246e78051007e123425a8dbf274e1fec3fb9193111e4e24a6684711bc219ac36b83050e7102963258e3a813b37243258dd48137046c6f78de9058a37b203fc26d04e20332034c43b00a200fc35080650ede1f0430b80690532026c17e82e10de601fa04dc6a10eda1dbc34a87850f061f0404d834316f6425407082e10de6041c061884b023604443378e0081371db43e8407f8f06041c00d406980a20c140344057807e1a84032836d0531014601f86a100ca0a4a01fc06500a200fc21d844708a6011475e8ddf1d363b1c98087eb113a015c2ad92b109a61f3c76e4057807e114c6ef80651d363994069843b1d8e01443c187870c2e1f3c2dc8edd254e39e41818b7b01c202741698dfe807f1364028806500ae3b647318449087a3aec03f803f1ced01fe76291910f9e3b6a02bc12900a2019402b809b00fe112402280b5017e039c09687c105c222748b4813302321e0c3c39787023e39c4734950f24720b142ad86d71a92186c0528bf2826739448c78e52817f04cc3f5889d22d202fc09c81199d2639ac74883c5023104e6bc3811f1ce20f1420f84d3026b1f3c73d40b580ca01440948057013601fc2248045016a0a0c0738e4101a2058c7508e9f25f6134c0554133a7324c0471f40e781ce240a05ac0b5025b1fac9808076816b112444e80bf016a)))) (q (q (ReplayFast.packedGroup 6 0x846e387c30f061e1c01e8dd7088237740cc86230af20bc201ec0230042376c0048dcb00c6009406d84cb178e00ec45f8dd32fee1f3c6f040238042376c0008dd50046376424787c10f8612ec01287431bbe1d046f08dd1051237240228dc1007a333a022c7850f061e1c1978c35007f002cbaf403d9b9200940048dcb038e48446df4023804a00846ed87431bbe1b043a08de100021f0c3c187870f8249ec6e6803d1b920b84162803f098a008c0228dd708824d946ee855b15ba14ec31181c71b8101163e080010f86008401f84c5004a376c3a18ddf0d821d046f0927b1b9a13840048dcb00c6036c265804501be071c0818dc11ba606f4b6b8dc4808b00046ea83c50042376c26580230f821f0c01f84c5004a1d0c6ef86c10e82378493d8dcd007a3724162800905c201146e5822905d6018c06d878700a23704b4681c101d603dc77881a680a31e0c3c3804f80160632011c001007a0114004828f1b9600940108ddb0e86377c36087411bc249ec6e682291baa0bac03180db004611040c5819102fe375c6e08dc71b86132c1e280ed0179008e004803d051e0da401f80250042376c3a18ddf0d821d046f0927b1b9a372416287c105c200043e187850f061e1c6ee87e11a92156c29d8dc10306188c952802317d500fe01e8dc900120a3c01280211bb61d0c6ef86c10e82378493d8dcd09c2000406d87830f0e0db41e986d7090e560c2f581b908b900f601280211bb61d0cbc140018042376c01280010e86013c6ef4001804a00f402c803f1b7e01440048dcb05d600846ed80db0f0a1e1c18688630ff2014c1278001091a124491d89d91bb100063e0803f0042376c01280db007a36fc02c80510012372c175830d10c61fe443588c500a60b8c515809327f213240008de11bb219ac93d40538f0a1e1c7f3848d012901463c282c305920de46e6403f807a5e0c01f80211bb65dec6ec84c9007a00940048dcb05d6036c3c287870e8628ac186848d10ca5ee48c983cd1bae19cca66404faf0200f201fc03d00b200943c282c306f20b1c6e6403d804200940048dcb05d6018c6ed80db0f861e0c3c38293089a10dc6ee8dd7099600f401f804f0ab6157c2548dc303d208c2027d77b1bb237743c3853b12ce37048c995450382071c09380f71de1013645882e0807f37740048dc91b96009401087c30eda1e0c3c387c10ee20b946df82d312ba2b745e089d70c46156c19990552f6100f60048293086e013c0268dcb1bae19dc0108ddb089a0a3c36086a11b920f8401282eb01b600fc233977b24f63b846df8dcd007a4744112919b108201b4152403f86d200846ed84cb1bba00940048dcb05d6018c06d8dd90796014429d92df1b82464c0c18171007e049a028cddd0f861dc42ad855f1b8605dc9c381f709ce188c25e404f80120a4c21b8dd71b96372411280252f0a3c544268dbf114e0142012c0211d2e373c59d804f0fe220ec3c18053004a3a3407d818b02e2060c74c8e21213638fa012c0211d2e373c59d805300ae37bc02787ed0ff242bc01280cf1d2212343288e9480af008474b8dcf001239ac59d805706da3a3202bc0530f06012c7058035009e1fc441d87ed22a61fac8ba91a500be015c71094dd01da3a3c08a805d00ca3154b2b8e35037a38fa032ce990f0e1e0c746855b0b721814a5a83b71c7d01762c1853a80af382c02b93d113f6156c29d8e9880af3a34705882b1c6a5c2407780df03d20edc74781e3257a076c73e88b11d39014e02787ed0ff2053c74680531c1605840a98e991c420d8c4504053829e1e143c3956900a637bc019925f01223a4424685e880a7053c3c3968d038e03dc71f81571c41013e3c2878707b63a449388fd100ea477c72a8def006a053c70580f52ad202842f4403f9b8607746e34029801200846ed8e751d2e398459d82a12f0d0026004802100523a5c02b8053007e0b140278e84807f00840048029007e3b5402b827b0f8201c402e82e080af00840148ea4807f0a0c7524029807e002402b806500d200a4027c363212900a6141809b00ee00a41b687850f061e1c15380d91c0e071c02781251c7603dc0ab8e1c8053419c00587830f0a011c1228db70e861cf474e830504f200a41b687850f061e1c06c968d1c1501de74d8e65058a3a22034c0650506015c010803f167600243e08363212a0b840388e9b1cca01a474440718f0a1e0c005884a80cb015c010803f16760024ba2909500ca3a3472b8e7f00d349c417487f310d250a2032c05700125d1484a8e571d1a0b1473f4057a0ce09ec116827f00123cba01fc03f04f6374201fc009016e377c00587830f0a373c0108ddb0e8636dc568804701b61f0414c8dc9013a501412282e505c25dec84a8dd9241e0d1c2648dd31b860bb40f281208013002408b86c10042015c01f80090cd61f0476a80711dba1a44763845f1d5209ec0324057807e0024010806900ae1a143488ed51dba01c60388e6504f63aa2038c0370e820bbc1688fea80af00840348b3b04de00fc004866b0f0a1b0476a8ec72b56117c265871107c23f649868e65006e4c043f587ed113a2104a668ecf2ef6015c7448071247201b69b0824c80d3002408b406585ca3994bbd803726023b3c90e918c807f00243608e9a801300fc004827b1d1900fe01f80091b9e008474b866b1caa) (q (ReplayFast.packedGroup 6 0x20430087c105ca1e0c0f688731162026c8db8adc802f1e0c005800700961e143c38017003a00840118e070c96358412485850be2016a011c1c7199d008600087c30f0e1f042b481c702de39340ac8e2c802f00043e1876d0f061e1c3e0844b002e15a40e393b502de0374254401d80021e1c70881c702de390c0ac8e24802f000400182810afe002c3e187850ede1db43c187870f82112c21c875d0d36032c0618623038e03fa008c28d1db1003e0c38e16800700043c187871d1a000c0078ea900221154221844f1d4a3a8474f80db0e86020c2dc855b214622948c98869117e2f1c24684951be25c341618312802300040418ea7001e3aa400087850eda1e0c3c387710696156c08993b501ee15f4919843f2b8e032a007c0010eda1e0c3c38771088a116475380070696156c2be811301ee4ed2003c0830001000e4ff8ea51d1a00043e187830f0e1f040018ea9088a11642288ea10c463f147538e9f01c6028c4588e7f0016012c5598df1038e0a2c03e8e5705c20b140c640039d1a27fc75297590c0a00043c287830e86001c221844f1d423a7c344800304fa395c325800b1b6d001e4ff80010f86003c311400180021db43e08007002e1f443a8872b0021005e00087c10f9e4672008ca8f077d00263c187870a120d2a003d797000300041b680228003008c003802100022cec01280090022005c01a80750fe621a40148b3b006a01d43f98869003a38f471d82eb006500763c1801c80530a2401487431c9a39e40ae82eb2f1201ca014c7831c9200760ae80fa802f004401180070042000401280090f0e005c144801d1c9238549d480f71c5207740ab8ae4803b1f0c3c287870f821d0c3a08e4d0ad239e476e93a901ea559c07b80991c5a532c4398eb2802f004401180070042000401280170e822cec00e8ccf1ccd00763e192710fe220ec1df850d003a029c3e78e4e803b1f3c71740178f8639247308037077e14343ea8e288023000401280090042004473a801d1c2a005c0e38e61242237ea00ec01d004a008400480111cea0bac011800116761e143c1803501b201d476a87eb0fe60a2441588691cc200a411e8793076e010c7578dfb066a06f471c80ef03c606240cb81a50c5a11ac29092dc803b008400480110ede1e0c3c38085043216e41a58ed2802f2cec3c2878701ea071c161803b1bf50046003802500121dbc3a18017010a1b0410c8010802f009400387410e86008c01080011676002400b803d00ea1fac3f9916910d2007473d8e6705d6089411e8333076e010c75a8053309e04fc71781ed046222842ad853b1db5007659d80750fda1fe400e8e51006248f402840319ca21e0c3c387c1247a37ac06f80571cd20b84162804e803b2cec03a87f310d21fac00e8031007237a470380df105606f471880ef00aa394c02bc3010151015695e83b71cb100e61758b3b00670b44185403185d601d43f988690fda1fe40218030803b01d43f687f90fd645a400e92110063023c08d80cf24f6397a00ec1c71bd2089411e8333076e014a00bc7c30f820a2473c8edd002e1fac7e880751bfe00d40794017911e45a417582890f861db43e081ed0f9e139c75980310ad200d403a87f310d20074199921504ca3a2400b830124f629ec4638ecf0dae3f746ff401d83da0bac3c28215061622c41618e89003a08a4966812f1c5900c63c287870f8203d40e382e30602274a011c007004200941dd8ea50e8202aa003c0230782008c3c182690042000459d802500121e143c3803105d60d8c1b683bf06222a4c1cb8865062e46948d4927100ea001c01a80392f0a55943c9886d10ee0cec8f18e3b1c0a390cab480f507925ee2018cb3b1cea0db41df803100ea1fcc4349219026900c63c28787006200d401c8033006e38247388deb1ca204940e080f5155a48ea011c02100022cec01280090f0a1e0c011836306da0edc54980550586015c73782ed062221948d28fd100ea00d402840578f0a0bac1888865234a46a49388fd100ea001c01a80531c0e383c00e83372492380a02acb3b0f861f041898865234a46a49388fd100ea001c01a80512396014c7038e0f05120cdc2b48e0301fe15e452f4053a2ba071c6f2812f1be501466f581c71c1100f601a8033006e02ec703403b8066481a011c02100022cec0128009051e000c1758023029e4a32011c78304d21f0c3e0802300fa00d41c9934c80471e143c38055024a00740e382c302e637c2000cdd106da00f46e080011baa00940048dcb05d6018c0108ddb01b61e1cab480231bc21334028848d091e12546ec8dbf1f9a2e04b4681c70b76371407580f72e764592011c02100461e1c3c1803b00a637746a2922f06a900ee0108ddb0012372c031802500023754011803d1b82375c26582430f9e36fc6e981c70076371a029c009004a00f46e087870f861e143c187c1088215ac14985b901ea181430c82c31e8202646e386df10e6374a028c023004a00246e582eb0042376c06d84f3250a230a01ec023007a002caeb403d80a200f40c88dd080a3008c0008dd50f061e1c6ee853f0016359a01ec10b000237540108ddb007a12342478dd900a21b04029845d2ef20662029c001021600846ed803d1baa123c6ec87c30b5216d41a981d080a3002401087c3052e119422f943b150d00f600497630046) (ReplayFast.packedGroup 6 0x147a008c02d0bc6028418482e4801f419c003870d0dfe0042004c4012bfa003c95a806b0016019a003c00f002a001c2008137015e178c2ab89910ef614ac00b8555003602840048018803753b4ab9890b056e11ea00bc5e30802155c3bf8991026e02bc1f1809f2d6a13e4ab981d5143a0ad4072400788020054007811d0246005c0358a65005e001c050801908f20fa416e83de800f178c2008015026e003c00b8123023a3d2c1a480190036001c0d7401b826e3c6c17140178246100409b80af0bc600b400b9573001300244b8890a802f02840e080270031005620090df126a13fc864811d02aa070401340118112006a007c0010bc6431c007800b26d616b400d400f88020512004c4f908e9001e105955e80071bd4000c7710f821e1c3c1876d0f86000400180070afe020c0048457087e56ac00780010012115c001843f2b561f043ab8083000e1e0c3c38d450db603a41408eab1d1a1cfc75440098002020c00480070afe000c3e1876f0f061e1c008816f002a116c00e966d0856005c2548217069500763c38001002205bc00a80030f821d640418009000e1e143c1801d1d3a3afc76b8edd1d561d0c9bb82871b6e192c733401d8f0e0004008816f002a000c3e087590106001c3c2878300420d54065801c804317c400480070afe1e1c000801102de005422d80832ad24b5a00ac0010106001c2bf80030eda1e0c3c38771051a111436082851d563a842be801480230004041800700061e0c3c380110ab6008414684450d820a147558ea1002b005436d40218002020c00187830f0e1f043ac80070022156c6a2813f0afe0d2c3e18fc5010200243c2845b09c6031400b80d91dba007674d87411da900460008009000e15fc00187c30f8214ec0898e1b1c2204fc1438281051a381c70489310ad100260008451000610e4ad580070afe1f0c3b687830f0e1f043b880830012003e2ad857d0a7605bc70d8e130ad24ddc01840098002020c2288003087256ac3e087570896001c3c187871a8a1b6c0748281018e3aa2003c00300021f04889800f000e000c00087850ede1db43c1878700123b64041816f1d4e385c140869701b100260008011050e0022008c0030002110cad5817d0f861e143c187870f823aa406c816f00f900260008443089e000c00880091db900460018001088656ac227845502fa1e143c1878701b20a040b780e9027e381c9188e10801300047638ebd1cca0a048c88e78800f000c00087c12226001c00480071c563a640018edb00021e143b687830ee23b6439f80111d8a15f4ad5866f0186020c0a493c08023001c0088e4b03da000407187831db201bc3c2843909c610fc06280171faa020c06c82a71d4e05ac1438823105200742608948802f000c3b7876d2e41004600180071db63a6476c873f1c560184177800103ba004421c843f1d763b4c26681ab092a07c46fe40119db2000c76d87831d8a56ac3378078800f000c00087850f061f0400880170eae56ac22a844f000e008430285a50c32008c1538033006a1cfc01280291c8500d63c287831c423a4c0a480318cde030a012c033000200947118e271c520a043448e1e804b1e0c3c282a702920094061866f1d6d008e0018edd1c5a3a6c76a8ec71c9a01840ee82ef15aa036c26588c50279008600b80110006000422a8007089e1e0c3c385b90ab60084071846c8043000cad587c10eae00043e18787004200cc0188eb91d2238947218eb70e82132c177806103ba008a019c00300023a7476b8e2f1d56393c76480db0996077414096691cf500c600080311d1a0a04143810080631e0c3c282a705de1cfc01480d7004a389c33781ef03fa369a014c0011c92391472084cb078a19bc14380a52b510096030873f05de00043e1878701ae07740f78ec3099a008e0f886008043000c76e8e2d1d363b547638ebd1c9a0bbc266806101b6428c0ee808c802f1164000401188860002007c00108b20026000828d1d4d000e0008003050e000400484590f8211543ae844f0886000c0c9800f00161f0c3c2876f0eda1e0c3c3837301b23a6c7328011031a01dc93d82d309765c346ff40118002002422c87c108aa1d7400787850f06000c0c9876f089e1db4221837301b23af476a8e6505c2402493d8045091e3b3a004c00f002214ec2ad80090016000c00087850f061e1c3e0800700960d2c0af85851896358414680811cca3934122820d009a0632008c0090006004400040098016000c00086a100420024140801680130084350800300021dbc3b695170046003c00080830a76156c3c2878300120362011c00f00421a8400180010f0a1dbc3b687830f821d74011869b01060362011c28100010086007800b000210fc21c801d00461a843e0875d0f061e1c29f80211ace39543a18e60804714ec2ad86a10f821d7400580010f061e1c7488eb90e8601ec1fd95d680431e143c187870a7e192c6b0401d8d421f043ae87850f063a647318ed31d761d0c3258db6802f39dc76c876f0eda1e0c762869b0211003e0058003002e003c00087c1003a00843c393b501f202043c1877310e6333c1c481c705ca147a010c00100060a0400587c30ede1db43c187c10ad2385c22a8443089e0dcc07f80c2801f00040c9800e803b000c1468000802f000c000828d000e005c00087c30f0e))) (q (q (ReplayFast.packedGroup 5 0x1b741bb90670039005e02c826900121c4400b951f072e00765c3803880330dd400e40178e221c4c00b87d0801f003400781670405003e1c78008801b0084004c00900ce0032004c04f00ce002400f803b006201640168015031e13b400c8079001e233447989f101f600ac01280270052012a015c10f0b1e4fb46b680511e7a002a00cc009002a007c018818f0076342400c80270bfe009403089f102560efc07d800b075226bc087858f0d82300c040805b0ca5006600f803100960164016818f003223d44f880fb005316244c140199a121e7c01d887d20ce27c402b802901f6448c1cb960d2376274a007c7e5122601e4931807f0092002a004c08b00ce1c040048031000a0f64012803b00b200b40c789e701f64fb42c788c925b500263808008801b003c0068018804f473c0a680fd0007000c027402186ea013a00bc79f00f1003e00186fd001d004e1f3800a800f00ac1014003800e0e4c03382030042011400180170026003403390671516009c28d8039033e00ae02f82688027003403380130031009e0ca80fa802f000c010800d00ce00640058105008a00fc01b803d21d6232447780170406008e4c182688043019c0068019074600aa00bc6fb001d001e033800f001a001c00b81370086006437d804d0dfa002c010803507ce1f1428b80332c8a352456e8211004606849e188e311ca232c45b854522161272011c097004e074c40e970d26b64c540174021806a00840194017800e003401a8033003201440048017026e1bf4021804d00160154010c02300a6050a003c007003d004e03180210a5e17940318013004e2b4cb21400980a20022030c20b14d9004e03080650025003e007801e80cf059c5f4821900cd01a61c7804480cf51bc02740138ba6004a032c4810025018e0d9801280c314cc00940518bb6004a024c2330091007600e805080bf13b401e405d871e00f202cc0592942007a02dc24102a1016635c801c80af0c6418b802880ab17e4009401d86ba013a005c00b0039014e005935e8093002c024405180162532027c00b0a3d013600584728097002c679404580163162021c00b177d00f60058c3c8077002c61540398016305a01bc00b189500d60058bce8067002c5f9403180163382016c00b1a2900a60058c94804b002c675402380162f7200ac00b04ee55ac13b801500160e4c0b38bfe8043149c009401d863e53f4006c00d002b005400f400d87460dec00683be800300040d4401b800202e200bc00126cd0056000837080230004772400f800242ca004c0010f8d001eb0080f11e1e0024200800720ce003c0088089080200240078011000e) (ReplayFast.packedGroup 2 0x22dc09580132d29000600b803700aa145c004837500b200143808041077e5c4c1d287cf0482000401c8fd3152e0c7497f800b00f2011c3c99150802f0024013806913e2002402e8017001e03ec2c4800900b20e3c011401787b2179407d88f110f623bc48a800906ea0e3c027870b0036002c00a8629002e)) (q (ReplayFast.packedGroup 1 0x3c302906700b2001c01b80390a2a067a000c00900320034004806900120e3c00b803700b2003c3028007007a015428b8001002a4c747c388e500f2) (ReplayFast.packedGroup 0 0x500400094df0022000a000c009071e27c407d8001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42394 : (runProg 6 (evenMask 217) (s42394,get4 s42394 0) p42394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h111 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7289,(R u1 Z3 1)⟩,⟨(R (R Z779 u14 14) u32 32),Z4331,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1749 100),Z5310,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6098,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3591,(R Z7765 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1004 84),Z4603,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R Z5413 u90 90),Z1914,Z1914⟩,⟨Z2646,Z6462,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z427 65),Z3782,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z4796 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2068 100),Z5569,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2807 126),Z6759,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z583,Z4034,Z583,Z583⟩,⟨Z1485,(R Z5201 u90 90),Z1485,Z1485⟩,⟨Z2243,Z5811,Z2243,Z2243⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7072 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7527 u28 28),(R u65 Z23 65)⟩,⟨(R u96 Z804 96),Z4379,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1789 u36 36),(R Z5333 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2498,(R Z6190 u88 88),Z2498,Z2498⟩⟩,⟨⟨(R u78 Z293 78),Z3645,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1038,Z4654,Z1038,Z1038⟩,⟨Z1952,Z5460,Z1952,Z1952⟩,⟨Z2666,(R Z6542 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,⟨(R u121 Z1274 121),Z4820,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z5721,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2854,Z6869,Z2854,Z2854⟩⟩,⟨⟨Z599,Z4219,Z599,Z599⟩,⟨(R u96 Z1582 96),Z5220,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2271,Z5840,Z2271,Z2271⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7189,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7641 u88 88),(R u1 Z43 1)⟩,⟨Z864,Z4515,Z864,Z864⟩,⟨(R u100 Z1852 100),(R Z5374 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2548 121),(R Z6310 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u69 69),Z4695,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1974,Z5491,Z1974,Z1974⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6630,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z529,Z3860,Z529,Z529⟩,⟨Z1370,Z4863,Z1370,Z1370⟩,⟨(R (R Z2157 u46 46) u58 58),Z5755,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2888,Z6899,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z683 78),(R Z4255 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z5268,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5958,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3204 126),Z7214,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4566,Z932,Z932⟩,⟨(R u100 Z1868 100),(R Z5393 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2607,Z6382,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z364 71),Z3735,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4777,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2019 71),Z5540,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6717,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z561,(R Z3987 u90 90),Z561,Z561⟩,⟨Z1393,Z4885,Z1393,Z1393⟩,⟨Z2204,Z5777,Z2204,Z2204⟩,⟨(R u57 Z2940 57),(R Z6988 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4290 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6026,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3327,(R Z7253 u28 28),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3386,Z7337,(R u1 Z7 1)⟩,⟨(R u78 Z785 78),Z4342,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1753 100),(R Z5318 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6118,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3609,Z7828,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1011 84),Z4614,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1922 u69 69),Z5423,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2652,Z6486,Z2652,Z2652⟩⟩,⟨⟨Z436,Z3793,Z436,Z436⟩,⟨(R Z1177 u88 88),Z4803,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2073 100),Z5574,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2815 126),Z6764,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5205 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2249,Z5820,Z2249,Z2249⟩,⟨Z3018,(R Z7085 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,Z7577,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4391,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1794 100),(R Z5337 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2512 57),Z6214,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3661,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1049,Z4662,Z1049,Z1049⟩,⟨Z1956,Z5467,Z1956,Z1956⟩,⟨Z2677,(R Z6562 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z499,Z3827,Z499,Z499⟩,⟨(R u121 Z1280 121),Z4824,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2859 127),Z6886,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z625,Z4227,Z625,Z625⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5228,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u100 Z2277 100),Z5845,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u121 Z3060 121),Z7197,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,Z7676,(R u65 Z63 65)⟩,⟨Z884,Z4534,Z884,Z884⟩,⟨(R u100 Z1856 100),(R Z5379 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2560,Z6330,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z3708,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z4703,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5497,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 Z2706 100),Z6650,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z543,Z3864,Z543,Z543⟩,⟨Z1376,Z4868,Z1376,Z1376⟩,⟨Z2166,Z5759,Z2166,Z2166⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6906 u88 88),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4270 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1668 1),Z5272,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2323 111),Z5974,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7222,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R Z7746 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z4574,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,(R Z5398 u90 90),Z1879,Z1879⟩,⟨Z2612,Z6402,Z2612,Z2612⟩⟩,⟨⟨(R Z386 u88 88),Z3741,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u7 Z1132 7),Z4781,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5548,Z2030,Z2030⟩,⟨Z2757,Z6733,Z2757,Z2757⟩⟩,⟨⟨(R Z571 u28 28),Z3995,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1428 84),Z4891,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2214 u47 47),Z5793,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4298 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,Z5290,Z1732,Z1732⟩,⟨(R u111 Z2428 111),Z6046,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R Z7358 u28 28),(R u1 Z14 1)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4350,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1757,(R Z5322 u90 90),Z1757,Z1757⟩,⟨(R (R Z2480 u46 46) u64 64),Z6138,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3632,Z7851,(R Z269 u14 14)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4627,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1928,Z5427,Z1928,Z1928⟩,⟨Z2658,(R Z6502 u88 88),Z2658,Z2658⟩⟩,⟨⟨Z460,Z3800,Z460,Z460⟩,⟨(R (R Z1207 u20 20) u32 32),Z4808,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2080,Z5581,Z2080,Z2080⟩,⟨Z2825,Z6791,Z2825,Z2825⟩⟩,⟨⟨Z591,Z4195,Z591,Z591⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5212,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2258,Z5825,Z2258,Z2258⟩,⟨(R u57 Z3032 57),(R (R Z7118 u28 28) u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z35,Z3446,(R Z7590 u28 28),Z35⟩,⟨(R u65 Z845 65),Z4399,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R Z5365 u90 90),Z1817,Z1817⟩,⟨(R u57 Z2524 57),Z6238,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3671,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,Z4674,Z1056,Z1056⟩,⟨Z1961,Z5475,Z1961,Z1961⟩,⟨Z2693,Z6586,Z2693,Z2693⟩⟩,⟨⟨Z514,Z3831,Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),Z4853,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2125 121),Z5736,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z2865 127),(R Z6890 u88 88),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u78 Z632 78),Z4235,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u127 Z1594 127),Z5232,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u100 Z2283 100),Z5854,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7203,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R (R Z7695 u28 28) u88 88),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4542,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1860 100),(R Z5384 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2584 u58 58),Z6350,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z3716,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1087 30),Z4721,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1993 7),Z5506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u84 Z2710 84),Z6670,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z547,Z3881,Z547,Z547⟩,⟨Z1384,Z4872,Z1384,Z1384⟩,⟨Z2183,Z5766,Z2183,Z2183⟩,⟨Z2910,Z6926,Z2910,Z2910⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4277 u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5277,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2336 111),(R Z5990 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7227 u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3568,(R Z7752 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z4582,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,(R Z5403 u90 90),Z1894,Z1894⟩,⟨Z2620,Z6418,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z395 1),Z3760,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1141 7),(R Z4788 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),Z5556,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2766 u125 125),Z6748,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z575,Z4014,Z575,Z575⟩,⟨(R u96 Z1439 96),Z4898,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 Z2226 111),Z5798,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2952 121),Z7025,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4305 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u36 36),Z5295,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6062 u28 28),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7508,(R u1 Z18 1)⟩,⟨(R u96 (R u78 Z800 78) 96),Z4358,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1779,(R Z5329 u90 90),Z1779,Z1779⟩,⟨(R u111 Z2487 111),Z6162,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u78 Z287 78),Z3639,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4642,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5456,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2662,(R Z6518 u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z467 78),Z3806,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1242 57),Z4816,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z5713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2850 u63 63),(R Z6818 u88 88),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z595,Z4211,Z595,Z595⟩,⟨(R Z1574 u32 32),Z5216,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2267 u36 36),Z5833,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z3046 121),(R Z7136 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3471,(R Z7595 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4411,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),(R Z5369 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2541 121),Z6274,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3677,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),Z4682,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1969,Z5486,Z1969,Z1969⟩,⟨(R u100 Z2698 100),Z6610,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z519,Z3840,Z519,Z519⟩,⟨(R Z1363 u28 28),Z4857,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z5744,Z2136,Z2136⟩,⟨Z2874,Z6894,Z2874,Z2874⟩⟩,⟨⟨(R Z651 u69 69),Z4243,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5260,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2291,Z5863,Z2291,Z2291⟩,⟨(R Z3119 u128 128),Z7208,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R Z7723 u88 88),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z4554,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1864 100),(R Z5388 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2596,Z6366,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z3725,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,Z4770,Z1108,Z1108⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5535,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2735,Z6694,Z2735,Z2735⟩⟩,⟨⟨Z553,Z3967,Z553,Z553⟩,⟨Z1389,Z4880,Z1389,Z1389⟩,⟨Z2188,Z5771,Z2188,Z2188⟩,⟨(R (R Z2928 u88 88) u128 128),Z6965,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨Z705,(R Z4282 u90 90),Z705,Z705⟩,⟨(R u65 Z1701 65),Z5281,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),Z6006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3321,(R Z7247 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3574,(R Z7757 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨Z969,Z4595,Z969,Z969⟩,⟨Z1903,(R Z5408 u90 90),Z1903,Z1903⟩,⟨Z2634,Z6442,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z418 65),Z3775,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z4792 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),Z5564,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2771 u125 125),Z6752,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,⟨(R u30 Z1455 30),(R Z5197 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u111 Z2233 111),Z5804,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4315,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1741 100),Z5303,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6078,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3373,Z7282,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7292,(R u1 Z4 1)⟩,⟨(R Z780 u14 14),Z4334,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1750 100),(R Z5313 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u111 Z2449 111),Z6102,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3595,(R Z7768 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1005 84),Z4607,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1919 u69 69),(R Z5415 u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2647,Z6466,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z428 65),Z3783,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z4797 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z5570,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2809 126),Z6760,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z584,Z4035,Z584,Z584⟩,⟨Z1487,(R Z5202 u90 90),Z1487,Z1487⟩,⟨Z2245,Z5812,Z2245,Z2245⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7078,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7529 u28 28),(R u65 Z25 65)⟩,⟨Z811,Z4382,Z811,Z811⟩,⟨(R Z1790 u36 36),(R Z5334 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2506 u128 128),(R Z6194 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z296 u69 69),Z3647,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1044,Z4655,Z1044,Z1044⟩,⟨Z1953,Z5461,Z1953,Z1953⟩,⟨Z2667,(R Z6546 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z484 78),Z3823,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1276 121),Z4821,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5723,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2855,Z6879,Z2855,Z2855⟩⟩,⟨⟨(R Z620 u14 14),Z4222,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5224,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2272,Z5841,Z2272,Z2272⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7191 u88 88),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z7648 u28 28),(R u1 Z44 1)⟩,⟨Z873,Z4519,Z873,Z873⟩,⟨(R u100 Z1853 100),(R Z5375 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2550 121),Z6318,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3694,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z4698,Z1076,Z1076⟩,⟨Z1975,Z5492,Z1975,Z1975⟩,⟨Z2703,Z6634,Z2703,Z2703⟩⟩,⟨⟨Z535,Z3861,Z535,Z535⟩,⟨Z1372,Z4864,Z1372,Z1372⟩,⟨(R (R Z2159 u46 46) u58 58),Z5756,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2897,Z6900,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z685 78),(R Z4258 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1659,Z5269,Z1659,Z1659⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5962,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3205 126),(R Z7217 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,(R Z7742 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4567,Z935,Z935⟩,⟨(R u100 Z1869 100),(R Z5394 u90 90),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2608,Z6386,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z365 71),Z3737,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4778,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5542,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2748,Z6719,Z2748,Z2748⟩⟩,⟨⟨Z564,Z3990,Z564,Z564⟩,⟨(R u96 (R u84 Z1425 84) 96),Z4886,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2210 u47 47),Z5780,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2941 57),(R Z6990 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4291 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5287,Z1718,Z1718⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3328,(R Z7255 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,Z7338,(R u1 Z9 1)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4343,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1754 100),(R Z5319 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6126 u88 88),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,Z7838,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),Z4622,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1923 u69 69),Z5424,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2655,Z6490,Z2655,Z2655⟩⟩,⟨⟨Z440,Z3794,Z440,Z440⟩,⟨(R (R Z1203 u20 20) u32 32),Z4804,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2074 100),Z5575,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2816 126),(R Z6782 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z588,(R Z4190 u90 90),Z588,Z588⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5206 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2252,Z5821,Z2252,Z2252⟩,⟨(R u57 Z3020 57),(R Z7097 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3441,(R (R Z7578 u28 28) u88 88),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),Z4394,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1797 100),(R Z5338 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2518 57),Z6218,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3663,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,Z4663,Z1051,Z1051⟩,⟨Z1957,Z5470,Z1957,Z1957⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6566 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z500,Z3828,Z500,Z500⟩,⟨(R Z1282 u90 90),Z4849,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2860 127),Z6887,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z628 78),Z4230,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1590,Z5229,Z1590,Z1590⟩,⟨Z2278,Z5847,Z2278,Z2278⟩,⟨Z3071,Z7198,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7683,(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z4535,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5380 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2576,Z6334,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z336 7),Z3710,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1081 30),Z4711,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1984 7),Z5500,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u84 Z2707 84),Z6654,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z544,Z3866,Z544,Z544⟩,⟨Z1377,Z4869,Z1377,Z1377⟩,⟨Z2171,Z5761,Z2171,Z2171⟩,⟨(R Z2903 u64 64),(R Z6907 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4271 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1672 1),Z5273,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2325 111),Z5978,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u127 Z3255 127),Z7223,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3551,(R Z7748 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4575,Z943,Z943⟩,⟨Z1882,(R Z5399 u90 90),Z1882,Z1882⟩,⟨Z2613,(R Z6406 u88 88),Z2613,Z2613⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨(R u7 Z1135 7),Z4782,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z5549,Z2032,Z2032⟩,⟨Z2758,(R Z6737 u88 88),Z2758,Z2758⟩⟩,⟨⟨(R Z572 u28 28),Z4007,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1430,Z4892,Z1430,Z1430⟩,⟨(R u111 Z2220 111),Z5794,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6997 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4299 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1733 u36 36),Z5292,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6050,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3351,Z7264,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨(R u78 Z797 78),Z4351,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1758,(R Z5323 u90 90),Z1758,Z1758⟩,⟨(R u111 Z2481 111),Z6142,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨(R (R u84 Z1019 84) u88 88),Z4631,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1931,Z5428,Z1931,Z1931⟩,⟨Z2659,(R Z6506 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R Z461 u14 14),Z3801,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4810,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2083,Z5582,Z2083,Z2083⟩,⟨Z2826,Z6794,Z2826,Z2826⟩⟩,⟨⟨Z592,Z4199,Z592,Z592⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5213,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2261,Z5826,Z2261,Z2261⟩,⟨(R u57 Z3033 57),(R Z7132 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3447,(R Z7591 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z4402,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),(R Z5366 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2525 57),Z6246,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3672,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,Z4675,Z1058,Z1058⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨Z2694,Z6594,Z2694,Z2694⟩⟩,⟨⟨Z515,Z3833,Z515,Z515⟩,⟨Z1341,Z4854,Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5738,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2866 127),(R Z6891 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u78 Z635 78),Z4238,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u127 Z1595 127),Z5233,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u100 Z2285 100),Z5855,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7204 u88 88),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R (R Z7696 u28 28) u88 88),(R u65 Z68 65)⟩,⟨Z897,Z4543,Z897,Z897⟩,⟨(R u100 Z1861 100),(R Z5385 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6354,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3718,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z4722,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5532,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6674,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z548,Z3935,Z548,Z548⟩,⟨Z1385,Z4873,Z1385,Z1385⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨Z2916,Z6955,Z2916,Z2916⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4278 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1695 65),Z5278,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2346 u125 125),Z5994,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3317,Z7234,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3569,(R Z7753 u28 28),(R Z163 u36 36)⟩,⟨(R u84 Z950 84),Z4583,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,(R Z5404 u90 90),Z1897,Z1897⟩,⟨Z2623,Z6422,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3761,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z4789 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u36 36),Z5557,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2767 u125 125),Z6749,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z576,Z4015,Z576,Z576⟩,⟨(R u84 Z1440 84),Z4899,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u111 Z2228 111),Z5799,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2953 121),Z7032,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4306 u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1738 u36 36),Z5296,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u111 Z2434 111),Z6066,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3357,Z7276,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,Z7510,(R u65 Z19 65)⟩,⟨(R u96 Z801 96),Z4359,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1782,(R Z5330 u90 90),Z1782,Z1782⟩,⟨(R u111 Z2489 111),Z6166,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u78 Z288 78),Z3641,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1023,Z4643,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5457,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2663,(R Z6526 u88 88),Z2663,Z2663⟩⟩,⟨⟨Z470,Z3808,Z470,Z470⟩,⟨(R u57 Z1244 57),Z4817,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z5715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2851 u63 63),(R Z6841 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z596,Z4213,Z596,Z596⟩,⟨(R (R Z1578 u32 32) u63 63),Z5217,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2268 u36 36),Z5835,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u121 Z3047 121),Z7158,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3472,(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4414,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1849 100),(R Z5370 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),Z4683,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1971,Z5488,Z1971,Z1971⟩,⟨(R u84 Z2699 84),Z6614,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨(R Z1364 u28 28),Z4859,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2140,Z5745,Z2140,Z2140⟩,⟨Z2878,Z6895,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z679 78),Z4246,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z5261,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,⟨Z2295,Z5864,Z2295,Z2295⟩,⟨(R Z3120 u128 128),Z7209,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3528,(R Z7728 u88 88),Z87⟩,⟨Z909,Z4555,Z909,Z909⟩,⟨(R u100 Z1865 100),(R Z5390 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2599,Z6370,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z344 7),Z3729,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1112,Z4773,Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z5536,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6698,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z555,Z3982,Z555,Z555⟩,⟨Z1390,Z4881,Z1390,Z1390⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨(R (R Z2929 u88 88) u128 128),Z6978,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4283 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5282,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6010,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3575,(R Z7759 u28 28),(R u100 Z182 100)⟩,⟨(R u84 Z998 84),Z4598,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1905,(R Z5409 u90 90),Z1905,Z1905⟩,⟨Z2635,Z6446,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3776,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R Z4793 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2061 100),Z5566,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2800 126),(R Z6753 u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,⟨Z1461,(R Z5198 u90 90),Z1461,Z1461⟩,⟨(R u111 Z2234 111),Z5805,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2961 121),Z7049,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z758,Z4326,Z758,Z758⟩,⟨Z1743,Z5304,Z1743,Z1743⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6082,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3375,Z7285,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,Z7294,(R u1 Z5 1)⟩,⟨(R (R Z782 u14 14) u32 32),Z4335,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1751 100),(R Z5316 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2454,Z6110,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3596,Z7792,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),Z4610,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1920 u69 69),Z5420,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2649,Z6474,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3784,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z4799,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,Z5572,Z2070,Z2070⟩,⟨(R u126 Z2812 126),Z6762,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z585,Z4039,Z585,Z585⟩,⟨Z1490,(R Z5203 u90 90),Z1490,Z1490⟩,⟨Z2246,Z5814,Z2246,Z2246⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7083,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3434,Z7562,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4383,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5335 u90 90),Z1791,Z1791⟩,⟨Z2507,Z6202,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),Z3649,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,Z4658,Z1046,Z1046⟩,⟨Z1954,Z5462,Z1954,Z1954⟩,⟨Z2668,(R Z6550 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z490 u90 90),Z3824,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1277 121),Z4822,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5725,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z2856 127),Z6884,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z621 u14 14),Z4223,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5225,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u100 Z2273 100),Z5843,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3058 121),(R Z7192 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7650 u28 28),(R u1 Z45 1)⟩,⟨Z882,Z4530,Z882,Z882⟩,⟨(R u100 Z1854 100),(R Z5376 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2551 121),Z6322,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3696,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,Z4699,Z1077,Z1077⟩,⟨Z1976,Z5494,Z1976,Z1976⟩,⟨(R u100 Z2704 100),Z6638,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z540,Z3862,Z540,Z540⟩,⟨Z1373,Z4865,Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),Z5757,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6903,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4259 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5966,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z7218,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3547,(R Z7743 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z4570,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1870 100),(R Z5395 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z367 71),Z3738,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4779,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2022 71),Z5544,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2749,(R Z6720 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z569 u28 28),Z3991,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1426 96),Z4887,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2212 u47 47),Z5781,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4294 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5288,Z1720,Z1720⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6034,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z7346 u88 88),(R u1 Z12 1)⟩,⟨(R u78 Z788 78),Z4346,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1755,(R Z5320 u90 90),Z1755,Z1755⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6130 u28 28),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3613,Z7844,Z247⟩,⟨(R u84 Z1016 84),Z4623,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1924,Z5425,Z1924,Z1924⟩,⟨Z2656,(R (R Z6494 u28 28) u88 88),Z2656,Z2656⟩⟩,⟨⟨Z450,Z3795,Z450,Z450⟩,⟨(R Z1205 u20 20),Z4806,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2075 100),Z5578,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2818 126),(R Z6783 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z589,(R Z4191 u90 90),Z589,Z589⟩,⟨(R (R Z1498 u94 94) u125 125),Z5208,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,Z5823,Z2254,Z2254⟩,⟨(R u57 Z3021 57),(R Z7107 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3443,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z4395,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),(R Z5363 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2521 57),Z6226,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3665,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,Z4666,Z1053,Z1053⟩,⟨Z1959,Z5471,Z1959,Z1959⟩,⟨(R (R Z2690 u20 20) u36 36),Z6574,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,⟨(R u30 Z1293 30),Z4850,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2121 121),Z5732,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z2862 127),Z6888,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u78 Z629 78),Z4231,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1591,Z5230,Z1591,Z1591⟩,⟨(R u100 Z2279 100),Z5848,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7200,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R Z7692 u28 28) u88 88),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z4538,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1858 100),(R Z5382 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6342,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3712,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z4714,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5501,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6658,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z545,Z3868,Z545,Z545⟩,⟨Z1378,Z4870,Z1378,Z1378⟩,⟨Z2175,Z5762,Z2175,Z2175⟩,⟨(R (R Z2904 u54 54) u64 64),Z6913,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4274 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),Z5274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2332 111),Z5982,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7225,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R Z7749 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z944 84),Z4578,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1888,(R Z5400 u90 90),Z1888,Z1888⟩,⟨Z2617,(R Z6410 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u1 Z389 1),Z3758,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z4784 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z5552,Z2044,Z2044⟩,⟨Z2761,(R Z6738 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z573,Z4010,Z573,Z573⟩,⟨(R u96 (R u84 Z1437 84) 96),Z4895,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u111 Z2222 111),Z5796,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2949 121),(R Z6999 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4302 u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1734 u36 36),Z5293,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u111 Z2431 111),Z6054,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3352,Z7271,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,Z7418,(R u1 Z16 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4354,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1763,(R Z5324 u90 90),Z1763,Z1763⟩,⟨(R u111 Z2482 111),Z6150,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R Z271 u14 14),Z3635,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1020 84),Z4635,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1937,Z5429,Z1937,Z1937⟩,⟨Z2660,(R Z6510 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z462 u14 14),Z3803,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1235,Z4811,Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5584,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2832,(R Z6795 u88 88),Z2832,Z2832⟩⟩,⟨⟨Z593,Z4209,Z593,Z593⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),Z5214,(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨(R Z2264 u36 36),Z5830,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u57 Z3034 57),(R Z7133 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3469,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),(R Z5367 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2535 121),(R Z6250 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z4678,Z1064,Z1064⟩,⟨Z1963,Z5478,Z1963,Z1963⟩,⟨(R u100 Z2695 100),Z6598,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z517,Z3835,Z517,Z517⟩,⟨Z1352,Z4855,Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z5740,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2868 127),Z6892,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z637,Z4239,Z637,Z637⟩,⟨(R u127 Z1597 127),Z5258,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u100 Z2286 100),Z5857,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3106,(R Z7205 u28 28),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R Z7719 u88 88),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z4546,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1862 100),(R Z5386 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6358 u88 88),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3719,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1090 30),Z4723,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2007 71),Z5533,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6682,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z550,Z3943,Z550,Z550⟩,⟨Z1386,Z4874,Z1386,Z1386⟩,⟨Z2186,Z5769,Z2186,Z2186⟩,⟨(R Z2925 u128 128),Z6957,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4279 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5279,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),Z5998,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,(R Z7241 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3570,(R Z7754 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z4591,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1900,(R Z5405 u90 90),Z1900,Z1900⟩,⟨Z2629,Z6430,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z402 1),Z3762,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R Z4790 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u36 36),Z5560,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2769 u125 125),Z6750,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,⟨Z1447,Z4901,Z1447,Z1447⟩,⟨Z2230,Z5800,Z2230,Z2230⟩,⟨(R u121 Z2955 121),Z7038,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4307 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1739 100),Z5300,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6070,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3359,Z7277,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R Z7518 u88 88),(R u65 Z21 65)⟩,⟨Z802,Z4362,Z802,Z802⟩,⟨(R Z1787 u36 36),(R Z5331 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2491,Z6178,Z2491,Z2491⟩⟩,⟨⟨(R u78 Z290 78),Z3642,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1028,Z4650,Z1028,Z1028⟩,⟨(R (R Z1950 u46 46) u54 54),Z5458,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2664,(R Z6530 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z473 78),Z3809,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1248 57),Z4818,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z5718,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2852,(R Z6844 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z597,Z4214,Z597,Z597⟩,⟨(R u96 Z1580 96),Z5218,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2269,Z5838,Z2269,Z2269⟩,⟨(R u121 Z3048 121),Z7175,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3475,Z7628,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4415,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1850 100),(R Z5371 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2544 121),Z6298,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3690,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),Z4686,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1972,Z5489,Z1972,Z1972⟩,⟨(R u100 Z2700 100),Z6622,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z523,Z3858,Z523,Z523⟩,⟨(R Z1365 u28 28),Z4861,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2145,Z5750,Z2145,Z2145⟩,⟨Z2884,Z6896,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z680 78),Z4247,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5264,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2313,Z5866,Z2313,Z2313⟩,⟨Z3121,Z7211,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z88,Z3533,(R Z7729 u88 88),Z88⟩,⟨(R Z915 u90 90),Z4559,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1866 100),(R Z5391 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2602,Z6374,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z361 71),Z3732,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,Z4774,Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5538,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6710,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,⟨Z1391,Z4883,Z1391,Z1391⟩,⟨Z2191,Z5774,Z2191,Z2191⟩,⟨(R (R Z2930 u88 88) u128 128),Z6980,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4286 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5283,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2386 126),Z6014,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3578,(R Z7762 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z999 84),Z4599,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1909,(R Z5410 u90 90),Z1909,Z1909⟩,⟨Z2642,(R Z6450 u88 88),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z422 65),Z3778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z4794 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2062 100),Z5567,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2803 126),(R Z6754 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z581,Z4026,Z581,Z581⟩,⟨(R Z1473 u61 61),(R Z5199 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2239,Z5808,Z2239,Z2239⟩,⟨(R u121 Z2962 121),(R Z7058 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z765,Z4327,Z765,Z765⟩,⟨Z1744,Z5305,Z1744,Z1744⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6086,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3376,Z7286,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R Z783 u32 32),Z4339,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1752 100),(R Z5317 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2472,Z6114,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3603,Z7813,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z4611,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u69 69),Z5421,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2651,Z6478,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z4802,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,Z5573,Z2072,Z2072⟩,⟨(R u126 Z2813 126),Z6763,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z586,Z4042,Z586,Z586⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5204 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2248,Z5817,Z2248,Z2248⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7084 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4386,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1793 100),(R Z5336 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2509 57),Z6206,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,Z4659,Z1047,Z1047⟩,⟨Z1955,Z5466,Z1955,Z1955⟩,⟨Z2671,(R Z6554 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z493,Z3825,Z493,Z493⟩,⟨(R u121 Z1279 121),Z4823,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z5726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2858,Z6885,Z2858,Z2858⟩⟩,⟨⟨(R Z624 u14 14),Z4226,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5227,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u100 Z2276 100),Z5844,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3059 121),Z7195,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,Z7674,(R u65 Z62 65)⟩,⟨Z883,Z4531,Z883,Z883⟩,⟨(R u100 Z1855 100),(R Z5378 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2556,Z6326,Z2556,Z2556⟩⟩,⟨⟨Z334,Z3707,Z334,Z334⟩,⟨(R u30 Z1078 30),Z4702,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨(R u84 Z2705 84),Z6646,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z541,Z3863,Z541,Z541⟩,⟨Z1375,Z4866,Z1375,Z1375⟩,⟨(R (R Z2162 u46 46) u58 58),Z5758,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6905,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4269 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1666 1),Z5271,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5970,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7220,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3548,(R Z7744 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z4571,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R Z5397 u90 90),Z1871,Z1871⟩,⟨Z2611,Z6398,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z369 71),Z3739,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z4780,Z1129,Z1129⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5545,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z2755,Z6731,Z2755,Z2755⟩⟩,⟨⟨(R Z570 u28 28),Z3994,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u96 Z1427 96),Z4889,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2213,Z5786,Z2213,Z2213⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4295 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z5289,Z1729,Z1729⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6038,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,(R Z7351 u88 88),(R u1 Z13 1)⟩,⟨(R u78 Z795 78),Z4347,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1756,(R Z5321 u90 90),Z1756,Z1756⟩,⟨(R (R Z2479 u47 47) u64 64),Z6134,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3620,Z7845,(R Z268 u14 14)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4626,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1925,Z5426,Z1925,Z1925⟩,⟨Z2657,(R Z6498 u88 88),Z2657,Z2657⟩⟩,⟨⟨Z456,Z3799,Z456,Z456⟩,⟨(R Z1206 u32 32),Z4807,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2076,Z5579,Z2076,Z2076⟩,⟨Z2821,Z6789,Z2821,Z2821⟩⟩,⟨⟨Z590,Z4194,Z590,Z590⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5211,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2255,Z5824,Z2255,Z2255⟩,⟨(R u57 Z3022 57),(R Z7108 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3445,(R Z7589 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z843 65),Z4398,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5364 u90 90),Z1805,Z1805⟩,⟨(R u57 Z2522 57),Z6230,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3670,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4667,Z1054,Z1054⟩,⟨Z1960,Z5474,Z1960,Z1960⟩,⟨(R (R Z2691 u20 20) u36 36),Z6582,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨(R u30 Z1305 30),Z4852,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2123 121),Z5734,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2864,Z6889,Z2864,Z2864⟩⟩,⟨⟨(R u78 Z631 78),Z4234,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u127 Z1592 127),Z5231,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u100 Z2282 100),Z5850,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7202,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R (R Z7693 u28 28) u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),Z4539,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1859 100),(R Z5383 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6346,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z3713,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1084 30),Z4715,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1990 7),Z5503,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2709 100),Z6666,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨Z1379,Z4871,Z1379,Z1379⟩,⟨Z2177,Z5765,Z2177,Z2177⟩,⟨Z2907,Z6920,Z2907,Z2907⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4275 u90 90),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2334 111),(R Z5986 u88 88),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7226,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R Z7750 u28 28),Z141⟩,⟨(R u84 Z947 84),Z4579,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,(R Z5401 u90 90),Z1893,Z1893⟩,⟨Z2619,Z6414,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),Z3759,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z4785 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2050,Z5553,Z2050,Z2050⟩,⟨Z2764,Z6744,Z2764,Z2764⟩⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,⟨(R u96 (R u84 Z1438 84) 96),Z4896,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2224,Z5797,Z2224,Z2224⟩,⟨(R u121 Z2951 121),Z7016,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4303 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),Z5294,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u111 Z2432 111),(R Z6058 u88 88),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨(R u78 Z799 78),Z4355,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,(R Z5325 u90 90),Z1765,Z1765⟩,⟨(R u111 Z2485 111),Z6154,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u78 Z284 78),Z3637,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4639,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5454,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2661,(R Z6514 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z465 u14 14),Z3805,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1239 57),Z4815,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,(R Z6808 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z594,Z4210,Z594,Z594⟩,⟨Z1553,Z5215,Z1553,Z1553⟩,⟨(R Z2266 u36 36),Z5832,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7135 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3470,(R Z7593 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z4407,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1847 100),(R Z5368 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2538 121),Z6270,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z4679,Z1067,Z1067⟩,⟨Z1966,Z5485,Z1966,Z1966⟩,⟨(R u84 Z2696 84),Z6602,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z518,Z3837,Z518,Z518⟩,⟨Z1358,Z4856,Z1358,Z1358⟩,⟨Z2131,Z5741,Z2131,Z2131⟩,⟨(R u127 Z2869 127),Z6893,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z644,Z4242,Z644,Z644⟩,⟨(R u96 Z1638 96),Z5259,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u100 Z2288 100),Z5860,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3118 u128 128),Z7207,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R Z7721 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),Z4547,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1863 100),(R Z5387 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2593,(R Z6362 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u7 Z342 7),Z3722,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1099 u54 54),(R Z4768 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2010 71),Z5534,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z6686,Z2719,Z2719⟩⟩,⟨⟨Z551,Z3947,Z551,Z551⟩,⟨Z1388,Z4876,Z1388,Z1388⟩,⟨Z2187,Z5770,Z2187,Z2187⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z6961 u28 28),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4281 u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),Z6002,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R Z7244 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3572,(R Z7755 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z961,Z4594,Z961,Z961⟩,⟨Z1902,(R Z5406 u90 90),Z1902,Z1902⟩,⟨Z2632,Z6434,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z4791 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2056 u36 36),Z5563,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2770 u125 125),Z6751,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,⟨(R u30 Z1449 30),(R Z5193 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u111 Z2232 111),Z5802,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2956 121),(R Z7042 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4314,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1740 100),Z5301,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6074,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,(R Z7520 u88 88),(R u65 Z22 65)⟩,⟨(R u96 Z803 96),Z4378,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1788 u36 36),(R Z5332 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2495,Z6182,Z2495,Z2495⟩⟩,⟨⟨(R u78 Z291 78),Z3644,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1032,Z4651,Z1032,Z1032⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨Z2665,(R Z6538 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z479 78),Z3818,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1250 57),Z4819,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2099 57),Z5719,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z2853 127),(R Z6847 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z598,Z4215,Z598,Z598⟩,⟨(R u96 Z1581 96),Z5219,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u100 Z2270 100),Z5839,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7187,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z7639 u88 88),(R u1 Z42 1)⟩,⟨Z859,Z4514,Z859,Z859⟩,⟨(R u100 Z1851 100),(R Z5373 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2547 121),(R Z6306 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u69 69),Z4694,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1973,Z5490,Z1973,Z1973⟩,⟨(R u84 Z2701 84),Z6626,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z525,Z3859,Z525,Z525⟩,⟨Z1369,Z4862,Z1369,Z1369⟩,⟨Z2151,Z5754,Z2151,Z2151⟩,⟨Z2885,Z6897,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z682 78),(R Z4254 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z5266,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5954,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R Z3123 u128 128),Z7213,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3534,(R Z7736 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4562,Z917,Z917⟩,⟨(R u100 Z1867 100),(R Z5392 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2605,Z6378,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z362 71),Z3733,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4775,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5539,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6713,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z559,(R Z3986 u90 90),Z559,Z559⟩,⟨Z1392,Z4884,Z1392,Z1392⟩,⟨Z2198,Z5776,Z2198,Z2198⟩,⟨(R u57 Z2939 57),(R (R Z6982 u28 28) u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4287 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5285,Z1706,Z1706⟩,⟨(R u126 Z2388 126),Z6022,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3579,(R Z7764 u28 28),(R u100 Z185 100)⟩,⟨(R u84 Z1000 84),Z4602,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1911,(R Z5412 u90 90),Z1911,Z1911⟩,⟨Z2645,(R Z6454 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z424 65),Z3780,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z4795 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),Z5568,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2806 126),Z6757,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z582,Z4027,Z582,Z582⟩,⟨Z1484,(R Z5200 u90 90),Z1484,Z1484⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨(R u121 Z2963 121),(R Z7071 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z776,Z4330,Z776,Z776⟩,⟨Z1746,Z5308,Z1746,Z1746⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6094,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3378,Z7288,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42394 ok42394)
