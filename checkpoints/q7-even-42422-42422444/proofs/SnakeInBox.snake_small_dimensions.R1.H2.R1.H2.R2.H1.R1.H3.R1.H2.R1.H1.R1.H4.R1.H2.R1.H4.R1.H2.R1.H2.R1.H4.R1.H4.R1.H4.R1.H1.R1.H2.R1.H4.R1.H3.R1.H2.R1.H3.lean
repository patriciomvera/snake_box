import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s35074 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 119852807651356) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 114357061877840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 972865487422292000) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046832169) (lf 123151745187884) (lf 7046832169) (lf 7046832169)) (node (lf 15101206733) (lf 6272559594774731063308) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 909823888732012592) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 136347495333895) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126824) (lf 1035947767908483124) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1549291054346960920) (lf 7969903243938975268876) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 1007675)) (node (node (lf 119307817394325) (lf 8486258962213521129496) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 9371999948313946046548) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 7453340372176197894166) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309861))) (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1080989262411497500) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 6272586614173472079880) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857656139946) (lf 7453367401470543560740) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 80999653353768227677749252) (lf 1116976279532273688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1144026463994478636) (lf 58827831894059) (lf 58827831894059)) (node (lf 1745107) (lf 5903651734897633214476) (lf 1745107) (lf 1745107)) (node (lf 16174940336) (lf 8781587036667273412678) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161240211) (lf 1144026464867303500) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 1053968763756265524) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 7010456383720266088468) (lf 16711950553) (lf 16711950553)) (lf 3162371)) (node (node (lf 85232590957989897477251082) (lf 1053925882802372632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295802051) (lf 9150666047623862812768) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 7969714100451206758426) (lf 15369789603) (lf 15369789603)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3506539) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 918826688061014056) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 738665112659066888) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 7674755353052736733222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 1080956277062172683) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 1117024657037197356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 7305631306099873546252) (lf 117112149942421) (lf 117112149942421)) (lf 1859763)) (node (node (lf 116558434312338) (lf 1117015861950873696) (lf 116558434312338) (lf 116558434312338)) (node (lf 991273) (lf 1080989262411497530) (lf 991273) (lf 991273)) (node (lf 120410617757850) (lf 747678908983590932) (lf 120410617757850) (lf 120410617757850)) (lf 3195149)) (node (node (lf 2214846491) (lf 9150539907251877609496) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 9372063014101892137072) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369781412) (lf 7453367395972985421850) (lf 15369781412) (lf 15369781412)) (lf 3440955))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 2751782949) (lf 8486511172588747358248) (lf 2751782949) (lf 2751782949)) (node (lf 16040714439) (lf 7453376393276635529224) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 7453376411968333201450) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 116557292929076) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1026932871938015284) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 7969759128750899150860) (lf 14161600663) (lf 14161600663)) (lf 2040055)) (node (node (lf 48929945346057) (lf 1144046256076603504) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341871) (lf 8855473095452583051340) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862863) (lf 6493947550754970746902) (lf 140202833862863) (lf 140202833862863)) (lf 3326231)) (node (node (lf 14966579355) (lf 9372026936926361485336) (lf 14966579355) (lf 14966579355)) (node (lf 14564253833) (lf 909811795379175450) (lf 14564253833) (lf 14564253833)) (node (lf 1108016365720846534) (lf 7453277327278972731424) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3473755) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 128649974415388) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 630578721601978376) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028456) (lf 7453232293481722200100) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 131948911951916) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 7305577262904345001996) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 8781623053369664536624) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 139647037456436) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 1144034160575987764) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101272277) (lf 936825695286984716) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118)) (node (node (lf 7969714099905612644488) (lf 918817891967926296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 7674755344256643710998) (lf 123709958062240) (lf 123709958062240)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 1117019159478976540) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124496039062568972) (lf 7969687068957837836296) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194667) (lf 909817291662245924) (lf 7584194667) (lf 7584194667))) (node (node (lf 112159850864778) (lf 92361661317127) (lf 112159850864778) (lf 112159850864778)) (node (lf 90068884532267569981440010) (lf 1117012562409111596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794259) (lf 6493947545257412608012) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 7969930299621600002122) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 1117009263874179083) (lf 29139004497941) (lf 29139004497941)) (node (lf 417815) (lf 1080992560946430004) (lf 417815) (lf 417815)) (node (lf 52232909840411) (lf 7969687075554907602964) (lf 52232909840411) (lf 52232909840411)) (lf 3293443)) (node (node (lf 119857371897994) (lf 918817891968040984) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182403) (lf 8855491123045232099428) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 7969732114849716273178) (lf 15772442819) (lf 15772442819)) (lf 3260721))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 1026913080728518696) (lf 6912548903) (lf 6912548903)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 8781559997477323096102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302667) (lf 9328558124) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 116553870164020) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 738667311682322444) (lf 972894631594852500) (lf 972894631594852500)) (lf 958565)) (node (node (lf 1237015) (lf 1053967666459263076) (lf 1237015) (lf 1237015)) (node (lf 8120508441) (lf 1117024657037197370) (lf 8120508441) (lf 8120508441)) (node (lf 69825498701915) (lf 765693307493105684) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 2080595991) (lf 9371927857734559154200) (lf 2080595991) (lf 2080595991)) (node (lf 1468229558850871302) (lf 666609718919331852) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1892455) (lf 7969903251635556663322) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 9150611973642008690728) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 8191264170624869285896) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407411994831) (lf 909820590197129258) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957257) (lf 123154631229492) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1117004865827602484) (lf 12819226795) (lf 12819226795)) (node (lf 16577519767) (lf 7969786150348663422988) (lf 16577519767) (lf 16577519767)) (lf 2039929)) (node (node (lf 5972893717) (lf 83566373601304) (lf 5972893717) (lf 5972893717)) (node (lf 139650795946142) (lf 9150639015030982262860) (lf 139650795946142) (lf 139650795946142)) (node (lf 14967070879) (lf 7453205264187376533526) (lf 14967070879) (lf 14967070879)) (lf 3293467)) (node (node (lf 1318945) (lf 92362869375004) (lf 1318945) (lf 1318945)) (node (lf 14564335753) (lf 90168208719908) (lf 14564335753) (lf 14564335753)) (node (lf 1108016365720617126) (lf 8781442900588476366880) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 136347495383068) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 7969660047360073564168) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609034) (lf 7453250307880231714852) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 352267) (lf 83572212269080) (lf 352267) (lf 352267)) (node (lf 96768366002340) (lf 136347495383084) (lf 96768366002340) (lf 96768366002340)) (node (lf 16174948497) (lf 8191020978444014092300) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 7674755366246876266558) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 954875280517398604) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 1080987063388209204) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272217) (lf 5903633724897170210836) (lf 15101272217) (lf 15101272217)) (lf 140204310388927)) (node (node (lf 972865490711117960) (lf 1143997876691894296) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412128323) (lf 9150639022727563657306) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 1071939182069088278) (lf 1859683) (lf 1859683)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 92362466754600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362968260804) (lf 7453205256490795139080) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194661) (lf 7453277330577507614758) (lf 7584194661) (lf 7584194661))) (node (node (lf 385041) (lf 128649974218759) (lf 385041) (lf 385041)) (node (lf 128654538793098) (lf 1053967664244621356) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 972891875701358672) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 1026940571136852058) (lf 46732801187861) (lf 46732801187861)) (node (lf 974887) (lf 1144046255204073524) (lf 974887) (lf 974887)) (node (lf 12765696389844702937114) (lf 7010483405318030360596) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3514795)) (node (node (lf 18143888236557) (lf 7822338305145354944536) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674949) (lf 9372063007504822370404) (lf 15369674949) (lf 15369674949)) (node (lf 59930162520133) (lf 7010528444612839030810) (lf 59930162520133) (lf 59930162520133)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 1116985074618105896) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448523) (lf 6494019600652427411464) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 1071947978162110502) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695879) (lf 136348770959404) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 126450682773556) (lf 7449485359) (lf 7449485359)) (node (lf 14564352151) (lf 7969741114352389636108) (lf 14564352151) (lf 14564352151)) (lf 8523817079)) (node (node (lf 10671562903) (lf 1117019159478976523) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 9150539935839179931724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668928030) (lf 792714905257377812) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293455)) (node (node (lf 6375596055) (lf 8486529178191163850776) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 882782501033508876) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 972862188887408666) (lf 61029808136231) (lf 61029808136231)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 9371981909726180720680) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502292496) (lf 972852293282758664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773452495) (lf 855780693203468336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731940489) (lf 126452897726516) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1026937269984591924) (lf 16040583343) (lf 16040583343)) (node (lf 1108004269683425430) (lf 7969849200743446724620) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16712122584)) (node (node (lf 5972893705) (lf 1080947480969052184) (lf 5972893705) (lf 5972893705)) (node (lf 1450145) (lf 9150566961834990714964) (lf 1450145) (lf 1450145)) (node (lf 1843297) (lf 747680008495218710) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 10625473221738958618640) (lf 1116985074618007580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118760544960648) (lf 909820591472197674) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273498665) (lf 891800694129475616) (lf 57731273498665) (lf 57731273498665)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1117009263874179100) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 7453160220494521352200) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 792723701350400036) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 981868290979348504) (lf 1400971) (lf 1400971)) (node (lf 96768365985928) (lf 1026932871938015276) (lf 96768365985928) (lf 96768365985928)) (node (lf 6107603027) (lf 6272568601973985820684) (lf 6107603027) (lf 6107603027)) (node (lf 16175186128) (lf 1071964470836527172) (lf 16175186128) (lf 16175186128))) (node (node (lf 10403111059) (lf 1080976068271767559) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1053967664244621364) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 6051225691885624573972) (lf 15101272277) (lf 15101272277)) (lf 140204243271870)) (node (node (lf 50031738724379) (lf 981868287690702872) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 8855473106447699329120) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024067) (lf 7010483408616565243930) (lf 6913024067) (lf 6913024067)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (node (lf 92370051022980) (lf 1080956277062205480) (lf 92370051022980) (lf 92370051022980)) (node (lf 114362968211596) (lf 7305649318299359805448) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315693613) (lf 855775195645329446) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 92362466721803) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 1053968763756265516) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 6051252709085342334988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 1071975465952804952) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 1117012562409111563) (lf 117108257235091) (lf 117108257235091)) (node (lf 434217) (lf 1117009263874179130) (lf 434217) (lf 434217)) (node (lf 122610245001371) (lf 7231862348601457147924) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 1279039888305635340) (lf 9371864807339775852568) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311429) (lf 9372063008604333998182) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 7453277323980437848090) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583082487942) (lf 8855355982071061905448) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198023) (lf 792708308187611144) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 7231979454286396899370) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574581133446) (lf 9328607284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 139646432919604) (lf 4228243495) (lf 4228243495)) (node (lf 14564253847) (lf 7010528436916257636364) (lf 14564253847) (lf 14564253847)) (lf 1040503)) (node (node (lf 18143619768329) (lf 1117021359777448042) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341807) (lf 8634103159368411021388) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 909808495569223700) (lf 140202833862875) (lf 140202833862875)) (lf 3227925)) (node (node (lf 12819112095) (lf 9150620972045170425880) (lf 12819112095) (lf 12819112095)) (node (lf 14564253893) (lf 792716006044074006) (lf 14564253893) (lf 14564253893)) (node (lf 127008828350631) (lf 7453232291282698944544) (lf 127008828350631) (lf 127008828350631)) (lf 3260743))) (node (node (node (lf 9740061028098481635332) (lf 3473789) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 3892740140) (lf 2751766537) (lf 2751766537)) (node (lf 14027448525) (lf 5682263784414951669772) (lf 14027448525) (lf 14027448525)) (node (lf 8855513644349823500462) (lf 8781541988576371720240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715081) (lf 128652189450292) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 1117009263874179124) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 7453376395475658784780) (lf 66526963769429) (lf 66526963769429)) (lf 2040024)) (node (node (lf 88520954929289) (lf 756688303771942936) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 9371972926716181774420) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 7969759134248457289750) (lf 53332287299617) (lf 53332287299617)) (lf 3293473)) (node (node (lf 10805829785) (lf 139646432804892) (lf 10805829785) (lf 10805829785)) (node (lf 58829174317131) (lf 909823889604427824) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642341) (lf 909815092638990368) (lf 66528037642341) (lf 66528037642341)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 123151745187868) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410416455883) (lf 118755511042136) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040680) (lf 1071944679627227168) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10268844169) (lf 3408255) (lf 10268844169) (lf 10268844169)) (node (lf 57727649128457) (lf 125351036878892) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948557) (lf 6493920523659648335884) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 8781560002974881234992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 136348502523956) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 1053962166686400564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1549304248486494232) (lf 8191264172823892541452) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 208915397509228)) (node (node (lf 119307280490633) (lf 8855193843688383250456) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 9150666041026793046100) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 855766399552307222) (lf 123710025179297) (lf 123710025179297)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 1117018059967332380) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388872717) (lf 6493947543058389352456) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857655943338) (lf 7674728330355460833316) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000833945388945089052676) (lf 1116976278524854283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1053958868151468076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 6051225687487578062860) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 999907975907491910) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 981901276328181844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 1080990361923141684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272217) (lf 7305604288900155785236) (lf 15101272217) (lf 15101272217)) (lf 3187075)) (node (node (lf 120407194820755) (lf 1080947480969248792) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369543875) (lf 9372063005305799114848) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 6125057707475405668378) (lf 15772475619) (lf 15772475619)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3539307) (lf 2483200005) (lf 2483200005)) (node (lf 125355601207428) (lf 954855485616848936) (lf 125355601207428) (lf 125355601207428)) (node (lf 7449747535) (lf 8781388844198808289288) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 7969903258232626429990) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302673) (lf 1116985075893731368) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786292748) (lf 1144046255204073516) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307415701) (lf 7453205258689818394636) (lf 119311307415701) (lf 119311307415701)) (lf 1728691)) (node (node (lf 954846693886673028) (lf 1117015860944044043) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991257) (lf 1117018059967332410) (lf 991257) (lf 991257)) (node (lf 999919527894007962) (lf 7231889370199221420052) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301)) (node (node (lf 2214846487) (lf 8486484142194890063896) (lf 2214846487) (lf 2214846487)) (node (lf 1468216364241534982) (lf 909801899371872264) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 125909249589412) (lf 7453376403172240179226) (lf 125909249589412) (lf 125909249589412)) (lf 3473723))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 9150593959243499175976) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 7674737322161552801800) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 7674755355251759988778) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957261) (lf 116557561364532) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1035940071326974004) (lf 12819243183) (lf 12819243183)) (node (lf 16577716423) (lf 765688909446594572) (lf 16577716423) (lf 16577716423)) (lf 17114783975)) (node (node (lf 18143619751945) (lf 1144050653854679160) (lf 18143619751945) (lf 18143619751945)) (node (lf 8523341855) (lf 9150621000632472748108) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 7453178242589612261398) (lf 140202833862815) (lf 140202833862815)) (lf 3162395)) (node (node (lf 12819095703) (lf 9372062965723380514840) (lf 12819095703) (lf 12819095703)) (node (lf 14564335813) (lf 765699905435287584) (lf 14564335813) (lf 14564335813)) (node (lf 1108016365720846502) (lf 7674638256163890004000) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 131948911951900) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 5534689829625983565832) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 7674593222366639472676) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 136348502523915) (lf 1138699) (lf 1138699)) (node (lf 97318121824393) (lf 136347495333932) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178579089) (lf 7453151215494289850380) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722499121) (lf 1071953475720249392) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 139647305891892) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 1026943867054456884) (lf 16174686383) (lf 16174686383)) (node (lf 1777877) (lf 972854492306014220) (lf 1777877) (lf 1777877)) (lf 14093884496544902529086)) (node (node (lf 972865490711134356) (lf 1026904284635430936) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161633475) (lf 8855464095949909688410) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 7969903249436533407766) (lf 123709957996704) (lf 123709957996704)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1117021358502264860) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531337228) (lf 693629116385280008) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742821) (lf 1071946878650482724) (lf 7315742821) (lf 7315742821))) (node (node (lf 112159649513604) (lf 92368305192988) (lf 112159649513604) (lf 112159649513604)) (node (lf 129204361715875) (lf 1080987063388209196) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728707) (lf 7010456379322219577356) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 8191291228506517274698) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 1117009265149542484) (lf 46731190542357) (lf 46731190542357)) (node (lf 516135) (lf 1117021358502264884) (lf 516135) (lf 516135)) (node (lf 50033349713947) (lf 693635713455046676) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 119857170497674) (lf 1008889885857628184) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295867589) (lf 9150639028225121796196) (lf 14295867589) (lf 14295867589)) (node (lf 15772442787) (lf 6272640667264605274138) (lf 15772442787) (lf 15772442787)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1035920280117477416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 936839988938145830) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 128652189450284) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 119852807700532) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 6272640659568023879692) (lf 117112082825364) (lf 117112082825364)) (lf 958549)) (node (node (lf 2080579607) (lf 1117018060974129252) (lf 2080579607) (lf 2080579607)) (node (lf 1405189057927249944) (lf 1144050653250650170) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 53332690034719) (lf 7231916391796985692180) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 4228112411) (lf 8855446045267516456984) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 720652914447876108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 8191264180520473935898) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 8634112146776456478760) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192783) (lf 909801898499457032) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994799) (lf 8781559999676346351658) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288604689) (lf 125353386082356) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1144026463994478644) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060294) (lf 792710507210866700) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 8121147481)) (node (node (lf 2214797321) (lf 1008889885857382424) (lf 2214797321) (lf 2214797321)) (node (lf 1564849) (lf 9150666036628746534988) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 7231862349700968775702) (lf 17114587343) (lf 17114587343)) (lf 3375389)) (node (node (lf 53328528793629) (lf 1026913080728420380) (lf 53328528793629) (lf 53328528793629)) (node (lf 118761216065732) (lf 765703203970170918) (lf 118761216065732) (lf 118761216065732)) (node (lf 9076870067985174806694) (lf 7453340377673756033056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1117004865827602460) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 666607518621007880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609002) (lf 7969759141945038684196) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 614411) (lf 83566776221707) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 139646432919596) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353681) (lf 666609717644263436) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 7969903271426765963326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 981896878281670732) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1117015860944044084) (lf 16174686353) (lf 16174686353)) (node (lf 2040025) (lf 6272568606372032331796) (lf 2040025) (lf 2040025)) (lf 140204310257855)) (node (node (lf 1269787) (lf 83566776451096) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 9150666044325327929434) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 6051252716781923729434) (lf 6913040483) (lf 6913040483)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 918826688060948520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936861435992506508) (lf 720650714149552136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194637) (lf 792724800862027814) (lf 7584194637) (lf 7584194637))) (node (node (lf 647185) (lf 128652189450268) (lf 647185) (lf 647185)) (node (lf 128654337392778) (lf 1080989262411497516) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 7674539165976971395084) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 8781623070961850581072) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1035947770391609434) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 974871) (lf 1144050653250650164) (lf 974871) (lf 974871)) (node (lf 12765696388194831515674) (lf 7305631310497920057364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178761)) (node (node (lf 15944730714125) (lf 8265060162915189489688) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 9150639029324633423974) (lf 14295801989) (lf 14295801989)) (node (lf 57731139018789) (lf 7453250302382673575962) (lf 57731139018789) (lf 57731139018789)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 783718705347707014) (lf 1144006672784982056) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 110621361574202983892762670) (lf 7453277332776530870314) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 139646432804871) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 128649974464564) (lf 3154468903) (lf 3154468903)) (node (lf 14967054535) (lf 747674510937079820) (lf 14967054535) (lf 14967054535)) (lf 8121147495)) (node (node (lf 711652314142883974) (lf 1117019160754192486) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909018) (lf 9150566957436944203852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357382577569822) (lf 7453340371076686266388) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326223)) (node (node (lf 6375858207) (lf 8855464059666025971736) (lf 6375858207) (lf 6375858207)) (node (lf 1892551) (lf 936825696562053132) (lf 1892551) (lf 1892551)) (node (lf 108203214782563847118798918) (lf 8781623041275036631066) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670245) (lf 9150638995239772962856) (lf 3288670245) (lf 3288670245)) (node (lf 12396716465226540220432) (lf 999873891047030792) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773452463) (lf 7453367408067613327408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715085) (lf 126450682724363) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1035944469373550644) (lf 1450033) (lf 1450033)) (node (lf 1108007568620961942) (lf 7453367388276404027404) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2040054)) (node (node (lf 88520954929301) (lf 1116976278524887064) (lf 88520954929301) (lf 88520954929301)) (node (lf 12752126112) (lf 8855446078252865290324) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018385) (lf 6494019608349008805910) (lf 53332690018385) (lf 53332690018385)) (lf 3211553)) (node (node (lf 87046200935750735069642768) (lf 3490021404) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118761216065672) (lf 93466340950058) (lf 118761216065672) (lf 118761216065672)) (node (lf 66528037642343) (lf 7674755349754201849888) (lf 66528037642343) (lf 66528037642343)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1035947767908483100) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 7969669054559328321544) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 8781442902787499622436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 1008889888475185176) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 1053954470104891436) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 7231799293808627335180) (lf 5704933443) (lf 5704933443)) (node (lf 16175186096) (lf 909835983359918150) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013723795) (lf 1117004866834595916) (lf 12013723795) (lf 12013723795)) (node (lf 483379) (lf 1080989262411497524) (lf 483379) (lf 483379)) (node (lf 123709622493337) (lf 6125012668180596998164) (lf 123709622493337) (lf 123709622493337)) (lf 140204243140798)) (node (node (lf 32437673615379) (lf 1008889885857579032) (lf 32437673615379) (lf 32437673615379)) (node (lf 11953940561512599404548) (lf 9150621011627589025888) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 7231844337501482516506) (lf 15504023779) (lf 15504023779)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 125355601207458) (lf 1116985074618040360) (lf 125355601207458) (lf 125355601207458)) (node (lf 1695823) (lf 7453223270889304653832) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 7453367402570055188518) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 92368305291304) (lf 647215) (lf 647215)) (node (lf 59926403964941) (lf 1117019159478976556) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623764) (lf 6125039685380314759180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 1071978764487688286) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 1117012563684425818) (lf 117108257235077) (lf 117108257235077)) (node (lf 434201) (lf 1053962166686400570) (lf 434201) (lf 434201)) (node (lf 122060489244874) (lf 7453223277486374420500) (lf 122060489244874) (lf 122060489244874)) (lf 3293449)) (node (node (lf 1279038238836817932) (lf 8265096191712208519192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 9150666053121420951658) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 7969786158045244817434) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 9150503887250951602216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 8781442887394336833544) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 7453340383171314171946) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 112159246352436) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 954875276826345524) (lf 7449468967) (lf 7449468967)) (node (lf 16577667223) (lf 7305676342096147333132) (lf 16577667223) (lf 16577667223)) (lf 974951)) (node (node (lf 2214797335) (lf 1144042957541720170) (lf 2214797335) (lf 2214797335)) (node (lf 4228341791) (lf 8855464088253328293964) (lf 4228341791) (lf 4228341791)) (node (lf 15101321423) (lf 1071938082557460500) (lf 15101321423) (lf 15101321423)) (lf 3162391)) (node (node (lf 14966595743) (lf 9371981900930087698456) (lf 14966595743) (lf 14966595743)) (node (lf 13356277897) (lf 765696606900404250) (lf 13356277897) (lf 13356277897)) (node (lf 135805726941351) (lf 7969741125347505913888) (lf 135805726941351) (lf 135805726941351)) (lf 3293511))) (node (node (node (lf 9740061028098951421958) (lf 3506557) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046766629) (lf 112155286732844) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573325) (lf 5903624713299868942348) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762365821102) (lf 7674755358550294872112) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879456905) (lf 131948911951879) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 1144030862041055284) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 891789699013197836) (lf 53332287332377) (lf 53332287332377)) (lf 1040507)) (node (node (lf 119307817394327) (lf 756688304174596120) (lf 119307817394327) (lf 119307817394327)) (node (lf 5570601027) (lf 9150621005030519259220) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457315920) (lf 765694407004733462) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326241)) (node (node (lf 15100813471) (lf 3892740124) (lf 15100813471) (lf 15100813471)) (node (lf 50032947060803) (lf 909823890007081008) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454227497) (lf 8781559994178788212768) (lf 62129454227497) (lf 62129454227497)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 125351036878876) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 5460866824533992112136) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004648) (lf 6494001601647080685604) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342585993) (lf 3441023) (lf 11342585993) (lf 11342585993)) (node (lf 7046766601) (lf 126450682724396) (lf 7046766601) (lf 7046766601)) (node (lf 14027432081) (lf 7010429357724455305228) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 7969930285327948841008) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674638256168252833928) (lf 136347495333899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795094032) (lf 1080983764853276724) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549304248956297240) (lf 909804097522712588) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 2089087)) (node (node (lf 119307817394313) (lf 9150341748868272947224) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161584323) (lf 9372062998708729348180) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 7674728322658879438870) (lf 123710025113761) (lf 123710025113761)) (lf 3211559))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 1144039658134208540) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124497688531386436) (lf 7010456377123196321800) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129207784521898) (lf 7674755351953225105444) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 79174300680324) (lf 1116976279800709144) (lf 79174300680324) (lf 79174300680324)) (node (lf 90068884478223274941366282) (lf 1080980466318344236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 8781650087062056714310) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 1026937272601968724) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1117019159478976564) (lf 516147) (lf 516147)) (node (lf 16711884953) (lf 7453178241490100633620) (lf 16711884953) (lf 16711884953)) (lf 3195139)) (node (node (lf 86871821664394) (lf 1116976278525083672) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289283) (lf 8855473108646722584676) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7010501423015074758682) (lf 15504007363) (lf 15504007363)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 981877083783725096) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 6494001586253917896712) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 8191264187117543702566) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 3490021383) (lf 1433745) (lf 1433745)) (node (lf 11068532857727317475340) (lf 1144050653250650156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708356) (lf 7453223273088327909388) (lf 118761551708356) (lf 118761551708356)) (lf 135255098540210)) (node (node (lf 116558232961156) (lf 1117015862219309152) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120606761) (lf 1117019159478976570) (lf 8120606761) (lf 8120606761)) (node (lf 1826911) (lf 7453250299084138692628) (lf 1826911) (lf 1826911)) (lf 3260685)) (node (node (lf 4228128799) (lf 8855419023669752184856) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106338197510) (lf 909801899774525448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909249589412) (lf 7969885237237047148570) (lf 125909249589412) (lf 125909249589412)) (lf 3506491))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 8486529186987256873000) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 7674755336560062316552) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 7969903260431649685546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731785) (lf 119856096297012) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1053954470104891444) (lf 16040468655) (lf 16040468655)) (node (lf 14966907031) (lf 7010555458514021908492) (lf 14966907031) (lf 14966907031)) (lf 2089207)) (node (node (lf 2214797333) (lf 1144050653250650123) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 9371981929517390020684) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 7969687076654419230742) (lf 14967070927) (lf 14967070927)) (lf 3195163)) (node (node (lf 14966579351) (lf 92361929850908) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 909815093511405600) (lf 14027366537) (lf 14027366537)) (node (lf 1071983720075411622) (lf 7969786161343779700768) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 136347495333916) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 5903624711100845686792) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030211084331) (lf 747687705076613156) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 106507) (lf 83572212203544) (lf 106507) (lf 106507)) (node (lf 97318121808009) (lf 139646432870444) (lf 97318121808009) (lf 97318121808009)) (node (lf 16175079633) (lf 7674512144379207122956) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 7453367415764194721854) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 136347495383051) (lf 1812127763) (lf 1812127763)) (node (lf 11879653521) (lf 1035951066443415604) (lf 11879653521) (lf 11879653521)) (node (lf 14564368537) (lf 8781623033578455236620) (lf 14564368537) (lf 14564368537)) (lf 14093884496544902398014)) (node (node (lf 972861642219094152) (lf 1035911484024389656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235375299) (lf 9150612001129799385178) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976446263456) (lf 8191264178321450680342) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 1117024657037197340) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912724082885) (lf 6051252706886319079432) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 7453250308979743342630) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 3489890315) (lf 139275) (lf 139275)) (node (lf 95668988559498) (lf 1117015860944044076) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728659) (lf 7231817308207136849932) (lf 1728659) (lf 1728659)) (node (lf 1007715) (lf 8781587038866296668234) (lf 1007715) (lf 1007715))) (node (node (lf 46732801155093) (lf 1144030862913814612) (lf 46732801155093) (lf 46732801155093)) (node (lf 516119) (lf 1144042956669141044) (lf 516119) (lf 516119)) (node (lf 12765696389844703002698) (lf 6051252713483388846100) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326211)) (node (node (lf 981871590588432522) (lf 1053925882802421784) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369609413) (lf 9371999957110039068772) (lf 15369609413) (lf 15369609413)) (node (lf 8634112179769926238370) (lf 7453232287984164061210) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196643) (lf 1053934678895394856) (lf 96218610196643) (lf 96218610196643)) (node (lf 7449731143) (lf 747672311913824264) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 8781587019075087368230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 131950724382764) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 123151745237044) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 7305658327697637818380) (lf 118761551593620) (lf 118761551593620)) (lf 958517)) (node (node (lf 10256524826167014998022) (lf 1117018059967332363) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 8265096220299510841420) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 7453277320681902964756) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 1630403) (lf 738667312957390860) (lf 1630403) (lf 1630403)) (node (lf 61029942616103) (lf 909811794104107034) (lf 61029942616103) (lf 61029942616103)) (lf 3457347))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 8855473075661373751336) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 8781559980984648679432) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 7231979457584931782704) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436088337) (lf 125351036878859) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 981901273039798324) (lf 12819226791) (lf 12819226791)) (node (lf 999917878626533526) (lf 7231979437793722482700) (lf 999917878626533526) (lf 999917878626533526)) (lf 8121032793)) (node (node (lf 48930482233353) (lf 1026904284635299864) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564833) (lf 9372026965513663807564) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 7453223278585886048278) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 53328528777241) (lf 1035920280117379100) (lf 53328528777241) (lf 53328528777241)) (node (lf 972891882010476680) (lf 792727000757698602) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129454243941) (lf 7453367399271520305184) (lf 62129454243941) (lf 62129454243941)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1035944469373550620) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 5682272789415183171592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261412394) (lf 765702103586127908) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155211) (lf 954846689523597323) (lf 1155211) (lf 1155211)) (node (lf 92919873962120) (lf 954875276826345516) (lf 92919873962120) (lf 92919873962120)) (node (lf 8855446076609906966672) (lf 8781316788803793485836) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312604388730732592) (lf 8191264200311683235902) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 1026932874555457612) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1144037459110920244) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777817) (lf 7453160227091591118868) (lf 1777817) (lf 1777817)) (lf 140203773386943)) (node (node (lf 32437673631771) (lf 918817891967991832) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042021443) (lf 9372063002007264231514) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 6125039693076896153626) (lf 7181475939) (lf 7181475939)) (lf 3260715))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 1026913080728453160) (lf 125905424130211) (lf 125905424130211)) (node (lf 114362968260748) (lf 6125057697579801018376) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194605) (lf 8781442903887011250214) (lf 7584194605) (lf 7584194605))) (node (node (lf 647179) (lf 136347495137291) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 1117018059967332396) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369477) (lf 7969687071156861091852) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 1071971067906293840) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 1053962168901124186) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228177943) (lf 1117004865827602490) (lf 4228177943) (lf 4228177943)) (node (lf 122610245066955) (lf 7453205263087864905748) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 18143888187405) (lf 8412634115505134338072) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543813) (lf 9371999958209550696550) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076773038304280644) (lf 7969759136447480545306) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1116985074618155048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989007) (lf 765686710423339016) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 7969786166841337839658) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695903) (lf 139646432804875) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 131948912001076) (lf 4228243499) (lf 4228243499)) (node (lf 14967054487) (lf 8781397853597086302220) (lf 14967054487) (lf 14967054487)) (lf 991351)) (node (node (lf 1253401) (lf 1080992562758418538) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 9150593979034708475980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 891794097059708948) (lf 15101321435) (lf 15101321435)) (lf 3178773)) (node (node (lf 10805829787) (lf 9150611964845915668504) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 972854493581082636) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 6125057710773940551712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786647049) (lf 9150666016837537234984) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 1071931485487693832) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9372026984762366017742) (lf 7674728336952530599984) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879456909) (lf 126453166161972) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 1053958868151468084) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568218308758) (lf 7674728317161321299980) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16712122584)) (node (node (lf 84122774184073) (lf 1143997876691763224) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7453250300183650320406) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 10625756950164884619280) (lf 125351036813340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 118761216049288) (lf 1071950177655177258) (lf 118761216049288) (lf 118761216049288)) (node (lf 62129454243881) (lf 7969903254934091546656) (lf 62129454243881) (lf 62129454243881)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1117012562409111580) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 675614717875765256) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7453340379872779288612) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155085) (lf 1053925885017407512) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 1080976068271767596) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107586627) (lf 7453160222693544607756) (lf 6107586627) (lf 6107586627)) (node (lf 132507124760752) (lf 8781560015069509140550) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161207443) (lf 1117004865827602443) (lf 14161207443) (lf 14161207443)) (node (lf 12013813906) (lf 1117018059967332404) (lf 12013813906) (lf 12013813906)) (node (lf 16711885013) (lf 6272586620770541846548) (lf 16711885013) (lf 16711885013)) (lf 140203706269886)) (node (node (lf 85231410240267290920763402) (lf 1026904284635496472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940565911115702276) (lf 9371981940512506298464) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772459235) (lf 7305631313796454940698) (lf 15772459235) (lf 15772459235)) (lf 3440941))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 1026913085091496068) (lf 1144006672784916520) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465227) (lf 7674584199774221926408) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 7674728331454972461094) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1008898684836642856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1080992560946429996) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 7010483400919983849484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023603)) (node (node (lf 83572884127876) (lf 1144034161448697946) (lf 83572884127876) (lf 83572884127876)) (node (lf 991285) (lf 1117012562409111610) (lf 991285) (lf 991285)) (node (lf 122060489244826) (lf 7674584206371291693076) (lf 122060489244826) (lf 122060489244826)) (lf 3326217)) (node (node (lf 1279039888305586188) (lf 8486457120597125791768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172895966150788) (lf 9372026982006338224234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 7453340374375221149722) (lf 125909316706469) (lf 125909316706469)) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 9150539916047970631720) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 7453340364479616499720) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 7453367404769078444074) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957193) (lf 112159514787892) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 981896874993221684) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 7453250294686092181516) (lf 14967005383) (lf 14967005383)) (lf 17114800375)) (node (node (lf 48930482233367) (lf 1117024657037197323) (lf 48930482233367) (lf 48930482233367)) (node (lf 8523341883) (lf 9150611993433217990732) (lf 8523341883) (lf 8523341883)) (node (lf 17114603743) (lf 6051225692985136201750) (lf 17114603743) (lf 17114603743)) (lf 3227927)) (node (node (lf 10671579287) (lf 9150638986443679940632) (lf 10671579287) (lf 10671579287)) (node (lf 14564335815) (lf 792718204664676378) (lf 14564335815) (lf 14564335815)) (node (lf 131407143297191) (lf 747685506053357600) (lf 131407143297191) (lf 131407143297191)) (lf 3342663))) (node (node (node (lf 10268778629) (lf 3539325) (lf 10268778629) (lf 10268778629)) (node (lf 57727112224777) (lf 116553870114860) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206735) (lf 6051198665889813790732) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762097385646) (lf 7969903263730184568880) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026940553) (lf 131948911951883) (lf 14026940553) (lf 14026940553)) (node (lf 62125695639569) (lf 1008926169741606964) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526426865689) (lf 8781541968785162420236) (lf 66526426865689) (lf 66526426865689)) (lf 1007723)) (node (node (lf 119307280507017) (lf 8264898033328603856920) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033746499) (lf 9371981933915436531796) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 7453277321781414592534) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195173)) (node (node (lf 10805780625) (lf 112155286732828) (lf 10805780625) (lf 10805780625)) (node (lf 58829979623499) (lf 909831586185822270) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738601) (lf 936836690403262496) (lf 66527500738601) (lf 66527500738601)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 126450682724380) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 7453115184498247565320) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044840) (lf 7231871364596804927524) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11342651529) (lf 3473791) (lf 11342651529) (lf 11342651529)) (node (lf 97318121824421) (lf 128649974415404) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353741) (lf 7231790286609372577804) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 972874283515314224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 136348770959412) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 1117012562409111604) (lf 11879702697) (lf 11879702697)) (node (lf 12691900407449987481624) (lf 8781559983183671934988) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 69826438225983)) (node (node (lf 720660063086346376) (lf 83566373732376) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 8486511200076538052698) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 7453376400973216923670) (lf 123709958062288) (lf 123709958062288)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 1080990361923141660) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386380) (lf 7453178234893030866952) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1071985919098699946) (lf 7969903257133114802212) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 918813498284261508) (lf 1143997877564981272) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90068884532267570048622602) (lf 1117009263874179116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (node (lf 1007735) (lf 1071965570348154950) (lf 1007735) (lf 1007735))) (node (node (lf 46731190509587) (lf 1053958870366240852) (lf 46731190509587) (lf 46731190509587)) (node (lf 417831) (lf 1144040757645852724) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 981871590588432522) (lf 1143997876691959832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7453223280784909303834) (lf 15504007331) (lf 15504007331)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 1008898681950601256) (lf 3154452519) (lf 3154452519)) (node (lf 6375989323) (lf 7010510420318724866056) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897103) (lf 909818391173873702) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695889) (lf 3490021387) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786243596) (lf 112155286782004) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118761551708308) (lf 7969732107153134878732) (lf 118761551708308) (lf 118761551708308)) (lf 991349)) (node (node (lf 116558434312324) (lf 1144037459983581280) (lf 116558434312324) (lf 116558434312324)) (node (lf 8120606745) (lf 1117021358502264890) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034767) (lf 7674611227969055965204) (lf 53332690034767) (lf 53332690034767)) (lf 3293453)) (node (node (lf 6375612447) (lf 9150566928849641881624) (lf 6375612447) (lf 6375612447)) (node (lf 1468229558381068294) (lf 666609718516678668) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15369535652) (lf 7674755346455666966554) (lf 15369535652) (lf 15369535652)) (lf 3522875))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 8855464068462118993960) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412365) (lf 7969903241739952013320) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485287) (lf 8191264189316566958122) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288473609) (lf 123154362794036) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1080976068271767604) (lf 11745452199) (lf 11745452199)) (node (lf 16577716375) (lf 7453277316283856453644) (lf 16577716375) (lf 16577716375)) (lf 2023655)) (node (node (lf 1677893641) (lf 1144050654123114616) (lf 1677893641) (lf 1677893641)) (node (lf 17114325151) (lf 8855491109851092566092) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 6272613643467817746454) (lf 17114587355) (lf 17114587355)) (lf 3277083)) (node (node (lf 14966841503) (lf 92362466721820) (lf 14966841503) (lf 14966841503)) (node (lf 14564237449) (lf 936838890701586468) (lf 14564237449) (lf 14564237449)) (node (lf 1108012517094375590) (lf 792721502327144480) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375437)))) (node (node (node (node (lf 548875) (lf 3277151) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 139646432870428) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 7453151213295266594824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 8781397866791225835556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 83571943833624) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 119852807700524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206673) (lf 7969660049559096819724) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 7453376422963449479230) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570256915) (lf 136348770959418) (lf 5570256915) (lf 5570256915)) (node (lf 16174686377) (lf 1053965465221333044) (lf 16174686377) (lf 16174686377)) (node (lf 1843417) (lf 1071933684510949388) (lf 1843417) (lf 1843417)) (lf 140204310388959)) (node (node (lf 972865490711134344) (lf 1116976278525018136) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 9150621008329054142554) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 909809595080851478) (lf 123709555343520) (lf 123709555343520)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1144050653250650140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724033677) (lf 6125039683181291503624) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 765703203097755686) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 9328558108) (lf 253969) (lf 253969)) (node (lf 1053937981793255562) (lf 1144037459110920236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (node (lf 1007699) (lf 1071967769371410506) (lf 1007699) (lf 1007699))) (node (node (lf 46731190509573) (lf 1008926172627337306) (lf 46731190509573) (lf 46731190509573)) (node (lf 319511) (lf 1117024657037197364) (lf 319511) (lf 319511)) (node (lf 12765696389844703002650) (lf 6125039689778361270292) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3482023)) (node (node (lf 18143888236565) (lf 1116976278525132824) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931077) (lf 9150666049822886068324) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 7969741122048971030554) (lf 1876069) (lf 1876069)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774371) (lf 1080956277062271016) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 999890383721447462) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302663) (lf 136347495268363) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 125351036928052) (lf 4228259887) (lf 4228259887)) (node (lf 14564352199) (lf 7453232280287582666764) (lf 14564352199) (lf 14564352199)) (lf 2023543)) (node (node (lf 10268893331) (lf 1117018061242564708) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 8634031101774372962380) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 7674638249566820237332) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260687)) (node (node (lf 4228112407) (lf 9371954879332323426328) (lf 4228112407) (lf 4228112407)) (node (lf 1695943) (lf 747674511809495052) (lf 1695943) (lf 1695943)) (node (lf 57731273252903) (lf 8781559990880253329434) (lf 57731273252903) (lf 57731273252903)) (lf 3178821))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 9150620980841263448104) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395921) (lf 936823496263729160) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485231) (lf 7453340386469849055280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436219409) (lf 125353654517812) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1008922871206674484) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621060246) (lf 7453340366678639755276) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 13872496543863466164312)) (node (node (lf 5972959257) (lf 1035911484024258584) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 9372062994310682837068) (lf 12819243169) (lf 12819243169)) (node (lf 9371954918371161129118) (lf 7453232285785140805654) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522845)) (node (node (lf 53328528777233) (lf 1053934678895296540) (lf 53328528777233) (lf 53328528777233)) (node (lf 114362498449544) (lf 909820591069544490) (lf 114362498449544) (lf 114362498449544)) (node (lf 66527500755045) (lf 7453376406470775062560) (lf 66527500755045) (lf 66527500755045)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1080980466318344220) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 5903633718300100444168) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 7969786163542802956324) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269899) (lf 981868287690473483) (lf 1269899) (lf 1269899)) (node (lf 96768366002312) (lf 1008918473160097836) (lf 96768366002312) (lf 96768366002312)) (node (lf 1728595) (lf 5682272791614206427148) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 909831585313407038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1053954472319729740) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 1035953265466703924) (lf 434227) (lf 434227)) (node (lf 16711884953) (lf 7969669061156398088212) (lf 16711884953) (lf 16711884953)) (lf 140204243271902)) (node (node (lf 32437539397651) (lf 954846689523826712) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042086981) (lf 9150612004428334268512) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 6272613645666841002010) (lf 7181492323) (lf 7181492323)) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130181) (lf 1035920280117411880) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713499443340) (lf 6493992579054663139336) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315693645) (lf 7453340380972290916390) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 136348770959388) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 1144039658134208556) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 693631315408535564) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 999917871512141912) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840614172431630340) (lf 1080983766665396314) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544167936022) (lf 1144026463994478650) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 122610245066907) (lf 720657311219318804) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 1279039888305635348) (lf 9150503878454858579992) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 9150666050922397696102) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 765696606027989018) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 1035920284480454790) (lf 8633995053186144632872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040730831) (lf 7453277314084833198088) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 792726999885283370) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695919) (lf 3892740107) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 136347495383092) (lf 7449468971) (lf 7449468971)) (node (lf 16577667271) (lf 6494019602851450667020) (lf 16577667271) (lf 16577667271)) (lf 8523800679)) (node (node (lf 1677910037) (lf 1117021358502264843) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 7674755343157132083220) (lf 123710025195727) (lf 123710025195727)) (lf 3195157)) (node (node (lf 10805829783) (lf 8855473066865280729112) (lf 10805829783) (lf 10805829783)) (node (lf 14027382981) (lf 76974069186572) (lf 14027382981) (lf 14027382981)) (node (lf 131407143526567) (lf 7453223284083444187168) (lf 131407143526567) (lf 131407143526567)) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 9372062974519473537064) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396716473473078755344) (lf 5534689831825006821388) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9372026984762366017710) (lf 7453376415266868084784) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14026940557) (lf 128651921014836) (lf 14026940557) (lf 14026940557)) (node (lf 26941055115281) (lf 1080980466318344244) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777753) (lf 882782499758440460) (lf 1777753) (lf 1777753)) (lf 16712122584)) (node (node (lf 119307280507029) (lf 756688303235072024) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 7674611229068567592982) (lf 53332689952801) (lf 53332689952801)) (lf 3277089)) (node (node (lf 10625756950164750401552) (lf 136347495268380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663051) (lf 855780694075883568) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 8191264183819008819232) (lf 66527500754985) (lf 66527500754985)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1117015860944044060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710733) (lf 6051225685288554807304) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857656139978) (lf 855774096133701668) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42334217805837) (lf 1116976278524854279) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1117004865827602476) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 7674521151578461880332) (lf 6107586579) (lf 6107586579)) (node (lf 132507124760752) (lf 936857581124190278) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 1117004867103031372) (lf 12013756563) (lf 12013756563)) (node (lf 3557187605) (lf 1144039658134208564) (lf 3557187605) (lf 3557187605)) (node (lf 14564368537) (lf 6493947549655459119124) (lf 14564368537) (lf 14564368537)) (lf 1148553160883421374)) (node (node (lf 85232590831888008332066826) (lf 1035911484024455192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 9150639026026098540640) (lf 13758931139) (lf 13758931139)) (node (lf 15369789635) (lf 7453205266386399789082) (lf 15369789635) (lf 15369789635)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 92362869473320) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465223) (lf 7969732104954111623176) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 7453376409769309945894) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 1080956277062172679) (lf 1187979) (lf 1187979)) (node (lf 59926672416781) (lf 1117021358502264876) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486509076) (lf 7231844329804901122060) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1859795)) (node (node (lf 954846693886673028) (lf 1117015860944044039) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 335897) (lf 1117015860944044090) (lf 335897) (lf 335897)) (node (lf 122060489179290) (lf 7453232284685629177876) (lf 122060489179290) (lf 122060489179290)) (lf 3178765)) (node (node (lf 1302559) (lf 8855392002071987912728) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9372063010803357253738) (lf 1630279) (lf 1630279)) (node (lf 15369781444) (lf 7969849208440028119066) (lf 15369781444) (lf 15369781444)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 9150566937645734903848) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 855758702970912776) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 7674728333653995716650) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 116553870114823) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1008918473160097844) (lf 11879702699) (lf 11879702699)) (node (lf 14967005335) (lf 7674611223571009454092) (lf 14967005335) (lf 14967005335)) (lf 16712130791)) (node (node (lf 1677910025) (lf 1117024658312331376) (lf 1677910025) (lf 1677910025)) (node (lf 69823216705567) (lf 9371972922318135263308) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321375) (lf 6125012669280108625942) (lf 15101321375) (lf 15101321375)) (lf 3277079)) (node (node (lf 12819095707) (lf 9150666008041444212760) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 909811794976522266) (lf 14027382921) (lf 14027382921)) (node (lf 135805189808295) (lf 7453250305681208459296) (lf 135805189808295) (lf 135805189808295)) (lf 3162443))) (node (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 3288670217) (lf 119852807651372) (lf 3288670217) (lf 3288670217)) (node (lf 16174948559) (lf 6124985642184786214924) (lf 16174948559) (lf 16174948559)) (node (lf 9372022478413690945710) (lf 8191264192615101841456) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879587985) (lf 131950724382772) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 1026940568519524404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 7674755338759085572108) (lf 66526963769369) (lf 66526963769369)) (lf 1007707)) (node (node (lf 88520954912905) (lf 8412471985918548705304) (lf 88520954912905) (lf 88520954912905)) (node (lf 97322144410151951708749891) (lf 9150639019429028773972) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457250336) (lf 792716004769005590) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227941)) (node (node (lf 15100813465) (lf 116553870114844) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 909831586588475454) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 8781587015776552484896) (lf 66528037642281) (lf 66528037642281)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p35074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e439550399cc20f7c73150378142000c0ce503588963d9672083df1c7d02f605e85771ec940ce0488095055208247c88e08a0633eb469f502f83b6160c101502d8ece0aa2815c56f205312a42a04fc38cae1c723b3cfc30ecd409e8109026a047099c81150279c6e40961978d80a04709b462b502186560cb46b747e58f921f92787c04d1e1d02260258088a03f120c218476390da1d8a7dcc08d01c20af401f80a08f17005c7dc878aa03b025c0f0900ea037075c06c5019805e0ef280bc20d047940561e984f09f4b3e941544edb81323b6a05ec0ef088202f23a7c74f0179404e291858ea023040c22980d8a01f040c806c45501b1402e246858e811305d404450098fa61cca803c37d1fe14016081874c8fc31f543ebc86f0fc11d3604c82df01b1104604d84108e93018405e874910da1ccc03b80051ea501d605e87490e9a21b442f87330fae01d400383c2882b026c20a500380da0b8406c407b80f63e840fa5001855200440ce4fff890a03627fec0771ff73e7c3c94feb81ce11147f54ff9887a01847c24ff7817a1d2443687ed08e53f6e3b2886f1fb53fd6030800700e91d4e3a980bc9fe701840ac814c9fe3183c2004fef8aee3b927f6cf9f0fe13fae141872780c21c9a7f4c74901791cde39b885f0f4e0c127f3c06100f53d3605e8f4d06093f9605e874910da1ccc03b4f539ea6092a7f1cf070609216643a88590d6d3f860308263007201ca7efcf9f0f4d3d2e7a5807a9fbb018403a4fdb8ee607c27ecc061007601d27ebc57708e93f562bb8fd3817a3d967b281f49edf005c05e8f6f0e493f46172867e8fbb1f243ee4fcf841e08e23a5c74b01793b9605e84751dca1d227e6c2e50d313f2e7d081f09f93083411c42a3869a0a8a7a2c06d1e893f1e44187bf90ea1efa7e2c75d0ee93f0e42387949f830a947dfc0a11f7b1e5c40887469f77025407a8f909f7320443944fb785c2094a7dac70310c621d44394fb387a613d2398c7310ff93d161708f44900b21d4402486590ce21923a8c75101791fe643a87f89f63077c1b44faf86360d741a94fad81e63d227d5c0f902f202227d4c45701b13e9e078872a9f4b02f47b787909f4721b43c7478790be1e1a7d0c7751f3f217c39b4f9b80ca09a47cd47bd91021ef27bbc0d506d11c8e152878f0e463dda7cec7911f020c0a7cdc03700e51d0643787409f333d3c1814f978f460c1276ec6b70e063b7442b470d90fe1c32796c6c71e5a21fe3818edd10fd3e56763881e9f2716dc7acc6b71eb2207a7c8c05301493e1e048806504163e1c15287851f1f21bc3c8478380ca3e1a395c095009202921e2c7830f161c8c39587330fb60f127c6c74d01791c9e05e87490e9a1c8c39387330fae0f161e280769f17217c3eb4f898f1620443ed4f878416092a7c2c37d07953e0e05082ff0e823e0643787a49eff026c7bec45101b11d7642f875c8f571cac3d543c5800e0f127a4c0951e911d6e436875a9ef701cc7a5c0bd1e961cca7bcc8470ecd3d767ae87829eef1e8c17f4f7590da1e0a7b9c06901113dc643787648fa721b43e94f6f90de1d2a7b6c091059603ac7b34f6b83e21e0c43687709ed3036421d8f6783e202f47b2cf4b0ee106a604b81a89ec702f43a687270eba05327b0c11102a51e26393873700f51d7e3af88470f113d7e3ad8f5d90da1cca7adc1f102661dcc3abc86f0ead3d6644088569eaf03ac7a842438132090a7aac72b0f1520ee43a883a9ea71e2c05e872b0ea1090e17482b0847708ec00f8242835b025c08c81ac9ea30bfc7a7c0bd1e9b1e8c7a5c86d0e913d2602880a49e8f01b41768f45841a094a429c6910e5f1cbc4294f438da21c2c764cec90ddd3d06010802f04713cfe07d83149e7b11942184f3b812e06b279cc65d0e313cde1d584c49e6b085c10c86c49e67147437847318e6221aa798c081031d3cbe0cc81b69e5b1b447924f278e0615fc79388729e573be40184f298db21c32793c87510293c9637d870c9df721fc44087ae8f631c0c77d87b08deb1b8428986f490b7216c35b448b89161a7a3fdc8670ff53c8e36e87188dbf1b7c3794f21901620743e248039102200a78fc6b7100e219c42d4f1d90ce1ec278dc313061603622d6c02b005a16b278cc2e905591f3e17382ae87330e6400b87cf10da1c8278bc4090861213637d87090d1e21fc440884c9e2b219443388169e27083c1564f1189ca13740914f0f80d203ec146808889e70e242794f0d813611641c484149e17044409e4f099e1217b42fc8b629e132dac2f78b609e0f1e0c43687a29e073c0c2784f05908e1d7a781c1db0dca15ba780c6311dff1b242dd8efd8e06208c77dc86710ed3be610882130d893bde34c86a105ca3bd623180d89de71ae435f84ee9de31b7c37b4eef8dca2e8a776c0f903ae05e41014eeb8a421be2774c6dd0de93b9e3e98ee590da1fb2279c09b08b21032276c4f30d7613b2771c3d709d93b8604d8383085a11442064edf8a5a1c0c4018edd910221c276dc2eb05613b6610a82ac9daf1bfc31683fd0c293b56431882190ea2082769c2c11da31c0c3cf885510f13b3e37f83fd0a653b362ee8ebe9d9711f424780d89d932184763c88110fd069e09081a69d8b129425380309d87147c4d14ec1951218bc5944ebf842a0b9c12d4ebd8c661092377c6c70ddd) (ReplayFast.packedGroup 6 0x18407581c1059602440b583871c12014c05280f71c823f9c813c7330e721cec40e87770f5607d42358304a0231dd4803cf9f1fcd3fee0e081af006e3efa7f8c42f014d3ef61048039054a3fec0394f29801237640758fa70f4b333c0d882b70596024479480050e451e3e21f881c8e8700fc10480a11f7a0a9239fc78f03ce39142209034870f024415a900680130b2c3b38ff1199e0adc0708009070e097407c8fcb1a7e06cc085803d01421d0c39f87591f460a941048e09009a3dcc0aa83390265002666780e1056e0b2c0048d3f036600f47944009999e0024624803501c20adc16582a785fe3cb43d34009a02238240bf80f900ae038415b81d90596024417f87230f4a00240028f8f1e520a9c0ca8f510f1e009409e501181c20adc048900784121c8a1c3c27f18910e161c383850d893fc67d38c4904fe3fc47c08e089fe33fa48184feb8dca157438b4fe985960ad4021822f84120c84152822f1faf1dfc3c94fcb81f205fc0258f729f8306cc7a94faf90e6206c2bd4f8781c200fc15e8f289f0b1fac4394f8381ee02927c0c05320813d4e085887c9e873e241e54f2d9f3e01da05ec0ef017901ee030807a8e470b2c391474785aa1d1a794c08d1f053af60328f528e1b1bec386488181263faa1e2c067078921f616a8f8085470244151487b88823f5a43cc2cf060921de0498ff090eb024c8034871888e3e12437c6fb1e5921b6037901090cf070c7f9485f85a63e1a42dc7011f5d215637d8f4290971bec794407780c201da039c06100e501e603080788c2b1bf430a46178dfa185a309c6fd0c25184637e86108a631bfc298452d8dfe14b22dcc6c90b710676047819c854b0244152419f811e067a1e3c067078d028604680a087ff024c1ff43c380ce0f0a1e5c06707950f2603383c88343023c0d0424b80ca092a0a6c0630299028e04680a2909311b475e43238d9a0c8a25fc6cb097d12f636584bc89771b2c25d42a981220aa2200c09308011c2637d870886a31c041a845338dfe14ca297c6ff0a5d0d56380835486a71c041a944b98d9612e2385c6fb0e150a9e04882a68b771b242dd45b58d9216d22dbc6c90b6d02260358088908f219c42d482f90ce20ba3dcc8670f71208e4338822908b21d4438483390be20ca3ffc85f0ffd1dfe42f877e8eb3217c3ac481d90da3fa2390c86d0e411f7e43688448f9721b43ef47c78f961f1a3dbc7cb0f6d1e863e587a08edf1f2c3b7481b903a206a405c81d10151ff640e87fc8fd720743f5476d903a1db21bfc85506fd20fe42a883e8fd321543f4482590aa2092396c8810e5920e644088389057220441547c98f92212a41bc7c9106d1fd63e487f4902320444244835902220d23c0c8110f01203e423880e9003211c40047bb908e1eea3bbc8470eed1c9643787248fa321bc3e8477d90de1df2381c87d0e0521ce43d870290e321cc381485d90e21c0a42bc8790e051f3643b87028d6f217435b472d90ae1ada1bfc7cd06fd005e39680168e531ca400b47258e4a005a390c721002d3efe07280611f953ede0e0904e9f5703c40248f729f3701b47db4f9180d23eaa7b2c6e11e651f3e04c87ce9e33026478c4f1381323c4a206c09b081902ae04a80aa9d9b01b4766425380da094a207c09b081d104e04d841284b701b412d425780da095a12ac06d04a909660368258855b026415642af81320aba158c09905613b6604c8ed885670264159415380d6054a053c095014d02a604a80a8834f025c0d341a5812e06920d5c09703553afe0368ebe9cdf0bc47d4478f80d210ec06c82f11c92110c2268f648ed30b2c04887228ecf409c3b387691c6d058e0e081628ed30dcc72d820b1b7a023c73782cd1ec2354c3b48cef01c20adc01e81b31f811da66de8f611aa6396c105808f1cde0b3404a80f30e563174073904302aa3e6c399886d0f1e0a9415a8f911c391d9e8138769208a40f416787671f7e36b46138cb11b66367c134808d056e082c152879120593efe1958fbe9f973f2c0394fbf811e0b3c7168c491bb2333c1a680e7036200d415b8fbe8ecf1d9c8254ffd852e08e23b3cf61059e02443b38d251b5a309c65880370416039c13482b71ffa0a923b3cf61059e072c1a6832b0ecd414660781b3180d1d9e0488ccf1a7e0adc08581b3054e1d9c0ce4f6183ae01ac0b98f60a08b411481e504f811e042c0d7819ca08b4114825407b8af201ea826c5a90061058e0738163035e3f2c7cd504b865638b23cfc8550f3d411682283728f1301843c48792a0931d940f8504586564112823c0e71f353ff60328ffca08b03cc1678769204e31246d6806101ce0d34821815502e634fc13f803700e61ccc436878f2065410e0eb903f80d6054c079903ea08303cc052503f803a029604a80a48ed31da481ec32b1c6140ee03581d702f2054a3b4d02706561da281cc441089640e2378c6e10de140de08381111f021e5e3cb81b1035e322a3cbccc3036634d23a3c091069a0aa43cb88110e8e3e0400180a0a05b0b3c800c0eb05fd3e0604881cb069a40b40ce4769859e38b46d6809103960d3481d8dd901d63e9c66782b703620a9c3cb88110e8e1da481b476581221ddc3b9884710de1e543b290008f233e043c8503b812201ac0eb817902a6044469f872b199e038415b803d03663efe7df82a68e57)) (q (ReplayFast.packedGroup 6 0x39946a2810b0366067c0ce8133026a028c0508499063e12dc31d83510f861f143f4880b084a11042964ef584ce0cbc6ba81d918a600d403987350eae054c7b081071a8a06cc09983211ffa38426e0c0bd001236cc0b18dc09d5717442728e609d530b342e686850c9938861bf86b69b83099c629813720811da61788ef48e4716743124137811e0194019805100a601540398d451c22397439a810b040e0c843ab877d0e4a04dc1ca823282c71d9c00480bd1b66058c0e681c91cce35d4734817901f2076481d811d0236135427386c51cca1bdc39186ed13ba168c4ec4163817a1cac66e80091b66058c1f483e507be399472e8e611cd2173c1978d7506ee010481d8f61020e35141e381b3096e1f543ab813482c702f43b38163001111ae7b0846a8e4739a403485cd0b9e39ac73082f108c20f8406c8e650dee1bb4452446b865e35d20b1ce6304ce36cc04782cd00ca0cbc6ba8e690d1a03e481d802521063d3205ec009041602f415b80e10122099c39140bd801202441668065017a32c4133816308d61da4075816b02de056c6138dc91ac603c402483e1014e0fa46e68dc309aa105c6e3868d087e372c0e38ff688d7099c1668fad1a4a059c0b48c271b920f9c1f483e11b82371c6e68dc3087e41d20b1c009017a099c658876702c603ac1c38da700a611ac0df80b90386358c7d38c271c42029407b8dc71d5207ac05584171fce3fb42384ea98222054c0bb8dc90af240440fb4e2188d6071c6e581bf04ce03ac1c38da7059a3494823873b0f560c1481a80c501ee0da46e387150d0e373a235c0eb04ce0e1c6d3805301223e9c613846b1a4a3d2407b8eab1b8d11ae07582cd00ca411c39987390e7620743bb87ab014a07d418280f708d6371a0b1c0bd1962367c0048fad04ce34947f48f811b4d02f600487671c4202f40b1815502b6059464e90551915058e133820b01d6024482781c1059a019482f8ea9180e058c64580571e1605dc6808fe70e661ce439d8f75103a1ddc3d58783087607d418285c90aea1a043238d032136341a754c26720be082c075904f038207a40268ea90f2e3ab60ba8f0a9d53099c10580eb209e0b340328f6d03e210ec3ba87790f0e1eac3c183050b921a043238d0705e2417433c40bd9c4200243b38fa7017a05ac13481c101d63ef4028832f1e92031406180f71d523aae8138fe69d5336247558ea902ee3c2a755c26901d63f9c0758091059a019439987390e763dd440e87770f561e0c0fa83050aea191c1b48eab0e2a3ab27d0c5791fce3e840f9502781d602441668065204d3ef61348fbd038203ac04882cd00ca058c69d8053014a03dc6ab9027212102f605e815502b6059460c9055181d02f60758267070e30ec029809103820b34032832f183201ac0f19081035e029460780c701ee319405e8c691e1605dc633857903ea1dd483d87870d021a1c3c18c6d0b92426a840c267012a03ac16680651eda07c421d87750ef21e1c3d58783060a1724323868118da0bc484080d90e2a03dc634844118c9426e38a90808e870ae43a1509982163edc099909786320d4284accf90b9e3412004cdad001238b2844d089087e01bc73b5083a10610fc0378e60a1271ef442e509181b63f9a847c81d0ea61ccc3ee908e8ed31da46cf508f80ee001c1e14fc58aea07cc7e2814ca11b41f4125508b8b9e217a844c4412112079c73f50898876110c843c0d905e23a0a842c5cd0b9e3a0c82d8e76a107110484181e71ccd420e21d844301b20bc4735508185e219f283fc77103e141ee165877920f31eac182505d8c4a16742d582409c43002413387698012082c16587670ed2039c710905d19860adc01a82a50f263e7c82b8072a0ef0f04220906f99f21394681505d86da1d9a710c7690ece388482b905ca0cb1c541b4505782ce34d40aa815f20ad4176710876901ce0b2c82e80f71be63f9c39d87ab060a1a346fc505d9f7a40d46eb4ffd82a600ac7fe503d9be6110c2208dfb0e2a37da710c76900121d9c7108fad02ce40f281fcef9048140f607383871f0234ea710d03d1f023ef41978d6d02f605cc7138d3b0216411c01b87350e721d5c400904100aa388425b8137067a140a81ecf8103b23eb481f90649f7b039c16582b51f791da6004820b01221d9c81e876919860adc07087228ed30b2c3b480b301de0384603906f19fd1da610580910ed241dc6034769859641ec83c83e507be1da415b8d0519e633e482e83770b9e41f63c687dd078d41ee1658769056e34143468fe320bb417482f50798416024467f9077856e1c8a83ac3770b9e3d0c3c150738d0e0c123c5c78b0f0541c62e7843f1d7941be82f8d0520ba0f943c68cf307be1f7467c906d8b9e41ae1bb83caa0d30cbc6c450678dca1c5a832c32f1ada3fa468a50638dda1412830c48d0d41417607c806903b2417282fc32f193941763c185cd0b9e40ec6838cf9004a416e178905988c20362827c091070e1c8c15b8cc4a07b00243b3903d1f5a30c4827832f20af35a482ac1e320a704440a9504f82ea410a81ed03d1f4e30c2825c4830d413e761658f9d054941163188844a0870cbc6b4503d81e63e9c6078fe9187640d602980a49e533bf42dc476984161da2004c0090502391a3a2c7450eee07c23d2c8030a8e14b2004c0091bb203ac7948c490f4a) (ReplayFast.packedGroup 6 0x674109c32b19dd06767d3813386563172020c0091b5a04cc6248041199e06743ac8dd90382084c06e803503e21d9e3ba8f9f1fb91d66004836f03391d162c985b88e7f00d47ee421383620dbc6ec419d826631240208ccf01ba00d47168dad1c6e084c0ce87331fb9084e6d68041199e06c46ec81b31a7e38dc0c1cf61204101060998c49008200247dd82791c1101060048133189236b40c18dd904261cfc01c80408e7f07047df419d869a0b543b18fa3033a0044154421381ea06bc7a48d3e833b0d340e5819c830700240998e2d1b5a22a46248fbb1c1200e407a82d5069a40cc3c98f9f00f104ce7168dad001201a407d813304ba3e9c66787591bb207040d880df0e5638dc4f48e09009a3c3c1098175030635bc721810d1f8a39140f3873f05ae392414e87688e7f037c07d81c103621cac71b89e91c123c3c0ba8d6f009a09743b3873f053b009c11c4213801238b40998fa7199e36b43ac8dd9038206c412e80df0e5638dc4f48e09011e34fc01e82130e8a028414e8fdb1f6d084e02680df01f607c43bb8239004e084c39f862511621d3a4f4c0df18ad1cae16a834d0e551d66667825d1c5a3f2c69f875911530dbc71b47599f8208141048e09009a08e2099c0091c5a36b40998dd91f4e333c0d88ce71c121d6414689e5053a27a23accdad1c5a04cc6ec8fa7199e00246738e09051a1d6471b8dd9199e037c6d681b1038203ec04788ab11521cfc7b34ce781be06c40e08c57807e0ae43a280a097f70b8c0f3900e97e3079c3b4478b84120a947eb82308eff142c2508f368ecf070404780631ecd1d6616a834d1f4e333c0d880df0e570704824431f86ee0f0a099c00906de04ca117c03d045d05f632c80d8826738b46d680091c6e3e9c66780451c120a340268f91204101160e5834d05aa023c104803f05720aa43c98f8f0efe08c472385b31c760f6c1f28e3f1c82019c071843f0e9501067dd8e0880131d9c0048db90082011462b816b02be059c6f0817d1af90116718872b1ca638c409980b3008a2fc46f040458166394c0228dc0826738c4729820b011e0b4c0998de1038205bc0ad8e7d1afa135473f84d91d0239dc2e7813788963af2099ce3103b203e41978d7d026e0c7c73b8133004a40ea099ce310eb239ec034808f05a604cc0e68e7f0ed23a0474185cf064f1a0c3c1864d0f921e32099c06904160b4c099431f87c239f40b4817d9ec2353209bc2d3026e39ec1ef8e811cee173c3c1878d0fba05f2099c31f1d0101160998d7d03c603c404a80691ca6082c04782d300ca3eb46a6810b02d239f41f383e11ce63a0473b8377008a42143c5413382b6055c6f08fad1a9901060048db91ca638c43b3804118ae408c1978d7d026637840e08327057e339a198c7331fcd0c9e04a80e50382078c035808f05a601947f38733103a0c9c07b81371cf50c9e8448eab1cf60c9c73b41339ca60cbc6be81e300d604cc06d80e901ba39ec6738095064e39dc5fc8e830ba20cc25fcc1e300d639ba198c2d30f063d54052873b006601e2193c2d307ae3a04739908500761e0c7ae807882670cbc6be81e300d6082c04782d300ca2fec5fc8fe70e661cd47ba87410eae1e0c19883271ec2353408580370e4216640998ce7036604d4051849b07221adc1bf85cf1d0104ce04a80f3210a3a02020c0091c621cac00481331bc238c47298767008202cc5f8c0ed17e13aae21d844d210d0c7e8428ebc808338c46dc8de103820c7c67381b105a63a040208e770b9e3dac3c1404187be0f841ed8e7b1cfa39cc2bc8423008207cc05187410ee50c7e718832f1afa078c0e080690416023c169809501e23a048428ebd08760c7a099c0091c6204cc395c26f1d0104ce0048e531c6204cc059872b1b83339c0718bf19cf61d661f287591ce508be15c822e8eb30b4c1ef8e8120ea39da099c0091ca638c46dc832f1afa1d9c3958ce70266073473f8e8102f203e40ec80691c6240ec01284e709aa13943b490851cfa1bdc2f486ed13b111a60d98742863f422406c8e7b05e20f7c741844d1ced05f609b8e7b07ca0f7c7398e7706ee173c1e34137887e110473b84e51cfd04ce07c81d900d2082c04782d300ca40ec7b08025020e35340d9803d1d0242143c18ebd0f0a42243a087570e4a39ec051813507ca0e4473940bd80860c8409940098ece02f4004815506da377c0b2815b1a8a41546ba40e183c6054a004c009017a099c6d9876701c2377c0e0817d18a604dc66e82bf806a06c47df413780ca0b34047826701d607041978d75057e398c09b8f82857f01ec73284d51cce11047ea417d86ae0cbc6ba81e302c636cc6ef80eb059a099c1978d75038206c40f887750eb21dcc3a08f7100ca023c3b8881d0ef21eac18282ff057e05f4193831e82fb06c40ba817d1a8a3994085803d2132028c09a87c308d212dc3f48424863f36cc6ef81b103822fbc5f88153020e06740b9d09306a1058e7d38cdc81c302f40b180e101ce33743958c5282c71d9c00480bd04ce36cc0b18c53065e35d46e08cdd006a01cc399873b0fa63dd43d58173017207347338267059a0c1434084e51cc20c7c735c24b002a0f2a18fc5c91d5639ac231909a82e7099c629803500e61cd43ab87410e661d8c166832f1aea0764047806506ae20740b98ef5003a054a0b9c17b02e6))) (q (q (ReplayFast.packedGroup 6 0x66e020820b001201ec058819f04263e9c0cd81791e1e0aec0f8810b10fa098470e42bb8656354c677822f1c39066e0cd9024842731747a98c0e8337082c19a819a83e3098469d419f83e20cac0cf41f1826637847d38212833f354c0d78dea813b198c38b408983820afa03dc00906d601ec020832b1cb501ee02080090112027403d819f196209b401a8be117be0d5c169820b00e61ccc7d182a9054a0c6c1a982bb2125067e136807b033e0e4407a809505c60b4c7ba878306de0cbc6cf8d63038e16646e5846308be373c2e88dc2833f03d404a82e306620b4c0488065103a10ec19785991ac501ee136807b039a07040df82e305a6067c1b78759198637dc01a80730e663dd43c183690e2a37ec2e884e51bdd067e03d836f01ea02540e681c1017206fc17182d30eb237dc03585990ed2117c6fd8def0ba20f143c1407b84da126c17182d3012201941b7819f0186040c35b81f1006a330c67f807b1a0213547f38d030e66110440e41f184160b4c3c482a90122019403987330e723dd440e87770f060da481e82bf03e233fc0cb90770e41067e16982e3012201947f387330e7220743bb843b0d6e078c2cc8369004a054c0cf803b006a00dc6798cc3191607d40bb8d0100f615d467f8d0307ae1c5467c844d1a0d067e171820b05a61e241528fe70e663dd415487010d6e078c0328091103a10ec2cc802502a61e0c36d87390f761ddc39a87570e820d3c1e082bf05720aec5f2819f1a6a05dc6fa8be51bf21bb41a587478f620c8a1e0c2d31eea1e0c0328091103a082c6618ffb03e207d4645819702ee1c8468083c10aea41ba35bd05f057e410a24dc36f04da0b8c04a80f505a60194048849b0e66207421d859920861adc7fd8d8c8d6f03d47a4459980d6078c06c449b84da3f9a04ec09d0e8e01021c8c7331fc23eec6d3437f8dca157438d409d81120104169809100ca002404e80f501fe040c4f4837f19de37ac7488035036209b41978fa100e63604749873309aa20742208e9486ff0b4c105834d055209b43c4409d81120104136809c83e71cf43fa8474834333147e08d3a833732747e08d14826b07940a9409d81120104169820b01220194004809d0342072c4f48bfd17fe07cc677803500e61ccc39a8f751f461d043ab878305521b6c1a7819503363d8405187211aa6166409a849b07221adc1bf85cf1d2d07ce0e589e905a6082c7d68d53021600dc03987330e6a3e8c3ab82a9032a02f47dd8e1c833f1d8c0cf41a180120104044837103420cac67782bf1bd506860d08deb1ff63d246a941a185a6082c1a687890551067e08581b30e42067c05181350b320f0424e83911c410276169820b065e36041a682a90f263e7c7f080731ada00d47dd8c9c8113010400481a1013a309c0f9832f1ac602243ca43278cda1c5a044c0b903c603ec03482e305a60dbc6cf81c71b960c9c044888d01b21da422f8dcf1b8617443c1878d0eca0c52193c0fb03c601a4169828d1b4e37343b8876917f6373c6e385cd064d1e560f180fb00d20b8c1b78d9f0f4a0224692888d0f2a06d4455cfa7196122366928d9f012a32c40da88aa8f4b03ec0f1806905c60b4c105809100ca0a346d3877101b210ec3a58fa71f1e32c415c82a48ee3025465882b9045e22340ba8d2481c30dbc6cf409d85c6027406180fb01ea03fc0818c07186231940d881c105a6024403281f10ee22074221844118da4194634409d813a038404e836f18620cbc60c81e300d60b8c3d28c07036231ac0e081e305a607c43ba87870ffe1e0c2e685cf06d231b4630871509b231a4633857520c51e960e0809511621e523b2c7c90d021932070c26f18d5027617182d30f4a0dbc3b281e3013a1d0c07089ef038236e24f7c25d05a61d0c034806513de01346dc907f0122207421d80d9004e22cc391823c93df09bc71440e183c60b8c4f78dd7038203824f7c069051a22ac06c89ef062a196431140e183c601a417180e11bad027604e8bc48ecb0dbc1698e310e861d94197826f1b1d38de2ce85be8ecb1d6417182d30122019471b828d11560cbc72087651ad139063ac80690f2a410a71bc32f1ad938c60d890429b7309bc6fc4d8d865e34523d2c36f0f4a3e9c5e1836f1f4e330c0e081e300d20b8c5e280e18f2a03846bec0871155038601280e09a9b195c3114bc58e561e5a3d2c7a520bd2f0e1378d048f4b02543ac806905c60b4c048806511620cbc6b487950ecb3d9c0f387648f2b0b4c04880651ed11d966c6844b0882361c1ef90688eb307040e48d68834301040d08747865636f2395c04b1d5907ce1378dcc83430104169820b0122019400487591a9a27a4718872b17862f1462e8c31069a21f43a387650552043c15d81f30f2a3e3c7bc874b10ba1e940d0472b85a61d0c3958e1d051a013467382d30e86387482e89ee8e570b4c3a1820b1f820cd46be8db902ea3c3c3958dd69c630274169820b03621e5c6188deb00960cd46b4903702ea04f26a6c20b1bc238c462e8fc11a9938c616987431c623874146804d1f224092718c20b10fa041c81d90209bc302740d98dc118ba060c8284dc18656354c025817f065e3c2c6c04db98e5634d26bec72b1ad135360c18c0e99cf09bc74b4c5780d6406a3acc759008127a60e581c11bd522c67d380a5186201440d78c0e8eb3) (ReplayFast.packedGroup 6 0x14ea4f4cf1b0d3d23ce0ef81a48927124c2c548b18cca0362455c2f10cf122a609881ba911b077c021487d907e215a3d2c11f03491e5e1eb84c48f2b1ef43b547938f8a202c298478b85d23c4a3c4c59d0b811dc63b8885c8f03217418c87718f7a0d523b4cfb50ddd1d9618c83548ec7024c04887568eb3219441e47578b2a185a3aac33d11e51d0e24c85328e530ba47d846b780ca1f6c7c58f551f1a003412545378126112440e449b803a08e2235c055014d10be3a087d487830df41a7c3cb057f402403b42bb83b60404806422f8076039c14180768427168c30f41f180760f2c0d3d0091fb9012602480a68343046481d419f8aca0676254853a8337077408c81a4830714dc0d341638d06172c32641378dca1c62099c5230b19038625485550a7502b60a984d5032101ee0ea81a4808b1bb43034043834a06a4090853a806f0ad41048f9c8013002401b80451c5a010c629837102d6377a021c1551e1e384410380431bbe05bc0ad82611cca35d426a8e671cd20f9c1f090391cba398402385b30b9e0ddc1e587d50efa0cec119404382aa3c3c708820700ca36cc130804308d63512021c1551e1e3844047810b02d2010c1908e6507ce39747878e111cd20f842d9807b1cc1011601b81550012011407080ad01ca0dc40b1815f065635a482a8dea815b02b40708045006e05540048133026e060c1098c308307038406d8045006e05540048f0f00963dcc12e83df07d23e9c24d80df02de340209bc15503063c3c1ef8fa7057e067c0b2849a826702b40708133186203b463241339f4e066a056c137008a0b4c01b8155001202b46138d251e1e08ba056c045006e0024056836f033a0b4c0aa81331e1e3e9c15d81a1078207c20cec36f07d204ca056c00906de03840048037008a02b407182d302aa04cc787819d198a098415d419d833a011209bc045006e00241b78155069e04ca070c0e1026e00dc2178037008a04dc070816b065637aa234c5ab209910be0b5905682c7059c0b58d34826f011401b815502c604dc6188183042704cc0ad90551831060e6188165181d04de02280370012084c09b8d9f07d205bc6e4413782aa3c3c07d82d30306012c7b9825d07be0fa42178137012a126c0b784690362340224dccc31bae37e46f782b9211504de0aa80fb00960fa41ef8f7304ba01a4169820b01222fec09b816f02b641546c541379bf237bc6fb85cf039a04da217c32b1d2605bc6f54213801203ec02282d30416024401b81550426012c7b9825d085e367c6e38dcd02de056c6e48d6307c2370c26a85cf087e372c0e38ebc88d334043a18e26885f002401b804502aa03ec1098469085e06fc8298758885f05540258f7304ba0b4c105809120aa410c217815b07c2363c6c490711b0d11a6109815501f6012c7b9825d05a6082c04889e9065637ac7488e9702de3a4c1f090711d1d10be821815b02de362a109c1831b3e0594692418382aa3c3c1698fa70f2e060c3a18d3b02ca375a0c1cc8b02ca330a0b1c045006e00240b1818304260dbc0994213842634941f481691b910f060b48e9282c700240b1818387820dbc0c18c5c8783002401b8155069e01121c8c50f0aba161a1a7cfcb04ba3c3c7d6832b06de0b4c6778e1d1d2e00fc15c878b10be16cc2e78e8d07b63a3a0b1c009008a082c032803702aa02b41a78c27181e05a463380ff205e31a41b781cd0882058c62e434f801200dc02282d302aa3c3c1a78d25045f369c130822f11550d3e0048037008a084e0aa8f0f1f4e0dbc16982bb03e2068467784691c3906861058261034102b6169815518ca355c7878e2504c208bc7d38cfe808b00dc0228c49015a05ac6ec40ad808a312401b80ad01ba333c0b39030815b00dc0228c4902e2390c0af8d6f0012135472284d91c7e112c6d681cd00c222a404882d502c61d4c00a87dd0785011601b8155015a012c0228dd902de056c7218d6f0222142c0a1416381220b541a68fa4808b002401b815501f602b40258f7304ba3c3c7048dad1f5a333c02288a8815b00dc69f80ad02ca3762056c009006e05547878e091a7e36b40858209012202b46678fc1115102b60aa8f0f1c12010c7d5825d064205a47238e4307ce0f8471d8e3f0b66019c03dc37704661e043944037801201ec01b80ad18a603941b88dde817b3d7412540ad806e01ec0708ddf01be058a020cf43049500de03d8009017a039401b83711b3d00de03d80bd01ba03940208009006e330c195836f19dd00de03d80db1e9201ec05e80410012084c13682e3012a03a4072820b015a02c406d806506de34d46f9810b006e410c0f18bf910da37ec6f785d10f061e1439283771bda01547f84331807201e2109c07b017a0394020820b016200240708deb1a6a0d3401b82a90f263e7c7dd8dd704c601e2070c371001102f603d8041001202f4613832b1b7a3e9c65880df01c102f6004836b0179067e6dc80df1785066e0cd80df01da33fa0cdccc301c637ca05ec0bd008201ec09980b301620cac6f580ed1d22339c1f28e9707be3a3483a8e8e817b02f402081251b8204ca05ec041041601ec05680db0012067c109819b06620cac6a98deb021603b47488fbb1c3a01241058065008602f43aa80a70e4210bc74683df06ee3a3a198c2bf021621f467780df1bd50afe69a80df1915)) (q (ReplayFast.packedGroup 6 0x32401280cb01ba0da44b0893b03320d4c3e087b9066e3c74372870102a60554045801b004e00d413680730e661ce43dd834b0d9a0c8c18e814509421b142c88847093a127c39040dd804a03240a981550292025404c80971b5a22dc18d86f11b6232ac1a987c10f8a3c743dc880b01ba04947b081751b32309473780df006a24ec0bd833704da01cc39c88d10f760ae4191834a82f71aac36786d90a5e259c2a2871a81bb025c01280c902a605540a4854b1a4205ec81d8dbf184a037419b86ab0d9e1b644b389610e3624ec2a2852e81bb025404b8cab01ba00f413680730e721eec400834b0262140a378c1991cde24ea28bc5451095136e1ab8359121e009406481530de2135428b84db0e363712378c90f019200940a983591cde36dc6e4819906ae1c0404d809501321bc418d835d12ce1b941bf87190c7a39144af88d10c6a2f6c14f89590cce254c6598723129e10d436485ed08ca394e42b872f0d1d32ce4af8945019a02fc04a8097123e12546594bdb8e02026404b835517b6424a722c63d06363ce432b895312b2165c468862f053e0d543098dd3907e1f0a429c85310ad37266d688b69b8b0d744b34db79b5a24ea659c46d013e32ca6d7c857104a16d26cbc29f033236da68ec0950132025c6538d97036a34726bec83f0c2534c61ae895a997b0d7449e43c1888a0f0243ec87d0c2532d643f870a922b245c3918914926b066449a49618136025c25485670a852486464862f11f1233604d80991a99232e46689550c6a232a466c6290c5e23320b9c70102e5152e04a8097083f107c2a548bd867a0d0445d4359804a03240a985151cde0d64740468983fe399220fce451a6206cc65e43598192009473f8cb1121e054c065835903fe163c2c48e650a8a0da420f8d7d0321107e04a80970332107c496835d0a97394c6cc441f83321b1c38084990a5e203440587c710b6402c240896112420d6e319887286b339fc48788bd1cfa368436a831b0332009481d81e919621b1c38081490116026404b835906a61f043e287c710ca1ee43b6880b10361c0c19b81b9067a0194471849909f21d0c2978db518521bbc2c0841f0a96151c16980dd0d123fda1acc02520760324658815302aa0d641ad8cb509f234a619e88e2996b032c04d80950116009c04b8d291b9232d46148341065600f403080dd00e636bc399825b0a6e20746e984450bba371245ece7f121e03240128cb102a6064445e835706e636846be809703320cf41a0832b11c622ec27c828b1b5d368619e88e8917b06446d08341010e22f26d0c1911b4235f61a08d7c9b430c6c0cc83530f821fec19e88e3012a025c24c84f9097636840da8cb49cff39bc4878e7f06ae3a0474784a1098a1b1c380831b067a22bc0cc83530f8e0eac1d8870311ba18dc4774e8f804a006c0a24e8d8f8e0d4a741c19921260d4a73fce6f1cfe3a0619e88e49cff243c73e8199004a3d8448781250036051473f84a10d8e1c0419e88c910e61db40dd809f1e6e237273fc373067a0d0446488bb0c6a0c3c47f4e7d867a22ba73dc5451cef0d744374e738a9214ba737c09b012e40a2398c731097539a639788569ccf318425c4e658aba1622730c6570d3d397636386ef10c6396e41088450d5a16da487c0c9004a054c6d688d9921e0cf446c4e539a4206d46554e45835e06c46424e4385ce085412a4e4185c20834143825482e718bc14f81728437086c10e86c49c77024416587508fc311141be83cb0fc21002718c10309291c8603282070e4138b62248e2986fa17441e54e278ba20f22712c2d903a63e32710c6d70e15387607f8e1183b20362704c0ff03b603626fdc2df1e2537de6fb8c5904da38ca6fcc0f9009a3dca6fbc28104ce09fc6264df58c62369a6f5c06b1bd537ce2ca85b89bdf106c20c8c869bdb1cbc43441a7834e0f0a0b0cc8f02c231da6f5c06f09d9378623087169bbf04040798c8c857f10fc15f83c8806f183c01b4dd98bba096a6ebc81b10e5373e04c82e901b104363108f0c821304240868c789b9b018c7b14dcb80b600c26e3c2cb04120ad41524dc3889a172c1e54dc185c20a2c18a4dbd8a4616226dccdb91b7a29442fd8b1c9b7b17fc2fc8a489b732cbc52785fd163536ce76387089b5b149437c484d8c8a11b44264da78b2616da6cfc5d51056207a6c7c5931f2536362be8d8b903622226c4c7fb1109361e2fe86ee9b0312a429e4147822606920a0c147003a05023aac6410e15144e289875492a30eb42df47558eaa1be44a845138eaa144c4a844cd875613326b7c4a31e6d35b625184c48fcf1f9c2144d6990ae1cbc34a4d638a3232c26a9c4a3098d35162408d3f83fe163a69dc40901c134d67c284288ec718ac3b14d258ff220842da86b10971345628c84c69a0f128c2654d038c7a1c22680c2910b3a0bbc33f4cff8c7a33e6187869a99e712842644cef87621332673c5450e11331604381909987215c41f8616996312842634c9d90721e6a636c30f209531a628c84c498cf0edc2e24c65897631863fe887298bb167430f4c53881214ea624c76d10e530c628a8c27810e0fd23f3c8390fcd306628a84ee981f1674603c3b10b7d2ffe2a4853097fb1dbc0dd4be5811e024c3a18499100e1fec25d4be18c5e185a5efc46d178b18cc2134bc38b42167c01849ef8946) (q (ReplayFast.packedGroup 6 0x24ac06580c901360254014801b01321c8c466894f077a0da44b38623072e0d7434b8e5919da0adc73647bb827e247c49588d10196032404d80950052006c04c88c912b21c8c466894f077a0da44b38623072e0d7434b87bb1cb1232609f891f11a20a7c46488d119f2230c11289069193037406580c9012a0264013869711920af464c832d065e336466583690cba096a464c0950132335c2a5c09f116d002606e813f0dea23442e9892b128a1c0404d8099119200244af88991186152c39189590d420a7c179889d1af209ec160489d8d963b422a5c8c3123e24ac46880290036009c4a783bd047a0e5c113889c8013247c49586cb01360254014801b0132025c23688cb12b20024391894f077a0e5c2a548cb8636232a464c91f12561b2c18d80dd0196026c014801b0132009c129889912be11b446483bd0e462564465c29f02e60cb46bb48c98136025404c88c9072e253c3918959053e337c20e8e629193025404c8cf51cbe0adc15c8e75050e388a2a5c54b065e38f244ecd6b065e381a378c5930d923b722a5c54b193e106464d454b883610746c2452b88da3eba0c0cdd70af905ee15c81ba827f0374464813f066e39f4740831b0d8e1c040658095004e025c0cc833d03021c0c5ed87c712260d4c15b82b906560cb46af8d5d02f635820c0c4b30136025431d86390a9623bc21b83b7124105ee1438252827f23240bd80dd1cfa060414f862f06361b1c04a8025003602640b98bdb0a560cb464c81b10366359c68981ff027d14ae18d862f053e2f6c0cc86c702e60d744a38961125d06060bd8da11192037473e86c70e02026c04a8099012e06044938723126224944888639013e1c0c3e389130332248c390853f1cf624b20c0c8c901ba39f436387010136025404b852b113a245c31d809f0e061f1c48986f10e4214fc4ad8d310301227636a86c70f722554465884510c62274377833d0bf233944a4489d89ee13f46a2889c8a57232406e8e7d126214aa489c31b192e0cb41a9452b86361b5436387010196026c04a8099004e025c31186250c7a1afc2c885a30a82244c12d852b0c76027c499865710ba066465e893d1d8e1c2a498c09b012a32a2295c31b0d8e1c0404a80970a56245c37888cb013e325c381832d1d1914ae36a86c70196026c04a8099004e025c39186250b22168c12d8009122618ec04f87cd1dba24cc411852b124624dc49885f9072e16d2489c54b12223b7424c89129267325c1978ca491eb0cb40b948a78ffa12e20bdc17b1cf9226618786a08ba718ec2a5417b91ea05ec69441818a8a21ba0bdc0dd11921b1c38081810c721c0c3e3831b066e05ec1a981991d0105ee19b80dd119223d46d886c70e02060431c834310ba20ac36a835702f6066465e889909421b9428684f10e320efc31e86570cce24dc49985f90b26174a0bdc0dd119223d46d8818106ba0d5c19b83430ae2037406680c9013602640bd856f114e1434779862482f7232418d863917b616bc06e80cb012a006c01380970dca1c64333825b048205ea6d8c6c70e02060431c83430e061f1c18d86d50196009c04b8db1066e36dc44e86f110b60d4c4ad83570942143437284f10e323764195832d1abd36de380863910ba20e418d829f0b2a05cc5ed861306ae066431e8137197936c6380863910ba026c04b8927053e16545ed872d0332125c2a089229af70bcc1614181867a23bc19e88f9063615c436380c9017e025404c829f030205cc376832d1af524864928949066e18bc14f893103322f6a477c09b01321c8c47748f5919213e406e8921067a23d26d2c0870a2a0f4c1f841818e0218bc849818091eb15c43638701019202fc04a809911de22f436a86390e0621143e3886303021bbc47c85f90bde23fc47a8d99861e195434d4921867a24826bcce2f04ce09841604d218c7a34761ab8718924313e4363870112421c0c3e3809b01321c8c2b886c7019202fc04a88f903030c6c14f817306aa0cb464c8d79036206cc6b38d130302080a672c09b01321c8c47c492181360264391892091930cf44644ca9890210d25fec8250f6524d63739014922b20443a8490f9a5a06c463e417b921e0ae40bd8da4921f325c6528335195522ce5fe87028f770ae415a8ce48f73026c04a848708691c8604d80970ab214fa378c9351165152e04d80990c5e18e448a44db87fa14b224fc4fb093b126425d43378136025c19b435987fa185a19bc4a30a8105ee6d183351ab9037606580c9121e0d6426d80dd06d200944b086e50e02054c6d688b712760c6c0cc83530f8a1f1c405817b0d461aac36d852f12a6151438b86670cba25644af86290e0505ee48784db06b2032401281531b5a22dc06580dd06d2258449d819902f60dac04b8099012a329c04d801b1952234415a829f194641744ac417b921e0d64064802502a636b418d84db116e032c06e836912c224ec0cc83530f8a1db40bd81b7024a0cdc098892b0697128428684c6866f032401281531b5a241a0bdc90f06b2032401281531b5a0c6c26d88b7019603741b48961127606641a987c11e3a07a40da817b066e34720bdc359019200940a98dad116e06d4487831b09b6032c06e836912c224ec0cc83530f823c7404c809702ea05ec6108337920e0c8c15c88d082f7037c1ac88b7036a243c18d814909b6) (ReplayFast.packedGroup 6 0x16543158fed9dfa16da499c6fd0b2a18ac4994fe98dca1b122f5c6e70bd51d6646487591f793f866c5857a9fb70d0c4d34fd7882a114421c4f159e2a1bba089c11302793f5636386c916393f2e36386cd12053f2635f85e08eaf18ac3ab4fc58902161a7e0c38d070616fa7dfc4ad00613ef62f989249f6f1afc35c84ea9df73bec3854fb5875a244a7d8c38f0b7d3eb632285f310a93e960ee81ac9f430e3c4894f9d844217127c9c5f90d213e162c985ed0c6236ba7c0c1ed1a6d3de636b86450e113dc607c83ee9edb19043258b229ed712644654f69895a1b127b3c0ef1fed3d8e1e98db69ebb0d0451f4f53869229327a6c83f110e1c2a7a4ca2d02622e0a7a2c6c70d962be2710c6451c413ce61d685c499871bf466146f789ee1bda79bc6fb108a218c48f4f2d8c621c0a785c629175d3bd643186ee9de7062c1f381869dcb07a41b94eab8d923aaa76cc6dd0e353b2608981449d770d7442d8ead9f8e1c2a755c6fd0c56165466147818e021e02459c6cb026222ca752cbbb0c622eaa751c7010dfa2b4a74bcb2b1d2b0d045264e938df61bf45964e9189f213ec4d240ad83ca02b2747c0e901e135862f68d6092bf03a44af42fd859e0bf2746c0ef20e538960328e24857f03a415f4163889a058a6d0c62b1b41389e2268e269c3b0b8c70e46898a221a22151c2d5054521ee076887a90f303ac43c4877889221da43ac44510e921c603388709c0f0a2470349eb83c227aa689c1e11a2537ce3158df28f2f1b943cb485f83c6217a464c6291191370607d8dc09beb17b46fa4dd985de37620c1c1e103053a061738ed88823104420784a30706132a73fc5d1069d39f604780910ec939ee236857a9ceb1bec42b4e6f8d9a1c0442b4e6d84560b12731ced10585397e28584c49cb314542764e458be2089c31c8da69c7b0b8412c407580ea000400781a69c5f083412b4e238d82179a703c04d1f91375e1438f449b930ddc1e34dc581ee02a21e2c2b520590d3e1a783c49b6f1b94254856709d536ce2b38d809b63015c0a24da1872e37ca6cfc59b0bc136765bd839716c503c62bc8474809303c40244d85894614f26bcc1e1028d35de2d380309aeb1b4476487089ad7269c19e89e28f9f08543e749f5808e16cc1cd49eb88b614e42b749e593ca27ac4f9822913e927ae1128227140927964f289eb0456279a6b3c6e70bc119de106825a8ceb19d406b86769ac3164c6fa86451b3d357e16780ef1a2f1a34772405580aa0292608cc1102be345a6aec6370b6925262e889489a8b126425c425f840e097a698cdd70b0134a632a85e49a2714e479d4d11838603ac6e64cf583a20532676c5cf04d60b3407586b70796003c00a895a99cb082c75e478385a61e0a12fc25f12b5337e0ae81c303e9314615c8c5099af166c2e04cc18d7e1ae42784bef97de31322f4c5930b6917962f486b90bc932f60e18c76995f32bc6ce81b3198132be0da81af195d32ce36887089957102430f4bdb8dc62f6a64fc6e5193d0d3e00a8005069d10be01d8fdd07361f4439a40a3885e028a654c6310301329e09684be83e30ddc0f84c1781a2033c037806b182e15ba64fc06f00d612842784c17895213c2605c15b1815303660b81571819326e0b5816702be344264bcc971d4617347524c978b9e174475d4c599b66204a5f7c25f18b12f6e037806d0cba17a24b3c6dd0de525862cd85e68467081c3ea87db0efa20d4119833d0c09257e39c87d91fea0f0a30ec61b0c3a17824adc2cd1d790f161e2824a92ab081c4a4c2db0495245679687f090bf0bb41b44799870610323a5cf3504a50bf6140830485ef0e3436242a58126183c10582a51d7a092c42f878d05f61f2432642a585ee0a943cc8f8f0f921d2c17e864c85ef0be417b89150c99251e10084890b1524f622e8619071a103a49bc19b09dd1e5e2ae85090b0e12843cb84ea9267215c41f8610901320fc404492f90c620842da492d8cba249e3718716924b1b4c37749238b2a16d2490c1d91b9d247e36886ee922f102421b49138b3616fa488c7eb104d23d631d809f11df215c3f4842a9197152429648499f0a2122464c63f0b2e1842428c3a3076a00c23ddc055015504fe4118850817b02f403b400980121bd446c40c9810e0a62004c0091dd6002409f88d1116e24c406e80cb0192026c04a8099004e025c48f809f0f760a7c4ac8723119224ec0cc8933192e096c19685a31956189c33383689193253c48f80cb01920254014801b066e1c8449583bd06d2259c1cb835d19d91eee06e80cb0192025404c8097194e32640cc832d12763364390836880130c6c09f80dd0136026437a88d100120cdc49d87bb123e23244ac829f07fa35d45f788f4919304fc37a80090f760cdc49d88d1116e247c06e80cb0192025404b809f0332325c659832d119a0da465547bb813602541d58436801304fc37a88d106361c0449586cb00121eec464895f0c6a215c41f88cb12b20a7c2e9817312ce0d5c47789530dc61c6431e86130b2216544a8894e91df1b6c2cb8edc9197026c04c86250b22168c76e86db12a52326004809b012a120c21a489d8dc63ce23ddc09b012e125c24c85411275174e365854b863603361ae8172801304fc37a88d10012033405f8495119225642e9891f12561eec14f8701113a152c16248c9923e))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc38c51ab8b7e427442851a98ac6162a8d3c1011f514696100919ea347146c26348b18cc622c28d0c2e51c11467e1b3836501b1467628d904ea33715642c54fd19fa21a628ccd199177618cc5b451998c5218b45b551978a92212a8cac3090cc21a728c9c6bb0d7a048a1dcc3b921a146462cf83a90b7d463e2ed86c4a31b126425e517b82a2063a8b2c059028543c62d085c09ed743c47b54b4d89fe2d32160c29f05813da63808ad89cab19543104e178dce3da2709d1650d3933a604d917a99c3338472a8ce90572385a670ce13056a0af46704e13998e0adc709518b8a8a36025f0cad9164e2cb45468597053e2f828c4c2df0561461e7e0840ea30b0b7c1728620a3070a7c1a84fcf8b3a17047e7805b0b7d304610782b282cf30440b38157183546060c781e306d145fe0ee811902a545f60ef8f3a893700ac24d517b870600c2005c14d001620728bcc2e9055d45de8b58a8a87170e2c20651758c7a18827a2c6cd1e8945ce178867ea2d345a456251718b3a3174312820f22cd45be8708540a2db0c640b9516b95ae0a7c5955169977e0a7c5a551678c4a196c1564fcf8b3a18947e785c0a2cb0314063867ea2c70bbc12a42a585b60a923c0c6cd0f01458636a86ee80eb019c03a515f8a521f826fbcdf7050a0a041378c44a2bb045408b86c4a2b72c942fa8b2ea2b30d045295157823613c28aac2e50e31454e24c90f2a2a30ce48a7c33b13094536278813509d5452e2f785f9164545261208290a28f2aec1158b24a28b08ac1148a3aa28716543085141867a2ca289fc33d14f544f619e8a7e97031bec37e8b80a277148c8055139958208ac59750f3a1e62172809c5610e393fc62409012891317b431f8ff088f7122423d80d8a26f0cf458551358b2e184a899c33d210944c619e8afea25f0cf458f512d824a131a895c7e507fd424e3649092a2531b9c3628d778b4a35da80fc3ab203d449e2d3824f0bcd44961d284caa2471ad4297477b8fea1dea88bc641222d44861a08a4ea23f142c658511d867a294a88dc3d307d5446631c862b157d445e2fc8ff0a22b021c1f851138cba24b434d8bfb0d3144462b587169fe318e4364884510ba3fc442788390d220ad4882510f867a2bba6d0c6c90dfa3682886c31109221a7251ec22b1479442e5fe8df2a213208c6fa49c9867627226c6cd8d1e4928f651e8a8ca20f11b46984ab1956218a4317862b1565316662c857c9e9b3d34882c5950c25248e37e8efd1245440e11389789afb215c2ca8d7ca20309242ea50ff8ad60f3c2764fff88f23ffa404c8090c2141660379058a1fb0f3c33c502d87fa10926d0cda10f992d668168b58a1f71b247f850f985de1d2a87bc2eb026d3cf61fb8f3ca1eb0be434850f3900614ba878c8070ff63512877c54509e943b641a8604a1d70ed42e150e9875a10c2873c6410db21c22872c84511061c22871c6fb0dfa2efa870c45b081d37b68538ded1f79437e23285450af543762cd8b4e893f04b424f50db8cc611fc34c4aa38dce2a8a86cc3d307e542ce2cd85c2969f0f4c6b34aa387a6179a54aca950c7618b45514a95969e18bc54a5041a08242cc54350d7893214ba86ac4991d9d434e3558e669ce7126473950d1846e171a867c6350ed143362d082350b89432e36c870a9dc73d8477150c9971212645ba4eb79d6238042bb8eb6a18f01ac034818ca18b0d0c4cd50c38b2e18fc30950c18c6a2a1a85fc343134542f61ab8372a1770d0c4cf50b983d242de1798372a16b17fc2fb8b22a16718ec5724fd786ae1c6a21bcfd7086d42c619d88a0a15f0e0c20750ad8c8232ca72fc4a11cbd42ae1a38d6a95372a6c316862f0c522a727f0cfe10e112af655e862f0c522b02854d0a90c5a18bc54f50a9957e18ec5b450a78c8a17cc34750a58762244a851c6410c221aa438550a18a4a3bc2840c6ff21012d9e236809f084d2af65dd8635157d2a6e54d8b670c762af254dc6330c6a2a6a558d0a10c6a18c455850a1975218e455e50938456424a84fc5a70d891da63638768a1271f3478e88230646424c2dc509d8b4208d42e0509b8dce1b1284cc24f0b4e087a849c38f024a132a848cae1013e2a0a845c50d13a9422609284f7098d20f6195883d105e17527e4cfc909d5421e31c8844914f229c413508586862672841c1250645420624c8e66a0ff0e5c692507b8682292283bc08707e53fd67e68ff4826712340995075906a1f6a51ec229147941ce18b86db0e5941c6315862f150541be27c8b0c9f9b3f343504fd19fa21a82733c6cb1ccd41a637d8702a0cb1db44205063861e1a7a82fc4870b154176373905787a613aa82ac4830d311b7636e8716a0a3014c055504f83fe162217bc38b05ed41361248cd4a093335c2f28dd70d39411e0c9853ca05b18ac81650438b2e192c30850418c5e18b453d503d813e10a281cc48d0d3136864118da0a06f0bcc81ac4650d4140ce18b8322a063117406c4b5996b218e431b8a9a96b32ac431d8b58a05b18bc3168a98a04f3b441624d35813e34d2053c053014d40962328426a0472ff4191501b904e20a43db87fd20360c8a810c5ef1249406e35a84bc9dab3b5448f501188a2117434f46f78dc21bda7fec7b50f6e1ff438186af0979318663084be9ff70e2422c840e9fef0fac02783f29feb117433f4ff18dfa) (ReplayFast.packedGroup 6 0x3ee62d186209f131b6c88046dd8d321b7434d4f23a37e38f434d4ee58b46199c3104eaf8a86066c27a4e9d85da1d2a74dce7f12ce273273fc33d1335399625184c71cab15046bc853a9c93349477a4e478cce178271fc0510155372607c82029b770edc2624da988c646826cdc6e50ada1c6a6b2c6e30cce178a699c4a907152fbe6998bef188134ce699826904c63862699ce0d04ea38ca697ca8515a20a7c5904d2381ce0a0c34691ce85ff130c13a82fe8dbb1b745fd8f22996715246594d1b9ac61424678c059098932fe1ae831b06a132b6320861298e31b2c366899698a3168c72a4c3f8caa084a61dc1b5035e329261cc3730b0a3bb2614cf891b9130962e786b698470bb41294c1f889a39fa60dc4f70dda1be452d4a6785d60aba532c6fd0c52299441f861121461a9443f4a65910e215c351870a84e709cc140827b04de3812139ca6504c209cc7194a659c32099c706496d8d9621124afc5f912451ffe3ff8e471d36174475747ff8ffe38fc2e58e488fff173c2e68e9c8ee71dcc0d981af197d1dce65681b51b351d9e3b38c888e831d0463f47679a6606c469147419a3606c4697473f990e31fc644844d040e0ddc4af45018a0e14045348a750bda29ba2fdca6914a208ac51d45f7844a089c58e45078a0e17dc53385f314c917de2f785f914d9141e2fb85fd0bfe2e92280c501175e17d45d345018be217ec5db44c380721d9a260c2831fcd028601c8fdc807f33c46b184c3007e02840ad816b02de306a0fbc02b1e3102862b8850701be07dc3ba8f9f007e07a46b184c319e20ec439f818f096615c40fb87750ffe02840f4900b12da25c42fc86f912e502862808c70807f07a46b184c30b12163c28380df19e215c460f81f70eea1dcc7c58f9f0ffe1d0401f85551dc100fe261858f0b12044426080590ae200fc1b981e500d6139c06e91d1201e00c41838ef909660ec439f850113ca30fa01fc4c30b1e162408883d700d6130402c836b027a139c60a800918460bc417691d100623be439f803f184a30ea01fc03f1f7231440504c25986a310c7168c38984739948c04c1f83d2162408881550269086e10d82ac982b086c78c42ff9fbe0bfa3b3c27500e5141e0f48d630986162402c8cf10ae235e43b381b101be12cc6148c150e721ea439f8c2b0dda141c3ff877503ea02dc0e28c2506d6308c60f828105fd305625988010a011d9e0d88155027a044460a8766985306c46144c2186ae3b9260fc2b7057a30843c58c1e9853037c61480351fba1ce439d87770f5607d405b81c51b7e0dac6dd827f05fe0adc15e8db50f1636a260ac16d02ba30523b3c0df1852359401a81c302b21d9c0fa50af88a242ba8efc09f131d477618d8352a3b70cf44d151d983c20692605c1651815475e3d58878981707a464d8c0a9e9f0b447a78e8ca3ab321463b91d3866a31fa8e8c02f005a0c741c251cf85960c12678c1e9239d3346678832b19a1473e1f283e70b1d473681d801d1f21472e10a82e704a547262e689550f1a20dc30142338b9e08cc1e546b78d6e0f2c00780151d7943861c190e0a38f113c221857aa38b113c32951c3881215028e0c5590a7946fe1778258a37b0bbc33b51bb8dea46e689f8a9ea36f19742f0501980b6406412051b5829e06328d9c43d08e5404602d8240a01b021c8d84fe58bf218c472ec6c91cba1aa43538fec9f2b116c206496b92d6280a793c6d706563c9a4b5c96b1f293f2e37d8cb492d70cec6d6896a9f2b0cf450f4f7da022196430f4f03943e0cf4501436183a60d847814d01861e335c350869b0b82115c6804f51895a13c2793ce211f2a37d2790c33d14953c0e07784411ea137ae02d8ce88e132054441857b0d061c226becf210a5d35c63648d7c94af18cc52b484d8c662132689c1d5012e04047be49f580c23f924b1cf3504ad252e1448941841a094a48dc41913e90c7e225831e921303f403481e7201923c604c82e701b123ae222837d0785087615882ad043a187a473c1191a2522862ce8620913711b4793488b8cae1882424c0e700ed140e39c8fdc88df18cc424446787ee187a1b1c61b081d059e1158df481a30c641a9405f8f7e0d4200cc6cf0d76226c068806f00d601a437086e51f9600640b3896312060cec450850d031e37ac0f48f031ada22842868deb0a8a1bec44584b300be1dfc1d8891b129618dc0c08f270e1a140c237846706c60d843ff8f8c82cf006437286e7067a059a46dcefd1ab9059e06880cf121223c40b3850d1bd615142b78d6d071e01b4035877f0762236c47585930bde357440f8ec710962386196832b1ae1059e1a1888e80331b8444d806b00d2008c00c88e71282240c47084f92366223c0a18166a36701ac863c069004600648da4941867a239c37091b3218e42c2473c6e111ce240c19d85151141239e19e83430a2a223a44dc89b12820cf447351b5828a06328a1c51f228546ce01180190289226e8d98dad113546ce19d88e68e631cc43775143876235b2217c377085d358623283ee8daf1b5c6b04e8d85a23a32882c62b22853f5631591049e871b347ea4ca98d9232a2119c27b04650bf616787510f560bf24afc5d11e8625220d3c15912be3c1443380130006069a843c6c9210d362e2bd8d8b1e4946c61e9851507e5396e3648e5aa35f467c38d51ad8dc6)) (q (ReplayFast.packedGroup 6 0x28d613b8a3492ff0834144825492370ddc21f83c30b66011c1bb87d50fa2246c64587dd0e7a1f6c41a8d5f180a1804119845d19061a344bf86029abf03a403b497f8b9632542e78c7f05de01b43ee873d1f16002421f806701de08bc9268c0501f203640df81d91f1a0b3c64242338c02141464783e7190e0ddc0c280f9087e3c3c63e9217008e09ec1198c7f05163dcc00f91630b9242cc1e58a4912fe1f6c1a390ec8c03141464783e7190e0ddc0c28c9524661a0c6418f0f1abe31f2282c5050c01357e13d92488c030efc27b846507d5141600480f900d210fc033804f0c02003c1be8c8b24be141422e92610b9e31fc17780d9037e076c0ec8c91190a15cc6af925d1905498621f83c8a4bf10fc64a85cb079248cc64186830b961f6c41a804504de09ec63f92539bae31f2300d253192a172c6e186830fb620d402286ed04ba09bc13d860118fe31f42d79016a4a710fc1e18505801203e4034843f0fb63e2c7aa87f10a0a4974641925324a9497607c806905ca387462b925b990a20061968c768a0b3e2c3f887d9100203e421f8463192215cc92a8c830dda14140aa8f730516496663f832b24af0dbc642525581de1a3423a52538ae632440ed80d905920bac1778c8118fe082c2e7826b0495494664783e7190d493e175845d0c36103c01782aea49b024c6458091190248cc2e78c9518fe186c3e7524b84fe473a924c5cb242e370c83a860290eb0a1403c47e386fa21d43f18f8b1b8533960488ce4a15f324c34291790ba211341f48c8f0dda181c41887d31eea42ba8bcc26b19253a3613391790f4e3a328bcc5d1089a3e2c3c390af879600544a44fe381de0b6c1348c1e9e1b321c75ec42d215d3aa607581c7001919367548c810f061e343e4864d0c16183c64585391e193aa622f81e700d2373c07c8c7b0386066c63b4909815e173413587830f1a1f24002860b0c1e322c9248f0c8f1732341ef8c888e6f0814105917919010016342826b00120b347548443089e3234648878b000a082c64082e912121cdc602478b8d0a173413582cd1fc6092a006c6850b9a09ac166825f01220034640824b05d21e3415887c90c16193212fc2cd1d7a097c1058c7d0f163202924c1bf0172490c23292491bbe31ec0e081c72495492622c806f0d0a173413582cd1b9e32043c1878d1eea1f24399864d0c163fec2168c87045e0f7c6025243817232349198c89249249349218c84a49b074c0e5924b992214e463c52498712116434284f3082a105c30584731d5220443f95243991a48cc644924318f207240e6924798ee49162728c90a48714e464881d118ee046447940bd8002003405e4749812610f43a45241865e31da91fc1cf247b139463b523b866a31da473c36d190a072c0e78c7911ce31da91cd233192548de7408c80a46b09d463e5233a4660a0474652338b9610fc3d392319f160f2283ccc8305a21a1c12e80ef192641e4917c7db0e76370c00380768e6f1cdc03b522d84de324a915c0090d061a146468c8305c621b2914c5d106ee11341e551e19d7e1f3c723885e813b0364458809d08aa1a7a8d9c3110d4203f414c4b3b8dfa2cea4c5c98b136b18ec4da4d4b8c7218dc55049898c6e26226a1c4a123c134e618d817289af34e46a182b51a95133e26b84cf0d89137626e84e31e69340e68182589aaf355c2ee91be9aaf1774177830f0d420f7c681c67705312cee37f87011675108e2118d57083a3232211c4230832322a48ac0e9122a3112078c43f01e1014602881448fdf1064622860f07ff1fbc3eb83fe80b301640a24c45883246ca61acc451c1a0a1461a4c4584f209ec6264a1592de28540968a06986f09941388c4297df340c34d419797de31140cb922917de31140cb8c36988b2fbc13b827d04ca3112914c26b186936268c28c9b8cb61a6a606cd891a89302e64d8c0b1819426e250909aa44f07fc1b952258b222542911c3ad0b8d4096812869ca4430ec42e3521f8d8e06028dbc6bf0d7646da90ec46d0b01486e04f8131037948662868cee8977126409584ba99430664650500b8a32402a73cc37120c138161c78e5e9b270ec472f480987fa18b4404852c92671b244994d2d861e418268cc6bd0d82178265cc09f0855243e4878d18836732e46c981b31a59065e138828304fa38120cac195032e3dba65dc1b3197532be06580bf06291d9e65787669c6b38d42e78e789c471af4711521798fa16cc643521584820a62909c09b01321892908cf8b0795391e37185a31c8d483e2548542a41b00bc016831ca3b304e40a7850d0319427e371909e8aaf15048ec853a8807100c2ab853aa417026404d8722a413159c8335207824a481628a8cc49f2718c47c952038aee071c0fa5201939a11b44db51f9a3f22be28ffc22105313f7e7ef8e8ca3fb118462b51fba2962c5c2f98b1aa3f30e5c57451f78682290a2ddc637085624442dd4f599eb216d2071d00900f1028e07188eb0836028a6d7c5931b5d248e3158922a3eb15ac04e51f3943e04c45ba49d38be6274a8f8c9a5045627528f7ca19025a28324e5c4f909fa272a8f6c973143213ec50f51eb8056096a332c6650d3547a631b88eea3cf36a434c51e589221a82330c661234d478e330869a9e9f03bc7a751e18a1613ba8d0c31923030a7c1aa51018db21bec851c35d1969) (q (ReplayFast.packedGroup 6 0x49520bcc27b19250116645837d079501066498041030a32241328233051231f448d8c8d05460104119828918fa18046438047030a32241bb82651926246c646828b00ce011464284f7065a31dc0eb817902a60684083811d18f2023c61c8c9109d60c7c37387d51d7e1c941048c8085470fa46474185830a09960208c9304f60a0463e8dd7190506160208c93001203e40c281d70c02321c1328c8305160b84801897f10da116464784330846306a132c0f919260024020818504ca32543008045190a1a1418082a304650c066498c950d0a0b3c1798c870876117c22984591922323434e8c8b0866108c0e98093123210b2151c041051231f40228c85059e075c07c806911e232040d082b5041231e418087910545099617791fc846747340c2c041008a496a077c32d190901062828c8f00820f8464440418a0a323c0208c9107ce321c0c2826504ba31fc649800901f201a42e7837708960f2c3ed8f8b1eaa1fc43c18c8105d649cc63b81d718ae469c22e8c8d191608cc64180ef0d1a3112282c18518fe002407c80690a0a323422b873724fe320239bcc7f19261cdc64485cf0c02321c132825d18521e0a39bd2830a0b0614649800901f201a42828c8908c21cdc06c8c5703b2475239bc1850c0f31fc1788832830b0614300c3e7191e324c1f283db191a14146444185992631fc64a85cd05b6099412e81850c02323c92c828d19061bb430388311eea1f7c195824b1ece321439b860b0009180664983e907c232343008c88830b321c6498c7f0b9a099412e80f90d061a146468c83051a31f490b89550f1a1f7441b8605191e06140208c9107be113c644837722c51816376860484cb31fc64980f924a2325483a8c83211a3c3c7b98c7d009e099490b91c90d061cfc941c3df191941d684690751912324c342826b1bf20f6c92ccc7d242e4722928cc7f19264964641907519124a0c8468df907b6485c2e38a34a0eb41d4846c179248141d6649826b12fe323c2828c8d07ca321c1bb85cf059a37e463e8207211925fe649818507d237e464683e118fa246c644483386563212022cc93106603e44bf8f73030a323c7c882ed00d200240228c890a0a323415d8e5892ff0bb40ec80f900d20974144828b18fa320c6498009008a0364644897f08ae323448dc91b0a0a49424bfcc950c02172c3428c8d07d211446478c8b0dda23ac83a860690670bb40ec8069003601340278c7d190e20cc12e828b1906324c0228c8906ee246c64691a7192a1a14924483385da007c129404580d203e40ec800905da03642298c8d08c23254341845f192210ec1b78c83050203bc82d86ed0ae611d43f888330c1201142e4897f07b6485a942c3dd19194a0e23080f900d2026493fc92105d6321462b923aa0b70f846474f998012173c2e68c8920b632527b3c0eb18f6099c0778c8d01b601a43c18c8101320cac1978c8518ee24845fc8453192a42bc6444e8f85da3a3463f4dc785c20b8c3becc7f0c070cd4642442d8d0e3d9a152c449054908c604885dd1912019c64980db018e030c06280bf0462301407e80f924d6323463d8c83087e1a3416582b504ee3e6418181c70f5a32443fa925f01e2323a118c209044217746448c930b92036c063803904fa01dc1e087330e6a1cec6458fa30c061df43d58c8305960ad46e382310606182c90b868d07063234216840e8c07040c6468603087e110c64485dd1929180e0818c8d0072172430182bf1911180e07f8c7b0206323401c8d5f0b920884399873b0e7a3dd441a87f524fe31fc2ee8c95192609f434186031d1e485c940c3d9191d49fe10482d304c6092a267c103191a10fc2209245191102860818c8d018a0cbc63f80a124fe096a050c32f18fe03142678c890142096a267c0ff18f603ec6028103191a036c0d340a181b603ec6028103191a03fc63d832f18fe085c10c8159099e323c05085790e721ddc66f527f887e110464484dd192149f60aa815902a631da93dc2cb056a0bfa92ec1d1039a071c63b8c7918f6068492e8c04a4f31f4c7668ebf191249de2e483c88ebf324c34682f308ca07a40828083010a0f84647816f05021d7a7f7c4411fdd49d62218c8c8e27060c0f382e906d21c4c10d5273865e31fa938c0fb190649bc1408c92a4df03e463d80fd191a03ec6418083010a0f846498c8f0d1a05743afc6a113051d7630582ae8027004c00a814d0ebe092a008c7d90fb63c147aa814d0022092a005c7f10fda1d74005526d8b9e324a935c06901f60362934c1c5059e2072804c285079640247f352678c360aba932c09105aa3e32802c2cd05a6320c8028c80a4c70a146494dcb870a372a8b1c3cb1b8617242e78c9518fe0a2c8b1801f1ee5010603480f907ce076c64383e107d232246468377087e324c00482330c02320c23180d905920bac1778c8118fe082c2e7826b0081497e0e184d518ed497664180ef04ea00e403b87330fa6497463f8fe324c5497664180ef04ea00e403b873b0f561ccc3e9925d0b92497c931cc9524c311744758c8aa4bf320c13a80ef05a241e43438e4306060ad4640525d9ff2322c22e92391929493613e8dc180720f026abc20d042a324c10c83db0b86485c51a83df1b82355c34c4a35990231f464182b5146943b610c82151902088407d8c83056a0f6c64985c3242e) (ReplayFast.packedGroup 6 0xb7666f81f701620b24015863d05a2320c16e8c8b085b322412d82531bae172412e873f18fa370460242dd85a2320c16b8c8105ba321431e8cdf191208c40fb82c9004a00ac067825b04a6375c12e873f18fa30146498e470c3a10b43949193191a0c34151859899bf07dc6b08cdf192935860158dd899bf00941648023019e337c645845901b207dc01582d119060c341294cdf87ee08c40fb82c90056096c6ec8212846307dc1188c9505ae315e3e78c80846307dc164802b04b608c433882c90056033c1578c8105aa0c461b48c84846307dc1648023004a00ac06780d9055e32041658c83062208c492943118cf20c4412a45d78bae463a0fbcc7f05b2321416981f71901108e16d8c95019e115c802417182e2323a1ffc44308ca322c211894b0c1e0de41ff454d8b9a0b6c138824b0f1a1fd43e4854c9873110c2268449191a3224645809b10d930a612e80cf19260024614830d200530a623082a31911306e22182dd1f192126134884893eb32240d08c8906ee10fc1e58f8b0fe2099443d497f990e32241bb843f00ce026c07680cf08b625fc64a89f518f6358403480fb24d6400c3a682e318fe320464285d1038a484493249f5991210fc07680cf008203fc602900318fe174416d81dc92ff116c23280cf05ca49ac1f7497b8af211dc64884410f53495464944778af213dc076846519260fd4346925508ee110c20b8c951ff613cc3d48e370a6a31f402684e3207d252e07684651916108c21e84708f53324c13b800900de1ea4642875f17e11ea6346857901da21e43d4877719be48f2490c461019e0b94004926a923303b463f8c89040e25243c687f5008231ec13280f092130b947d448f181ca05b47ee473f8516179234bcc93054631f2217c443085d0cc606782c905a20cc2217c1c300c603b42bc8683001611d2198d26b19050bfe7ec8c86850f057464740ed81d203b417f427b84e2324a0eec26d069d07561f38c9320da321a067c0cf18fe075463b81e310650756067927282f30bcc1484109a4ce322a067c0cf021231ec02081d70e923012084c0cf03aa07a40848c050516056c63b81e306e504260b580cf83aa06fc0bc8c8305160a1c6498c05021223c40308331190a324439c8f9f0eee1cfc63d80e503ea03bc13d85710aea31dc6468c8f03ba31e4047842f0d2e3254067844f1f1910be06a80c3092a0f741f184171912321c90b842e8e7f075c400417982f2181607580e705ff31ec0208c04821318143ad810882f318143ad81bf02f21e9c3d48f9f0eee0cc4602804118f607d40208c7b0212321417f8c910aea15dc64783e919190bfe0f2880082f30bcc0ea81790e7e0bfc6448299041a3764418cc93078a325217fc73f180a0cc47cf80610c0a1d6c0df80d30212321416782ff0cee324c2e488f11922112c7c6800f20110bfe60282ff18f91cfe302875b03aa05e40698041051231ec6498c7d078a325439f8c81042a3b34644806702123214157861b1916024c2229268821306fc0f181df021231da302c1d502f21ccc3d1883106623014020828b051231ec6418c7d0c0a3afc640873f85960ad4800460582f20754649828b1906010463d80eb078a325414480d30b92093c2ee85db1912181443c91cf190a32040ef81e7055e187463c8c910c16457c64546058d1a32341f483e5191e485c30243c585a21cfa198cc9303aa05e41e28c83050e0cc463e43c581ce130217fc0e7059e0bfc15a923683ab07544908c0483ab07540eb8c7b02d624240ea81d718f6039403081e51922078c6428179037e030c06980730e763e7c3d58253239608346408c7d078a4994641844f08820c5464a8697191924260698039128231f20eac9090186007c0ea89191ee5075663b8c0503aa252c63b41d582be07524adc44113e90756069825318f6076464281d518f205e410a8c81069a07e44bd494b980a05e407281591212083463e803900e61ccc3ad80ef037e077c084c1090299248606180d304a6007c7b981511233010428a818a82f3034c48c894b02f1246e1408c8282f305e463e491999260a14602490981a6094a478c1e503ce496a433c1e303ce13b241bcf5f02991e463b087dd07911d260af8c76819f033c6494725980a0a0c64282cf01ca1c9463e803905fe0ad464082151d9a3afc1578c890b92186c1e08c8a8e7f1a14182473787ae321a392c1e91bae0dca067c0d50186033c60280b105ae0b741688c81190a320c49081e303be31ec63b810902b237ec63e803904fa01cc399875b10cd1806037800901b2373c17682e3190231fc641809104163e64073890912b5153616d82710876117c22984590ca232446468c8b01d21d242a6847481c7172c07183c88a0b0b5c64a82cb190608c40504433817602c4164837d086617248df867704ba31f401c80770e661f4c1e14433816210cc6418dd7249a31f2219c37d01760f2c3ee873d077e02c416584c11902057c8f08c76885b00242168c8101620b24081900310da115c2288c89192a322c2e58433180a472c6eb825d1b8231f2219c28b239510b616582d719063254081845720050c7e13c8c7c860303fc62b42a380720a8c64a85cb057d0a8e01c8d5f0e661f4c930427b81d205ac90142658d06324a119cc8706ee4922104c28b2472320a0d0c5cb192506166488c930aee)))) (q (q (ReplayFast.packedGroup 6 0x53621d80250056033c0a680c519260a0c1388c83200631fa0a6c25d04a609ea073c0e701663f9a073c107017203ac41b8c76800303ac63b8107050e32341ee83df180a058400080b9016605347af82fe80030efc1438c8d07be30141eb8c8700760f740758161192631dc0838023004a033c1808c9103a205340008f0501b6039c39c80d9190601e4170827118fd0c061438c8d077e03ac63b8023004a033c1808c8317f6040c642900323a50c061df8287191a0f7c6028c9301d631dc0118025019e181414180010386073c63d8c851bbe2fc43008c94850f0efc25680eb18ee07dc01180250a06324426984e3050e30140b083010172070c0e781c918f6321463c8e1d023e320c36287130b2232046028c8f01da11945e38bc919260fd4260868d05060e3c39d873d0f5620d43fa830308e618ec15a87cd10461bb42dc86088603140c64884d301d60a1c602816101da31dc083814d00023c1439c83011fce09ee13d8c7e850f140c64884d3191e03ac63b81f7020e01041ed828718f6324c64381c30af210bc0a68c950ec224843fa8c8312f6252a281c0ed08ca12b40758c7700c607dc083854503a211040008c0500820f841438c7b1926323c277858d1b9a002c43d85750dc2144c2f98942800303ac63b81f7020e140c0a680011b99140e0758748877f03ac63b802b01ae096c93943118c0a130464942ff87ba0f5c17f43018056110c6ec8c9485ff058417f411d823a3252143c04107c20a1c63d40019e0a00042814163900203ae0758163192a097e177860682c703ac0b18c8305c231fc0e6c2e31065058e0e68c0504fe018408c8c790c0a058c04781f7077e1d443d58605078a324a0e6c0eb039a31fc1768041216d07361df8163039a20ca0eec68519250736302800d1925058e07580d7018a046463c81f70046009405780b9039a07040e58c9118f632145f880411c3a0bb464a8c05190631fc1348163183e32220b1c0cf023b180464940eb8046009406780eb18fe058c06c80db023a32542a98c8b062231ec0808301190607749218c9283bb009401180cf02c603641888c7b1bbe047464a83011906110c0ee80db0bb232140758c7f023231e4047875d04bd0c4608e8c95077e046463c81c10eba047464a81dd004a008c067816301b2036c0758c7f00ca023c0fb802b0ea220441888ce50e4e194a3aec11d192a03ac2168c7e86231c141884553823a32540ee80250046033c0b180d901b603ac63f811918f207dc2248553191217443ae8c7b03821ada3aec0db0e9f010460f8c048aa70c44382811d192a11240128023019e058c06c80db01d631fc032811918f2023c08d81f71e2232440e685528623033c2ec8310823b033c2ec8c8506d2009401180cf02c6036406d85d9190a03ac63f8065023231e4047811d023607dc01687050e221c543628c91039a05c464584470aa714a43a7880f0aa50776012816301d631fc3ea8c9282e318643c8416381d631fc91680eb18fe07740b18c810876019408c8c79011e07dc3ae8c8908be11642308c91191632540e685290a6e183c3a987330fca05c23aec0eb18fe07740b18c810876019408c8c79011e07dc3ae8c9508c611746488c8b039a3e347c588ea8ebb082c21d811918f207dc4a485d10f1a33943ee81cd0fc632441be845b191507762ec8c8501d6046408e80ed0e7e323422a84510a86077460280e701ca320c200c36f18f5077663c80ed191a11446458455192214a42298c950bca010463d8c7f01da32342298c890ba2286c0f7847d170d058e21d80eb18fe046463c81f702c607340e08c9118f6118c22f8041192a322460285d103b9058e21d80eb18fe019408c8c79011e07dc3a8875310221f943ae8c95080211642288c89191a337c30581631925337e01582ae8fc710ec1e54401823231e404781f7087603ac63f80650ea61f943ae802b055e322c64a843b011e07dc03287530fca3e347cf8f8b0c1605c42948c9108be38a46444171887610041be83791912321c1ed83d9180a324c0b882711fcd1d7621d802b08c2118c22e8c891922322c294837d0eb91f56067826b04e2320c9358c048f2314f420a473f8046009406780db01da036422b8c8c8e4f182c1578c808bb303ac1958c7e885b173464943bf82360464227844d19223c4464441a1889a09741048c0503421c9a075c11d023600ac12d80eb191208c62ec85df0d8903ae08e811b0056096c2eb8c950b92094c08c8c7903ee0efc11880eb180a1e4439f81cd1922116c22a8c8b191a10b483c4791889a00ac0768c8d08a211546458c9119260df429483cb0fc61f5464087d70ebb1d74200473f8bae03ac6028c95089a09742e4808f0e4d03ae64a844d00ce0efc12e808f00821cfc63d8c8319260704075875105bb1eac1e24231823a046c015825b0bae32541298023004a033c06c8231180a082407e8c8c8463009401180cf01b2036c08e811b0056096c2eb8c95089a094c12e85c9023231e404781f70e4e009401180cf01b207340e08c9118f6377c704907883ef00ac16481f705ba325412d823118ee046c08e85d6846300941648023019e08c416e8c95005607dc12d866901b2094c05b81070f220214602815f02991e46164802b03ee096c2e48cdf191202ec3c84d61991a377c08180fd18f6320c60281590981) (ReplayFast.packedGroup 6 0x322464587070b960df46e187db10224714305860f19020854157407591e631e202ec00900de033c02e8c9500460a5a02ec05d191601bc63f842307ae321c00483dd08a6033c03a886d052d01d66498c7f0b9a11241bc825d180a00ec06780c50c02321403a8c8105be0a5a03ac0cf04161e0c30787851eea3e3c3eb8733055221dc03c834d0a4e05840d68c7880bb31fc12e8c0507ae321c02e8c95000a01d41838c8280eb324c12e8c050c0a08bc16e873a800b0f5c643803b19260024229806f08ca033c06c886d1ffe036c6ef8c831ff601dc63d86850c161ccc39d87df0f56001443c8c8480bb0e24037825d192600241eb8c87180a114c00080cf00460174641822f0e663dd403a80d91ffe12442068ffb127a186c64087830b9219f425486e51fd23be418e4075980a324c1eb8c87019e00240378023190608bc7cf860505e20bac6428c8101220cd463b84e519223894004806f0002033c2278447192a322c011805d052e0bbc2ee867680bb0e24037802307ae114c149805d05de177401880d91ffe086410b84911a663fa433e4063801a32442258c8907ba31ec60281590292323c0c4857512f9008e0818908801b008c00480cf001a0b94807402380da49ca006cc7b19060cbc63f8023180a00340ac87251925008e067871506d2003617782f10ef9000601680011912039c63c811f0242003421d844d0896111421f8c951922322c6468539082a103430c86c50e1e12044f5400d81ce31e40758c7703ee041c0118025019e0034648814d03423254084846301b2018c6468ddf203a03f463d8c83180a05646884063829a003464881a1192a042407180eb18ee07dc083806318f6070c0ea406380ea05340d08c950212003464880e3000232240758c7700c607dc0208c05211e058c3ee873d02963f9a0b1c0011912068464a800d192201d40208c0501d631dc0fb8063029a038c084908f11d6239c64540758342325403a8c7f001a3244011802502c631ec0208da9180a09a46414163829a068464a8109001a3244071807518fe000464480eb18ee018c0fb81070386069c6e68f8d180a05747c5816283430034648814d01c6039c63c8001191203ac63b81f7020e00740118025019e0684641901d191a08c412e827b18f6070c0d38c0524d603ec22d8f73191605540498dcc84f7068464180eb18ee01d463f833524ad08c60a6800d19220004644807518fe174407180eb18ee07dc35b81c30e9e31ea0d0c001191201d463f85d1001a32440a680e301d631dc0fb8023004a45e435b81c318f6010415d8c051fc632320a6c07518fe000464480eb18ee05340d08c950ba20cd464282e305d2320c64091791d1e1e0c646878d0fba38b49148c8b1dc2321a0d0c07518fe03ac0d08c76829b01d463f80eb18ee053464a81a185e2180a0a6c0e718f2003464885391916149c03a8c7f000232240758c770ba20cd43f08c850c1e0ba4640407580ea0b9c640809103ee0b84641860501d631dc1768c85039e041c0a681d518f505360208c0500ea0b84641860501d631dc1768c85039e0b9c6408091018a003464881f7020e37340aa902f02c101d60738c790242047c0158075192a175c12d407580ea003464880e3000232240758c770056053460281a718f606842e483c90fba1cf412980eb18ee0974104c15f1fcd06860a68c050002322401180250056095412e90791c821a5c704414d80023224015820904a501d60068c9101c603ac63b8023004a033c64682bb08aa31ec06c81c301fa30140ac8001191207dc03a40e38046009406780db01da036422a8c8c801b039c63c8121023e000464480eb18ee00ac0a68c7f001a0bb412d82530bae097464a81a10c0a320c6eb828b18fa324c602803902be038a0d0c0e718f21514006802b029a31fc176825b0242047c2eb82311902024464a85c904a603ac63b81d10002322403181f7020e008c6e6875303421f7464688711916056c6898c7a8463249c3944109805602440498109190107560ad8dcc82c7075464740e781d631dc073927282470b8412d40e781d631dc07382ed01dd039e8f5802b001a0bb4129819301d600040738163191a064c00682ed024603ac63b81c9020e008c01280cf08ae469c64980d918f6358407e8733180a1d6c7f9416384ba058c6418193001a0bb409180eb18ee072404780011912018c0fb843f0ea21eac649868d0609058e0c9800d05da048c0758c770392023c0008c8903ee00ac0b18c8d1f36375c0d0828b18fa32546148c0482c7064c00080eb0046009406781031212039a091c00101d61cfc073d1931a32178435f812280030004006c163190900060758c7700c6039c000814d18fe08c463c81c903ee023c64985dd192a003412885df0b92008c01280cf245609ea143c453191909ee1b487050e2e194422f87c901b2036c3a94231823e0484118400d81d631dc939800d180a039c00080eb18ee018c01585dd1f36472c1298c951926320c64082ed0d0a18141418c85039e38ec3d591ce801b03ac63b800d01dd05360759240801b03ac63b804118f6070c07380010046009406783d107be49c46468c9301b203b417882e305da3254641800d18fd039e0758c7701de039c602843b01d631dc0118025019e49c406c82f1192a0f7c93a40e781d631dc0a6815f01cd)) (q (ReplayFast.packedGroup 6 0xffc3f984590f56400c6418277056a0c0a022c0e5191a0114644844d1926002c1f28c8706ee0f2c3ed8f5502b631fc07e8069019e42bc64180f1190209bc3c140f18e9a0b7c078415b82b6002c7218c81192638f47178c8318fa09dc15a8a3682b7011431e800900d200042f2815b009a083401885a51acd056e31e80450bca002c0728c8d07ca42cc8e58c930016039464683e5242e03f400480cf146a400c17080f188fe0c52072c0e5191e01146448c932466320c34180ed008231ec1f38c87039e27d47c58c910fe225fc05940e5808a3224649868301da11340208c7b01e202de91887f0816731146454045808a0f440228c9308a63234341804118f6117c648857701662e641f0858c816718f402284530d31011664980451236011400480cf01f6400c9168c7e808b0024067804518fe02cc64180fb200502ce005804518fe355c0208c7b016632140e283df191a110c649868505e618f40058c8d0d3a230445f8f4e8167002c611404599260024198804118f6011464881c7016e32140728c830c0a1a14059887881cb0114648804118f6071c2278009066201a406780fb0e9a320467280ed250502de2278c930012010463d80cf1d52320c171926a808b324c0048331008231ec0678045017207140e08c8518f248ac326404599260024198804519061814342815d01670194004806900021e9c3d187870a6e092c4aa8c8b040a31f41c4804d0061011600480cf039a49aa005c0b701da32341ef800b1906033c0048045060e49aa022cc8904ba002c641828d18fa0a2c63f80cf1926002403480b701da32340118c950b9a25543c687dd0166114402240b78016320c1458c7f01f6324c004804118f601a406780e524d610ec0ad80b708460b6c16c82d3191a32546428c81124207542318f991912322c648837d0aee0f2c3ec880f0aa2153c38285290e5231e20adcc930012033c0058c8301ca49ac21d828b18fe09740208c7b02b632544908463191232442e781c70d6d056e6498009019e002c64180e524d610ec1458c7f00ca0a3463e825d008231ec2e689550f0e056c7c681c71922115492f845f191a2464647415b992631fc2e6863d0126144c64584590bc903960058c83051631fc12e8c93008231ec16482e505c60b7c64a8c85190217340e28ce5088611343c5400b801632341ef800b191a03f40048069019e039464a845704be0362072cc890016323412e8c930d0a03941f2823281cb002c6468289215e31fa005c25d008231ec0058c7f042a31dc0e1815b01ca08c464440e599261a34302804118f609940fa87790f56473c43c80e5190109960208c7b0af2416a118c04118f6085463b815b03861814649800900d248cc1968c95190a08c42bb8c91010a2fc2118c43f03ea1dec92a42158002033c04381528017324c346825d008231ec166800b18ee039c05a8c8902ba1eb43fa887b248905763028304816b0b3421f85cf24aa1fc47c587871cd5002e166860504ba324c0208c7b0386002c644843f1849002e10a825d20b6002c0208c7b03860b340328c930d1a181400480691fde324493783db016a110c21e8c9519162fc423b8c8523ae1fca05ac2cd00ca345a005c04118f6070c16680650c0a324c05a83e1191e05740059254842b010463d81c3192615dc2bc8c91191e085405a84d319da322210ac04118f615e464781c3059a0194649868d0c0a09741f0830519121e3c3d141f78c0a07d20eac45d05ca49aa073c04118f615dc2bc80e6839f10fc8354185808231ec21f84630309069e6448c7f059a03b421d8e8d192a11742318c8b1922069c0d6d26d0d6d069e00080cf038e074463d8c770082301447587dd0e7a06867f3818982aa054a0b1c2f3192a1174645846319220df4049806701da10ec106821518fa3204165925d1f1a3e2c1e1403799061a34302846108b23254645825b041a085463e8c8104ee00da0a6c14b192211040768e4118fa00e40a6846108b232546458c9304fa1a0c03b89150e7a321c3fa84750ae64a020a5c45f0296053600481488297134c0308c8309ca137463b816106223e7c12d80ed05da0b9c1778c85190232540e780911835052606780a1200504861798c208213401c3d340a181fe31ec0b58e4118fa00e407f8c7b0206323403880db000238f412e8c2900e63254050873d04ca31dc3fa887b015a3242073cc8f09aa3242072c2151e323212058d27b190102be01c80db11e201dc63d827501fe320a009c2690c0a00040678f9f1fce05540a98160802316742e240038e9231dc0048605190603b464680cf00e203ac4368c89016602bc05880031922403c22a806d18fe1f542e7801300220f2a001c74918ee00243028c8301da3234067807101d621b464480b30006039c1e4806d0b9e31fa001c7d90fba3c1439e8cf5000621d2071c6051906039463d836f190a0cac0718c7e81d730143028c8305ca0b8416f8c9518fe32042e682710f061e343ee80eb1c4e3222075cc050c0a320c1708c7f04e20b9464a85cd05be32043c18f750e6603b464680eb020e055403c803b0e6d041e00080cf02a503ae63b86051b8e320a073c0cf01b603b464680090c0a320c4848c9510da036464484511b860df464540e38012181464180ed191a02c406d80cf00da0b848018909201e21b42288c951922) (q (ReplayFast.packedGroup 6 0x320403b8c8d016632541eb8c87007601cc3998c931eea17343c1407780ee324401b8c7f001e48ec6428007191201bc221843d192a322c04d8bf0816701dc648803718fe003c91d8c85000e3224037800917e101de01b8c7f001e48ec6428007191201bc0678441089e111c6468c9519160bc47bf4067800e32240338c9108824a12033c00709a63222022c22f0e6d003e0038c89006e31fc2728c910882113c6468c9500122fe44194007801e02e4003400f806e31fc9368003059a002c60282690c0a0d3a003c00f00d60114222800719150116001803718fe0b340058c0504d218140d64007808a32340678f7f000600dc63f82cd001630141348605183e325464982eb0b9e32043c1878d1eea1f7439983c7000e2122007c037001d0116001803718fe0b340058c0504d2181421f926d069d00de01b82ef192a000c0228c8d0d0e110c1738c8101220bb464282c9019601b4302800b180a019c63e820d00ee02dc64480b319220f4c0a540b380163014030800103a6256c40e80330fda02ca05bc2f30016301483c80b71fbe357a05bc20d00da002c6028001006600ec0188c870746405a03bc00b180a09fc0014045806e000c0058c0504fe0bbc64a81dd05920bbc64a82e719020bb4642807701ae18140058c05008a02dc3d1924a816f0244302800b180a01840678fa30f961f7c40e92690c9e074c0e58c7b0e0a0d7c6488c790b0a15bc15489eb0a4e005443b8c8a808b0bbc64a82e71902002c6028605089a32241eb8045192501de0058c050c0a182c3078c8b1d7a321c01d80770e761eac0ee924a80cf00e413a82b5054d0116643822f0e761eac92540378006002c6028037191209fc0224037806e323403680cf08a6002406c4045806e32340368c93000618140058c05019e002406c8457192a0b74917403780da000c17980cf1926002406c8045006e3224919816304b50116649804507a23222022c5c9001630140019233192a11743348c8b1ff21f6c3d58d2318ad000e6418003192501062b981f31abd000e0058c05019e002400185c90082011463f806d0292390463e80671912172c64a802301c5019e0058c05029a0a1a022c0030012033c2e685cf192a32241729058801f49cc63b4003800601b463f806b2481000e0058c05050a003c64a800900163014067800300ce31fa001c045001e3254004800b180a0004067900307a2322405b8c8d08a2322c1be8dc30fba1cf46eb8c7d0072039403c8189000502de07680e524a50116004800b180a033c05b8c7f02920b847208c7d008a0394644886d029a3232072c00b180a00e41e08c8b08a2038e1518c8c816f003c64a800900163014067806785b6019c3a680d9190203ac3c18f750e6602dc644844d069d02de0058c051fce01dc0aa803b020e321c1ec816080cf0b6c004800b180a033c06b843b008a0d3c644886d191a1a0c2a6820b190237ec1038c7c808b002c0718c04801f002406782e5001e0362020c00b180a09c413e8c7f1c8231f2007c0cf0012008c646800b180a1174645846119123fe43ee873d1f16024c2318c91087603b40078c7f0082498c03b40418016301401c9252801f002c6028001019e09c47128fe7190a49f4200400b81e21724005800f02ba320a007c00b01e217240728c89008a3254649800900d2033c0078c8d08ae0f9406c8c8705de0bac1bb8c7f190209ac83e8782801f002c07885c901ca32240228c951926002403480cf087e1a340d382ef01b211740c28c8b0fe20df4908400b992603ec641828101e2324c07d8c8301fa32340728c89087e17240058c7701ce02dc92a400b81e2073463f80fd191a03ec64180db0b920394644800b1926010463d800f0596472c640400f838610fc03381cf0fa6207400783ca839f1a347cb41cd81ca322464980fd191a10fc07d8c8301b6031c06280f10b9200240208c7b0faa0b340e780b481e303946448c930012010463d80f118fe173c0e680c5018e036c07d80fd0faa320c64680b5059a10fc0e7c0e7197a1ada0e6c0e51912324c0788c7f0b9e011464a8009008231ec03480cf039a069c641802305ca075464680d9191610fc231837d19220f2c773887a834f31fc0728045192a324c0048069019e09ac0e780d908ae069c64641cf992609ac0728c890b9e011464a804118f60bac1788c81190a1e0c7838878839b03946448c9301e231fc2e78045192a00240208069019e0574641868d191a115c06c82f106e505760728c89008a32540058009008231ec03480cf00460b940ea8c8d01b2322c076843f08c60df464883cb038e15dc3ec8f8b0eee1fc40fa847102aa37bc0adc04f1ee503c60228c95001646fa072c045192a248464180e501fa3234020875f18f502ce0188381071202cc64340e5808a3254230800900d2033c06c804118f6011464a82f1190a07141758c81012224846418c9305de31fc1358065059218141ef8c8d0d1a21e43d1881d08820cd492340458016324c0048069000201142e485cd0b9631fc6448e4319020f7c64680ed08861a0c0728c7d009a0834018837507020e2464387ef1915039664980450b9632242e68c7f0b92002c07280c521da0952072cc93001601142e485cb19120f7c6468683088603b42e68c7f1c86320416b8009008231ec06783db07c2321c647857908ea) (ReplayFast.packedGroup 6 0x36ac15c8da282bb0a7c02241598f9a1ab42da414d83fa3cc20a5c6131ba60d420a4c5bf1c6e167c21b413f98923cba08ec515202904262a48c58820f09bc61a40ff986a09b41308c4081f710246a640f789f21da2078c46d0d1d03be28a911481db18ac6b840eb81d63944715826318e903ae61b8c4f04fa383a073cc330aee31ca072caff148a29fc7228b0081c7195c38c40cf86121992060d1ab213a2f0c42890d0817b196c0be40bb8b3643aa05cc6ab0d4e319205bc057009a0632059c3d312c102c60958c64804300b4010813c815f02bc095812d141502be50b812915ed02865608aad08da2a7a036c09b00da0bbc8184005800a33ac66482b519c502664d889b309f226da03bc2d11f0d01d631885ed0b261a3c09f85b480e72c842f98b28801f01b40074067894236ea031c63b1a69017631d809f204d011631490c28083088484140398d72301a01bc63d114100ce31a8702802b0a7c65f401388121892006c0a5018a03dc78b82ae80171bfc3659152800f0bc47084005800a395c15c8e18800b0af415b8e14800719d433e845d0c4900060038c7701de011463f800718ee000400180051bae31f42828c81061a472a002c04518fe001c63b800b180a001463d8159000202ec00180db1906041416882cb001a32546408c8919263afc21985c90bb6322c0f8861d1e190016000800301fe320c16682cf18fe32140198001000603fc64182cb19020b4464a82cd18fe02ec0028003001630140038c7701b60822006c001059632041688c95059a3b3463f4005a4f21cca000c00718ee000c000800d000a00e46ef400d8082320c0058c0504d2004c63f40058002002c0208003020a00346458c7b002a32240038c77018a301401b8c7f00ba123c0028063192900360038c7700161124223800c806f001c63b800b180a05640208c8300020054644800301b6019c63e820d1bb2324c64a8109006d019e0038c77001630140ac80411906000c06d84c301621cec3d580411906000400a8c890006036c7668830802701046418001001630140099234808300040038c770006040c6468039a4e60054644800b180a11042218c91192a17740a540378006036c1e24015800e31dc001800b087e11342258c8d1bbe003664a800d1921004e1068003018a002c602825d04aa004c00a8c828027000c06280cf020630e46468c95087e177464440018026011463f8001006709740058c051e8e0c7a000c00718ee002c602815f0066001c63b81c918f2004c00088f28067004c0228c7f00ce0104641800301b6002c60280611ef600cc01d8039006e321a033c001011e01d2022c007248101060038c77000603fc63d81c301b6002c60280611e95005613a8269002a31f41068c7e806f31f41068003018a030405f800b180a000412d85c9006233a41c08c8b191222046494015800603140058c0504ba09a41298c7e802732140038800801f08346e54007800e000c0058c05001e31fc05086e70029003e067800102a6000c00380ff0016004c00787d30006001c0818c8d087e49b41e44015819e00040a9800f0fa6000c00380c5001630140508dd70b9231f401c80150e96138464484cf07910056001800b180a001c05085c90206323407f825d057e004e0c884d91911003e001800701fe31ec06d800b180a00040678733001e31fc05086e70026323c2688f351f3649f401b40138006002c6028007001e31fc39980af24a5003e399800b180a09b4001800701fe31ec06d800b180a05ac7f34007801e32242728c9109b2323c0058c051906001c63f80130eea1fc400a8c8d088215cc3d44015801e32242728c9109b2323c641800b180a000c0808c7b02da071c2ba81f6801f320c0038c7f059a002c6028269001e1ccc3e98f7524da092c00a83c6801f002c6028c83000e31fc134800301b6000406781a0800f000406781531906000c06d80c5018202fc0058c050002003c64484d909c213a42728c8f1e6a1d2c648825b1bb209741ea8c950062324c22780330d0a0104003400f82aa320c00180db018a002c602800f0e66130c63e820d04a600de12e8fe6801f1f4c0078c910016000c06280370b92340a01bc44b0fa60f22007c003018a002c00084df09ce02b479a8ddf04b610fc93b40079bbe0642001c067000e3224001845f192207440228c76800701cc6428067001e001c644806f00163014001803718fe09a4067804518ee07240e88c791922025c5f8811c808b0114646800f000e322401b8c7f0006002c60284d909ca323c648857300261fc43d4407380ce001c0398c8880cf01dc6408099001e001c644806f000600dc63f82cd00163014134860500c2033c0338f8d0126322c22c80d905d6325405985c9017902ce01b8c7f085a144a03bc00f000600dc63f82cd00163014302806101223e34033c00b180a000c01b8c7f04d201146468f9f00ce321c0038c8907b2004a033c03b1abd01160078007191201bc001803718fe0b340058c050c0a0184067845300ce324c00480d905d6320404880771f1a3e7c022407780ce001c644806f08a6033c00480d905e23214039c1d3247e3242033cc95000e3224001803718fe002c60282690c0a0f740098c930f4e0f12007c007191201bc001803718fe002c60282690c0a033c21d800f00ce48ec0b08c851b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ac1b290fc8243048482e867485130a9c57a81dd09ee12841048b0f058e2cac363827116521dfc572846d0c660a247498b2d024241745908073059f19147294289854e2bd41638b2b14121b1c3bf8ae504e22ca43198ea3241204dc1448b02858f1bdc0ee42a783ba082458784f909f60b9a145c35d1f5907765048209161e09c4594828b165a1b9475182a715ea1b2c1638ae50c6611b44b6885d1a62205443187bd03da15ec4d085451b5a07745958b031f7a2c8428a8f62858f09c459482cf10c60b1c16e42cf854e2bd47518271165243044b641dd8e362b4c1ab81dc854f1dfc15342c78daa0b1a153c4a105162cb475186e504122c3c1388b2915ca11b41538815109e15ec2c0854503da1c5c4d0863d1b5a14340788b2b09d60f4c03942a796522b9431988450d8e0b72145c70504122c3c1388b29051636b45958121054e2b94319846d059e37b42a48b2116060aa637384a90a2a415a153c6d10d8e1bec59482c710ca0a9a145c27105160b7440b8865102a1bec59486c70da20b1c572822f150d0a2e1048b0f134207b43828271165216042368ae50efe2bd437a8b2b0da20b1c43282a884e30b74504827116320c0474986c706121afc2d0859b0d720b6418183110a2a0a2a188c12109d62a1c50484611bb245cc7e884831b8a2b9404f8cd086132a1c2e085bf12a208841c78ae5208208cc81b88f485b309c458c8209161e23dc47c82d884d331b4134430584aa3904878430385ba33e474a430191ee23e418086dd19f23a5a180c66311f223dc0d582ff86264792138c209161e23dc47c82ff09ee1bd459584f909fe2bd44d0877f09420b7c13886e523ea0c040d5831303fa124404180ab02090c063648209161e0bfc37a8b2b09f22bd43bf8ae50c6e09c4751885d0f7a282409b920906ae2c0c0ee8ad284e30bfc37a8b2b04122c3c27c8af50efe2b9431b86c91d2621cc3b68271150d0bfe1048b0f0dea2cac47b88f906021b948fa8ea305fe15142b68f1b150e421c40a88630af640842328b210cba1a7217fc3011d461bd4595892d16421b5417f8a8686031bd45958e93165a1b441808a4d1b0e218c8438a8686031bd45958b2d0da23a4c187830103d20dcc5438357210e220c67f870a86030c3c7498209161e1b245438639206a34c217fc5ef0c721da2173c2e716550b4e3b486ef0d5a24ba090c545165a1b4409042c79f7a1bbc1638b20859f1b1c5948209161e3a4c13dc6330a5504861048b0f024209ec4d08dad16560b3c27b84f915ea128416f82ff09c636b459588f711f20d045268087061e03bc8ec8299052e0e8416942ff84f626840908dad16560b3c27b8209161e13e457a84a105be23dc47c8341149a021c18791d905323be401883cd074203ba16fc13b07661322167c27b134204841048b0f165a36b459582cf061e3a52167c2df03d20dcc1ab86a108ca362a13dc121165a082458786f5165613fc167827b05bf15f44098ec717dd0b3e1048b0f03da2822090c121059e2c62078c63301e10b3e37a8b2b16522cb41048b0f11ee23e41678b2100e619146ba82d989ee13e427f8af5134233bc1d8813902762f0c2df42cf8dce0f4c2cd89610bc20bbc16c4121965204842fc82dc82432ca41678b2105be048457a42e79b5a2682090c63104122c3c596877f15ca11b41738815109e220c2bf869502423c92173c6c91d26211216fcb290c623a4c16f86f50ed22caa16fc209161e13ec27c89a121422caa16ec6f516550b3e31886c9165a3a4c43f8f788413082416742cd87421312104c2cd05ba2cb42a282091cee2b4a16ec55d05990b6e0cc90f285b3118c33d42d787a63f22169c20d006102c636580b0859b0b34167ceeb16550b3615b828a85970f4c37384a109d50b267d088f4858f17e47da8b18857735b475e89ee856f07fc6de42a98d963a4c153ca87054718d43e6428d88ca162a145c3431341082610490c11651001e22b800685130d5c569831b1d05081e10384c4850f0dc42c542098412148c4d08eeb1656418413dc30f1ea5082624682090b0d09c674986c709ee13e457a8e5f19620e3c0928a09013e23d42bc81bc8413123413d8b2b0412160c3508271061e2932138c34904e1082647b88f90412163a140c2010b1d09fe1db891284f7148413d8ee9165909ee7788705091a1a642318fd084e344ec4d0426992a2120c91183ad0b4208e4029843884cb04c40db42638b6e2ff40fa425f84be2edc3258bba84bf19043228bb284a72ee45e0863f177d092e37384f08087010c29f4233813e3b4416342318cce084a117c63b108908562ce89508417189430f82eb0cf901d632280748413479c35042078b0e3b8c2c441f789e204448a64179848a05e20fac319064507ce14781f185da096a0eec19923b9074e23686331ad107461ae8a90839f472c31041cd896a3b720e5c701063621620e4c567038712a4629412d8ae63de2009c0130d7e470a083c6cd09f604b408386cd025a1d1a083c6b518c9017e306805e81ff041c07f41ad8946102472a84ca801b16740098011122e083c029800c8357467c6cd88b0834f1b8c2b081a18ce21c5a0c6c8830f7e2014891835283131b2c6304185834a06ac0f0853a82fb28540be812b0262267a0bec9bd02522bca0b6c0f3015105ae380884482c71b8c38d4161994a) (ReplayFast.packedGroup 6 0xe3c284c46d11e906361ae91970a9206640c6443d9ac6142421e8125036d081e25082068f5b0e3c3d5c5090879081e6b18509040d06de0db803f0375072e24c81ca8f530a7c1bb47a586ba3b1c3de884b0a8a1e948ee47a78a921c323d2c1931b091e8e0cc866b90ba1ef442d46698cd219ac06c40e381c60d941b3865709160dac04e46ad8cae1ab4071448b8626122a20ec5950c721f043e188230f3e20fc2dc8331083a185a3c8c6e50ace1c6a36ec29f1fa91ab636e86ac8f1f0c3418380d88f1b0dcc337866d03fa03623c5c4a10ec1001e003871682bf11b4729415782be055c60947878dc6199c38f47858ad6036212fc36f04bd1e0e00487568efb158c33c871c83431b942b581a08ef745f46cd8f3a8ef31024118477786261dda0d5d0db03551dde39d874d2025160e07a80a8803300642c144af803212ba003c019000d12c600c84b08afb00642be430180320c0212fc01904bd0f1600c83c48eeb00646bb4761803244a205ec019017906ae00c81aa8ebf00646f540238032008a04ec01901391d7600c8bc28eb700648d74661803219823abc019233d1d4e00c91a48ea300648d3474f803227a23a6c0191161030600c80c088f7006423d474980323ffa3a3c01910a11cfe00c8bf08e7b0064807473b80323c6a39cc0191ded036600c80d88e6f00647654031803200c2398c0191d891ca62ac8c5281f7195c20480fb1956087435c82e901c51c9e110805c8d570a7c33246a980321b8c0d391ae85130e5c14486a90d56229c6ae43c387863bd2392c35701a11c4e1578a6705d21c62383c331193a1d5a37bc5450ca51b8614d86208b633c740fa41cb839616c46a246dd85d208741938c148d5b3534356888a8a6b391c27982308717066404f81ba864f1aec1c58535064d1b062d186670c4d0d4e1a983228d6f02ac3dd805300211ad604f8bd68a7f1024446853e8d671b14234c01908d11ab62d48f94806f0a6c01b46978cce249a277c56709dd199637181630e2e0d5c31e83510d66184a329c6ff1dbd0e961d284c480d7040c80140198dea01ac00c86528c9f1bfc47a406b9206006485840698d4e1abc398401980d20064327806a8ca70d0c19e888e8ca339ec07885450c7a1c5a035c06b0a2a431a034c52300d601a40ff818e8c9f142c64f464d84421e2230ec6ff0f9918361c78d6c80df1bfc6b44019803201bc0358515182e3962144c6370511182631b859311b514a62948e388c0f18a431f868e8c0b32ac35f8c528c07164c2f685b48c031b247c245e78d821af436185e721f234622f0c2212445177e2d0820d0b8106ae0d5919f026d177654084f914f906be0d7890e8bb71a0c3468e88836706643c041af836606d40d78ca28bb3027c00045d78e2e0da229ac53508b60e2a2e2c64114c9169636486cb16ed1616048808d012633722c1cec5099515fe1cb91e889630f1426444af896212ba2bec11d09563efa257c4af0061028e01e81b5014515ee1c183ad1142103a2bbce031be217446ee4573822e36c2224c58f03b6161a105c59d0892082a2b7c5970c7e2022003c71b0b12001c2c345539b6201642e2455183da28422a7c6fb0e022d2a1b1c45d06c5108621084190c21153678b90df18a514e629c89f10bde27b229cc5f10bfa28a2290c5211bfa14de2b98eb68a530cbc6c145218aea3ada027c04f0779141619e89968a07325c72744f1815e25c409889a289d33acc3428e8489c72a2c19d898e84bf1c646d4871a84a7097c12944358122023466d4431830635e42634055886a015421844e189c22d7431d8ab489c318e431b8a9e8823446455a862f17550aee15d89ef0a3e103c010841089bb020414744d59b761afc63344d38a3e1332268c6310de1133e37f87011595130e364863102d513063648922896b07840d442658f821f143fd876d10161274132857521ad122624c81990e02002c6328575027d11de16d86ab0ed111d6236869488e7195482a423f9df208fa0ecc1d91b3511c657e84f915d911662cb8f8888a71174206444f8c5218b4573444d8c5201ca224c66b042511160cc8499087f35f48ee443d89421312094c43d23de04ac0948af8887b27044b98131134910ee1a389ce886f10dc6f186851bfd10de34686831bd110ce3188ae6885f13f45a6400d875a0032216c14f1981108e25485671b661b9449b44018326216a1ffc4a90ace36cc372871b1fd20f860ef87a487b3195c90443d5867a2c6a1e5c56b1bc10f2619e8072878f0d7442543c5827204ec01843c38c6e41fa003c101000d0476373811c816b09ac05a43c18c5232b2160c62f05810c7e18f889c85bf147c16f41d5813607521dfc5a31ac90e262858cee8703128468d437d8c72424a1bbc62b1e990dd637d911686bf18dc6d043538d963ff21a7c6c71e6d0cd637e8488866318e4736431f97b6444a188c36521ed0a9603282a486130cf48a843038d8e1b34583430180ae3caa173c1f906e50b7623f865f07a24122163c48121d10a9e176825885130e5c27c8e4884e3434c07b4209892e1afc7d884b883bb3a8c3b44121871e23d2039c209161e09c459488f711f2077427b82a715ea12843bf8ae50c6611b41638b2b09fe268416f828902421b94751807307a604740a79129063a3cd471140738c7a1b1c59480731ca50b66372871b20ba)) (q (ReplayFast.packedGroup 6 0x1cc5858b1f15e221441a1864109f2267428a8d0c8b6716cc3bf89b08b6726c402786d50fae2ac423286c710ba21cc76387eb067a2a240398ae71636282c59888f5013e16cc213805d117e183c67382ba93631f5c027846513621b1c19e8a8915ce2c6c57b81a3141527a63148a56939f452c58d49cb8bf244ca4dec33d111926ce02786e91b722c5c4d091329363013c1ea839f8dd20cf46dc914b0dce0e7c85f49a18dce0e7a2bec3d30dce15f22ebc45508ae175a2bed20f20ba13d428a917e875f0cf4505439f87a600240779127073e0ebc018814f0af922ae1bf88ab1fd5252624783d306fe15747f5850f17f213b2499cb1109f22bda48cc6fd228124560c88111031d0aee4f78451057519ee22b867a8faf013c46d85f90fad006639882cd027a00c41d08018859b147c263851f059a0f12487cb0b09f22bc2484cd03052d240e0d5849103fa0c4c041810490b314541fa818f03220ed40a781448ecf1d9c2e787418e8230ec65d8d94809f013c33bc0090cbf0bfc0d544db867a0f261a08a4a850f14540ec917a8473126426d404f809e08e424686a120720a1c7e842398cbe1bb41e486770762171c60385a10d7e08e416f893c8793013c33b88590a162d641a0833d079228c242cc48310b2407a438cb7d09f22e7242fd06f15e5204602988708fcb021c2554677921e197e187804f05fe33e435084570cfe45cc069830f09560dcc043820289570c3c14c82970cee0bbc34d442188ba01521afc6e707a6142c25081f7223d0b760a8811c841300b4255914c83470e5c47a40b78d6216e2027c009016e0c7c19e8e931f6a410403982dd230e013c36390a500120c7c489838f19f20c3c16e82ff1022030443987fd20c218f43768919122a08240d1420d810e002437384a107a6476416f80ef224e1f9205bc33d06be013c05b830f068626c44b480870cbd02de19e804f125a0d7c039820d16b2217c21080b690bf0c3c1a18987010e032432fc297049e090425082de88431bf432f86c710e61fac42e88390f9a208c38187c70b2a0c3c376834310be027c4848df300ba0a7c481842112660fdc1fe8acd1f5e15144f78aca921308842d9894890bf24b44d040b7861e02dc899465f861e00242468519201611248ca869d0402197a05bc0870a3e24240648297049e217c05b824092c3147c6b649038c7a183c812435f841a013c1af833d125a29f403986c715f6240c3e3801515910d7e19e8961140a08344fe8073009e0d7c110830f13630d0c064896892c3013c496833d00e61bf410686c712c226c45418ae100ba2a0c14f8ace936325841068b59067a01cc37e86c710ba0d7c3de91bb13432bac00a8ac692c3013c106833d00e61bf41108961130344cc4bfc30f0191258611085b30d8e0d0c4a4c30f019240d44a4492d8cba227449681e700120c3c1b287f50d390836636804f809e244c66b83b5047208340594903952a2e0438140b38dce02ca214c6fd0e05013e027833d0fe1013e0278341067a28c2027c6ed127a0d044bf804f0a3e0f26424823b0d8e240c19e807313ce290437e809f0e0621cc663876f0fd616cc21483f707fa291425189611aa5013e1a0804f070b0cf4521404f87921b1c37e833d1492279c520809f0afe119437383d30a2a446c8d885e7070a013a424cdc5109124f619e8341127925fe004831f0efe243e19e91f7067a0d04487497d8aaa081a4bdc33d1645197e32f80d892e318f4659496d83320d52478c75506ae23c24b0c541024a064c0dd495b867a42fa4aac29f0a8a19924a5c07315122b5400a8b308abf157c1034949930e23d44ca493d868625e249bc9470d5124be278892382820002490c37f0aba251c3ab491b9a8a2c12357c6af09712466363833d15f6440456441a38346150248ac9150c5e0cf45468a8114fe29e40c689f2922b1b1c48c8915067a420453f4919867a42045654915853e399c358887c921f01cc5188a530ba628fa484c009061e1a8434d837305ce1982481c33d14910e9e1d385be91f32284391866d081920d641a8960911b42d444645b18b621f320cec567033923ce00485c711e6131247bcc690b8e23ce25284a7894e22c2478c46d220e42e434948eb8c5218d455c48e78df61bf45da48db8df61bf45de48c193962dcc27f89be917f2b9c03983fd160922c684e8237006121e63988878914f1bec119488f83fe0642446ca4b0be6293a440c0d301860c5243fc0c501ae125243dc50f21b10a1e231828690f30f148d148778e8e1e663ae85be8cb319643cc486d8762147c4364875868a2c9a438c0a51f76384a436d191001216fc35f85a109610eee00485c70b820eec3ae48599fea1a62033c50d00cd158e2b1871a90a3424450248498f7601241fa483789ee125c89648359c0e0fc23edc51f1aa61f6c6b6483383fe44ea418ca4b068e260222dc45b1b09087610e8622902f146c69f48138946395222dc45b094635e42a0481180121cec8f180d8901f066c90748018caa1a623fac47f092203623f9c3f31fee3dca3f8d07100e51fbe67884c68fdb0f442f247e5874200c2140c737050203623f1c63915111f8638090868fbf157400342338c7608ca3eec30d06e51f6e1d083c48ce719cc33880d88fb318cc88347d78df61bf45d647d586ae052a3e9c0030c411f2e25587608f93) (q (ReplayFast.packedGroup 6 0x1e1611082c48e4f0bbc38c41cd8d8e07343b446ab827204ec3ae46a3871e36920acc86310ca20840ac41cb8ff2072a277c4a90dca13ba301c6b1097917fe317862915111776251916f1b090ace14f82b319c5176e4cb84f9133516ce14d8cbe832b06541aa45ad8d761c6a278c5ad1fd102be27880af137d15b62b68784871b1b241c645a58dca1f7a144c4f9051105c635f8170866f0cdc3ed456b8c62180a1e5c6e507950e9e2cf83a68a871b1c2d2452b894a44920cac08f03290b6e38082da89d31bf443e427189f209c20acc6c902b104fe380813e81731a8c05c438d8c56257a182c2e1060903b637e80ec82e30e340b844b98d9a41ca22dc63b16cd051e409840f01aa051c22d447b8dce0f4c250850b229911e623d858a87f3013c3b443eb8daa1da216bc3d30dc60fc41f58085092a19c422a82d687eb04dc2b5875685fb176c27442cb8a4612041fa41ef8a160b2a0c3c153005a103a077c1fd030d013e19e83f901de013c2f990ba809f0cf402790be81df07bc07782fc87f303bc0f783f910f602cc7038cd6884f455c36243f9867a07bc07783f90bf20bf484243f9867a013c0f780ef217e0bf62918d3e817708dc05d42a183fe3fc20f7c33d01de109c1fc83b103de17cc02782a1111a0d0c17e899e87f30cf40f785f90be603bc02786e91b720fe458b442783de17e42f980ef009e0cf415089bd162e0d0c4cf8427075a30c2213c07310be0d0c4cf80870d8e18a437e8b0d15c6441c0f48858854307bc19e85f9009e1ba41508fb51b720d0c4d0899c854307bc19e85ff01de109c15089e7068640344b4444f948e13e452142a18bfe113c5238a41054228c2227c343089e40344cd444f868640344ca8987054311b4150442783de0cf42fc80ef009e1ba46dc83f9868640344ce43f5875a309a0f7c0ef03de0fd41d8833d009e0d0c1fc912087eb07bc077804f067a0fd41d68fb5137a30c485f43f5809e0cf458881ef00e6013c2278ae715ee13e437e8a0b01de1b1c3e688730ff61db41a08343149e268c043851510b241dc1fa81e91ff60e3c90f84b91a8a15145448497160a150c04f819303710fe67618c2713450bf628f8c2683df013c0f782c9867a273a0f7c04f07aa03bc19e804f0bfa293c1a1900d134503be07785b30012013c17e40ef81de013c0f7833d22960b242f98b17068621b44cf42c9809e03bc4e7834310da268a15dc1251a0d07be077877f0dda03bc852804f01de0cf40f785f900e61bf454d85b30d8e2b845858a830a56217456785450d5507be03986fd153611943638ae71512282c164809f0a8a21cc15d87eb117e109a077c04f01de120419e83f903de217c2f9893287f30cf403986fd01de121424084790b66119402786c700120fe48a585dd0be623ac58b8b0d1f5e0eb42df85450d721d6a2eec0730dfa121424084790b6611940278009139e2a241d685bf0c5e1ae416485450eb50fe619e80730dfa03bc242848108f216cc232804f0d8e00247da86e315621d6c2a282c90bf23ebc58542c98d8e3ebc58841ef88f2121400485b30dc61d6c3ab91ad0ada1d220d8c523198903be004804f0b660bf40f785ff0be6013c54d85b308ca0cf403981b110be177407789ff09f2280a077c6fd0d8e21cc3f582c915be2bbc52388f509fa0e3c1e980ef1d350b2627b84f915b62d9c7b183fd15d906c619e80730dfa013c0f785f3153616cc23286c7036227cc5038a03059215147d742c982c60b244fd41b1867a01cc37e804f10fe07bc2f98a9b08ca1b1c0d889bd161a2b8c54288571a62027c3cf81ed133e021c4848d2f1af506c62d9833d00e61bf40f785ff009e2a6c23286c710a2166c0d883f915be23d4566838f053e1c9c2e143f980e61bf436386e31f5e1514150871b158e0b261ab8d38854301cc37e86c7059106c637e88730fd6217441c87bd108a213c40a86e323762a0446288c7243a3ebc0f5854514f21c5c38d86650c7a0d5c150869323ba3d5c0d883f91789214636381ef067a01cc37e804f1536217441c87bd0b6617e42328a8316163ebc4aa8ace8d571ef441c86aa8faf08841c785c683df16cc02781ef1b8a2a6c23286c7123221cc19e87eb15122b9c57b8a0b013e24bc21388bf03fe15646de42fd88fa252445541ef809e2a6c23286c7123221cc42b833d0fd61e7c544807315ce2bdc50588fd11f62c4404f84f9084e34c41fc81eb03de2b5418d829f02e60bf416145b38b661f5c1d685bf0b22013c7da86c710a217cc47588e710ba20e419e8073164e34bc1e048518d8e0cf40398ec116623db48808ad48faf16cc6c988510fae17cc6e2804f153616cc23286c7067a01cc749885d10ae3b1c397850f0cf619d436a8af3164e281c5428f6d15c61d54349809f06ae0bcc686922709fa267a46dc523010e223a33dd0dd01660bbc33d48518daa013c43f867b0fae17cc54d85b30d8e0cf40398e9310ba215c763872f21ba2c34593885f1eda23c457147d7809e236c54d86c710ba1ef419e894a8b6726c43bf89b10b6617e43eb804f15621194363885d10e63b1c3f5833d00e62b8458f885121ce109c2a283fd05762bfa4d8c5b30bf217cc4d8833d136526c62d985f90fae013c55884650d8e21cc3f589b1067a01cc5708851084e0fdc1fe80e115fd26c602785b30bf2371443f867b067a) (ReplayFast.packedGroup 6 0x1cce2b48e5885ef483417b471f931626d44c444678c7a119a357c4a10a1a12c232cc59d0c4a1964450467b8d8e19ec43186ef0d4e434a33dc7f90d5d190e0a281908707165c44641479cca354c6b68383028d158e8ae855288c704cc1a28a328797246c57b413387962a2431d8ae680c348840308bef06820cf452181330f1206fc03989e91d4628c419e8341068625e436a86c701ee1c0c22187c70d12294c00a8a3e826748841a08061067a290c5208789067a01cc31686fd06820d0c4bc86d517de03dc221846309ee04ca231c0730c5a2fbc1a7868914a504ce66b848d20c2170417f8fcd0d321ae4099867f0f0600242b14133891a118423187f303fe04ca2b1c5630eed06fe1a081be8b1f245402c458582d62b22224cc31099d110e1a0833d148d0f2e319863514f506fe19e8a4e819f07ec47b40bd8d3e163c22480af840202f2030c0cf24421e245f78a9b015e018419e80e980e62bdc58886fd1291018619e9221015e1e2454d8bef1d4601cc60d84f717b60184043829905e6214c320863f0cf621c2030cc1b09ee1e240398ea3244202bc38f8a9b04ba2fbc3638bdb02aa021c14c829505e60c3400487cf10a635a431e84430c86119483b8ffb0b0a23ac03080e91fce1ccc40e81bf0796400a5edc3430bb502be19e8bef0f12488460f8bdb0e3e2a6c5058a8915ce2cc404f834f015e13dc61a4bdb8e3e0cf45058a8915ce027c057852317b6342a057c141015e000238fc0ab01761c7a60fc33d184a307c27b8789153648845f786c71d4601cc4228883186a2fec32090ad1ca615142328586986b07fc0439205122a19ec614c123003e0512612cc1f09ee001e372855d0012001a5edcc3109ee21241a18c2517b630a2618c4f70e421692614c68913293096344896897b72f6c04f8689130d2f6e372868903be26645ed8992983f0cf460dc78917de3a8c54d83ea946f119469f40cf99ae340418780cf213a28da60bc33d1d25301619e8acc97fb0cf458a417f86e605fc1a54bfb8dd242ac7ed4bf98f060dca5f8c4ad0dca455c7f4405588ae0152357c6af108919ee33d90d897df1e240274bdb833232da5e4ca63130a13ec52e4bc781060fc212ac0bf178d032e10c875d019609525e3c0830e920fca193c3270e452f1633388a09787482c3364bbd82da37142c74bb5938e0ff44db4bad8a1a33ca3f6c45708aa1c72283c9f114b6027c51d43bf877e141a338c6710fd91e1e7728c150f0d19b6337866d01b12e9618d9180973b2e6c2fa8ba0970f0a7c5c0c1731a4213a25bec83b108a1b2c3528b7f10f6184a328c815109e19425b3c365235915f60e48b66830f06841e986e50952159c38d86970afa13d41b3818696e72d545a884fb136d2d865b0863717492d9e37284a90ace482438d82f10cf20f2c22e8eae96bf0d543a18b5b853629661fb872294730cfc4ef48538d8e214a113c22713d518261cb8608946728cc51c863b14b12d661d8801093533cbc0de809f13512a3e37f8701151d2d3671b804e8efb034c06a83670ef92b965728a9f0c662b02519c6350c6628ca596c3111e252cae2548fe896533a943158f0a964312643294b19a2121f32526ca4d13bd2c3e31e8cb496071b2479449b193622daa52bca5717552bd6312861f0cde3c4a393cebf000913c625684f083e3096c0f887268e3f41442c18fa7015202ac14980c5003e096a121cedb04861c620f0d17d03061c7a0efc1a903be078438d4ae58c7618d45b542ab855603624b6c31b12d92b4e05e8620953b352c54e42d185a23d5a26ec4dd01b12a962c88a088c0f181c79e87588bab164c2ea4a6792be2112394c63114ce18e427c8aa48d5b3cd414a45e38a16108a2d6c6e30cce178a1ecc6570dca0f6435687168a7f1564394853f0b592b2e18d86d90d921c0c38686f10f8e151424b904723b92ae631b8702956f1954555c5a3169d2a5e31b8639152d004e14d819300252a765af863b156d2a6637d86ff17292a4e04f8e628bc7168c3108e810bc525564aa8ac10c622ad2543d051236602a2533c6390c622aaa532ce310531295e5a1829f156929364ec864513c528de12d829090f72dfc43d8b388daf0cac36b4a178172285c5d74a35818a031c33e4a1b8df6439250bc6310c6e2daa50acb7103322862091c29902460a52504c62505d6187a4dac639136927d62f689de817318cc3188b5c80d301a405c49ed8b2627aa234d213017a11a24f5c6c91fd9273e8b3861e937f17b455d49bd8dca19b488849b38dfe1c0459e43cd8a160e841e683f093630e5c5c149a187ce10e24afc95f0c6a18cc3188a9892bf257c559863b16b5257e31b86391539255631a8639175d130e5618ab709862a4a361c6bd0d863eca4a5c29f1421252636a80f6925f24bc13c826d1c1524be61e82611895246606b80c70629042e0858f5a8897385c3e580308883112c2208c6291fb168c84d45c586ba1712478c8f106e523ee639826d1c9d0bae17582ac88d31884311809b08d123de100874c81bf037c7e948f1818a034c10144898d961222475cc6b18aa183c63a403f986600fc60448c585fa3ae474386871d6122fe52d83fd14bd223614f84e890fb027c161487b853e2a9a436c0d71eed2166172867890a30ec447b45dd894617741c18540817302e43b447df8b223e723edc38f00c5)))) (q (q (ReplayFast.packedGroup 6 0xdd423680f100e6429c31e8aab133d043600386c700c2257c37d87030f4221cc3b684f715be25ac5408b11013e0dd403981691336021c06482f31ad2214c16184650c7a191414d8b0d064a168c12783f30c4e0cdc086416982de05a40de4291932225d4115809f109233220f5c33d00d20a44187806909fe07ac064898683d707ac0344291800e2a040f5c30f09ee2124288829080d72b9c6cc8ae280d301a42f7833d009e00fc030806b027a068e10691fa80d70c3c6cc86a105220a645438a851d7e0fa4670406980d601a40308a9d03462a841158e5c834701ac0308a9d000e01a412e81a31cba08ac5618aaf13f2234c46a83c303d6130c40a884f08ea03c48e382d083470c3c72e822b068e03244c8406b80d601844af834e80d701a41a7830f00c20324035406980d22bac31b81a287871b1c3ec921d0d4e3c520d1cf6907d501a600d834e807f001c03084e50ab6068c01f86ed067a1b1c5858b1f16362b848fd86fb0fb207a4014c515005100fe030803f0346001c19e890e807f00fc0d1855b00c2257c1a78a2516f204c4034403f8346156c030803f069e2c7a0d1c33d0ab6139403086c70abe47ec2fc8af715ce0e5c0d183c28abf156c00384e50aba157c37d88eb00c200fc3638a67109e03241798f930aff35a43228465201a217a2afc061007e0d3a2aecb1515f60a24575455b92fe1392288ce8100090566363886302b21612272c33d09ca018409e8510807f10cc01f451189ca1b54003806117f644cc37d843317b61da2272c33d061e139402786a119f2195432d814100c244cc48482910bde0f9475f8a85103a05f426b44e5800e2fec2728bdb069d13960308663226511f61a78a3d1cb90c960438294850308ac4f5406b868e1c7a00dc6390c6e29ea003c0070e2a018400d807d0bf206fa00dc00700121c54030801b027a205c8ce8455010e0a5414c855f00d5006e003871500c204f40ff801b0a4600a209ec9cb12b500a604392050b1e3692003c71500c2001c09e8325005206fc03e87ab071e0a0419e838d00e50a0640b87ab07ae179c47e4029827a0184014807d867a41ea014c715027a0c940038061067a1a240df91f708c245641cb86310a2207fc36386fb069e21cc3e682810ffa208c1e98d5d1dfe1ac44f284bd024a062c0c8814f1f4a3e9c03e8773077a179c014446186822902192c93d027b1c54030813d064a205c8ce895f08ca15143cb87ab12fa0e3c19e846087db1b1c36883ec88c31b1c36a83c307da2a345758a0f0c9e2c221f6c6fb0e1a35a41ab82f3244d0f0e5058ae715122cc41b6c6fb11e90c96003835f027b0cf438a8061027a257c363832507aa2a0c5708a05013e0324291858317ae0db2192c13d0d120fb4192871500c204f44af86c70daa2bec57583c309ee0a04230836c87db0c9438a8061027a257c36386fb069e13dc1b6c1ff0192021c179888f122a35a402c8465184d0c9638a813d000e2a2457b8a0b15ce027c3448b310df615fc0d1c08708ca46c209ec33d03461c54030800712b644cc3188ea3027a00241f5820989ee16920d1c33d0e2a256c03091330c62001c09e86671fd504f68998bfb07da1bec27b83430dce265c4ca8969130e0e5c04f81a310920f4c67b846504123fdc1de4007867a001c49e813d0e2a01844af81bf0d1246742a2851b03fe0c941b686fb1ed10c9636a86c706e60d5c153870d04e6294a09ec33d0e2a0184003813d09ee01844af81bf127a07fc363828108c20db41b98325054e09cc52444618df61bfc2248b0886db0bcc3638a371ad10c960ff8373054e133c1398a4b14861824520428189ee07fc103c5550b1104f636a86ef10c6257c49e86c7108a148c601403f963618cc57040078e2a0184003803f09ee02240ff919d010e063c27384df0d5a048a044c79709ee257c5fd834323b61bec89986c7223e1eac4be82070abe0e042ad8125071e151409e886f004a0d5c140830706e607a438186010ede25bc4c689a9138500fe003825d0e2a018428c8bbd064a05540ff8087031e24540a887ab12fa3cec01f8dd11a160224700432592be0d3c3cb8bfa800f1c54030895f06da13dc00d9133000e0d0c28286eb0d8e2fec37d88450f9a220c41191db08c238842c985e9064a0732230c33d133d0db638a80610036143c4af83ed08fa13940fd82010aba0dfc7f5878308c20db2272c55d0b1911f623e848f0f060dfa00dc1ff010e148c00d43ed869e2fea1b6d0ff1f6e2fc40a941f386da1c7200dc88f122a063c0a28059003e006c82781e509ca0fb439b830703e6489a149c72705251cce186830700120362249c1ff0925033e1878009019e124e24983728e2b34b4419893c8cc718e431b913e8927198c38a80090f061d4c249453788ca14da252c1510e6505c622e8170874b12941d24a3380723cca466c7010f451f2e3648f58805300a43e541a38d96068a29bc5450a6d15fe365857e883b08ac20e40e3919a038a105c0d70415099609882648a43151429049e983fa0dca4dac6e522210efe374804f07b214041df86670b46073a0acc6c710c6262c1448adf072e0562475c8eb15cd262e0b58ac6886718dc2194989950229ec1448a7c923706645d248f78c6e18c45b648eb96220a2457b488d895243ba438c1ed03792076571839715e51fce507809f15d5) (ReplayFast.packedGroup 6 0xd0c4b480690682279c00288af010e476437284a105be3be418e86b280d301a43448a0282ff05fc19e804f000a08840c7d0fb00e505fe0c785f90bde17f419e817e831f0cf40c7424f89420f348ec86e71df20b7c018418f868625a41a089e70df618dc0028221031e281c3518efe843f467440b854508ca0fb20c7c6fb000a08844f6417f93ce281c6cc8a0a82a30fdc14d8624807f0e5c25e4007813e0cc2002c005007e018403e4005807e001c002815101ca0d040bf8701067a28fa0bfc1bf031e043437184430bf20a2423686370d8e211472986510c7a13dc0bf84c1071e0cf472f91f6831f110c23685f90c6e1b1c37d834f1ca613dc31e864102ff17e4144833d127a47dc03984a107a624d447e85a30bd6053c10b831c82a300fc00281510dc62d9c32e889d06ce00243fa869d0e760f4433891b70e9505460028151156e013a0a8c03f021a1b440728637000e110c0028289049e13dc1a0833d127a22ec8fb84a107a624d416f85e7029e1e2a096c883109e04b485341478df61f32072c33d08c1001619e80e5000e00fc2218663127a01841df86c708c20a248fb86e509420b7c4b180ab028e06fc2f1846d099e394c6b4863d05e61c641398c15000a28c20a3c0091205039603080e512be00fc00386c7021a110c0df86fb108a213c19e846108da429c1e440e5807e039437d810da23a0d148ac40e5867a00fc00480070cc6110c36387cd10461b54149824f09f213dc086806108c247dc07284a105be02ac0bf8313061638f48ac818f0436051c569862102a218f46a185451435063e00486b90d7a128442e87bd1cbe0b341c7821f1b5e0a6c5938cbf15a105fe15584a102fe051e2c885a90b5616d41c784b081cb217441c87cd1046051c03980e50b2a0ff45f08cc3208634ba0bfc18f02fd0aae0fe8083092204120c7cf7d055603642cc81f910ce063c1ed8e5e8557034c1748ad282ff3df416f82e702fe0dcc8ec81fd059a0aac23442938bde136a127c34f08fa3da43b4415994c20d14586410d927a00fe01f810d02b2093a086c2930dda0cf4030810d000e093c01f829312fe257c12e86c71616243c5708a0515062c5c58d809f08da021c250828723b20b7c0d28acf0bc602ac380831b15fe21747298d6903321ef431f82fb19460e1c1aa429380c2043436a829305920b4619e91fa8593257c3b48701067a2b3a149c97f049f0434030913282d30f64027410d807e05a408681598192021c0d082870e650436003803f02b205a4496824f009e17e408688c0849f05640b4803f000e24b419e818789ee0b5c0c3838f0a6a13040394169807e05a402785f90bde0f644bd4169867a001c1278061007e0564149808709f205a44af819514f62b8c46e8ae715b60cd437291d9050e128403982df137a1acc399831d042e0a3a0cac6c7032a26244f98a7915121c0437285e308da217453f8e530f7a066431e8d1d23b9065627c86c705921c040ca885f140e2c8c2368e0511e9065636387011b5e381436387010f9a208c6d382231b5e0e4c023885d0f7a1f8442784f911d601a446f80f108ea0c6c3238649056a0bec0ca42c995a22b242f184cf05a10a4e003815902d20184127833d0523257c5408b0d15be280c04f86d3140613dc3638acd0e020c6c30488731b5e1bc4577876d071e125c4b084c915fa04940cc81ba849f01840b48159007e001c4af833d03d707ac27f84f90d8e268c4ca8997130e11b44cf859312d2264c2f187010636266442e8d6913d606643de82b506a907ae19e90c482d30c3c064833d02b200fc0b484ff1122068e0d58085095505a6003830f09ee00fc54088e903560214424829282b300fc0308159009e17e41ec81690dc6199c34b8e470e32117c1b387330192256a0b4c5f90591056619e8061007e05a40d1892d000e1b540ac41a3834605a401f800700c207ac19e895f0d8e056435386cf0da621145718651164505664af86ef0ed20b4c1c7895f02b2258426741a3867a068a0f5c97f02d1068e0038a97034505a619e8007003605a40f581a383460faa0f5c6c70daa1bbc3b4886310d61c0440d898b13f6264c0f6921d15a9068e3808acc82d300fc36a801b0ed21bf4037c3d900e501a64ff828913f900fe0348061007e01bc09e833d034501a6034816900c244ba0b4c06100d205a419e8ae082d31bec003806100d21b1c037895f108a213c89980c905e60f5423a913680df01844c0806980d21bb4037410d89ee128449a847b023623f2037c069007e001c0f5810d05ba01bc5ab84ff137203240f7900d08aa38c2037c2dd03d6043447b800700d200fc363816901920c94179824f066e0cf45988b15161211b4037416989ee05a427f8291134d0b760f5810d11ee0b745758b650b262a8411589eb0e022cda16ec33d05ba07ac08688f7007e1b1c59384a105be0d1e54680ab0fe62f5c16842dd83d6043447b800700d205a427f89a713c2276c236859312ea2644115809f13d62f346e28be682d310ec58a410d867a07ac034803f00c2257c37d86c7021a13fc0b48ae7132a03241798d6910a61194322900d15c505a6086806112be1b1c37d8845109e13dc0b4806112be1b1c37d8845109e0324179830708ea23fc25083471646417480682dd0e790d1e37d86c705a31f344118e050bd105a627f89871346)) (q (ReplayFast.packedGroup 6 0xb4e553813113ed08a66ea826d185905fe0bf89770452261a167c199160d0b360cc80d0855726fc560421d83ea26ba02ac0c7080a015410e4293a04637d2010c0210a550a468088298850f47fc58142818e021bf44d64263905a1752104c6390501077659785ed164907362c9826283971bec4f541958df60b3a029c0531f05063e3808b44830f0f341e2417f8456440a0b4c6c91b1d04f61a789a680af015c12040fb90620d241a2899e81a7034c06a867e81d323a427c88e281c718c45b040cf8e620b32057c4070061026619e8bda80d31ba42178098803701a42fc801b0b5e0e7c03485ef0036013c636847309b501a60578068817b31b449e4069817a13dc19e80690036038c06780e905f624cc07d842300e61654318831b0e020cf436a86c902fe0e3438181cd0f8e2bb448d8a7c81f702f419e8343003601a407180e90bb60a440438287019e24cc31882fb06361c0436a86c9039226f4004817f0e661c0c3e380fb09f22bb40cc91dd06ae1e3409b40fb8d920bec38087030f8e006c0e48aef031e2bf414d84991dca1bc442f40cf819e31b414840e397f62bec27c82a117f902f619e86d5003602f407181ad0dde218c410813d032a0772071c33d0daa16bc0718ea30fe21da2071c01b02d2002419e834101c603ec32b86b9099e122c30f888b080a0c443ab80d91f86076c1b98293061e18e45184169867a1b540348f6905ba1da205ec33d017a01cc3158ea307d5033e0678209127902f619e86d5017a05a4377886b1036218c00d86c9035a04f4169816b08120e3c5668f17030e245a0b4c33d05561b5400d80fb099e1da436a86c90c721bbc53e8a7914fe072c43140bd80360aac4988169067a14fc26786d501790aae19e806915b21c0457d86d505562ff407b82dd8c722a32155c01b00d20a845fd429381c61b3c3b4420983fe121c3dc905f2352158439d84930e9d033e24380cf20c503a649882a104122fea034c069015f1dfc00d4069815e01a414880e8844f18e4113429185ae13e422140e980d2247c43186fb06820cf48438a30815f03a4034c01b05ba0d0c0348c6d067a176c057893280d30d0c034801b18da0cf4039829106ea0a844c340af8df61b24318884511060cf405782f3019208841498f010d46217a057c6fb0afe214a034c06905560b7405786c90e520cf40bf82fb119a11c217dcacd09f22b2216ec2ab05b90ba60cc8e7280d30024057801b0d9201a41a1833d035a0a844c98969119a266216fc13106450b7636886fb067a02f60d6876880d30c3c243869f017a18f403484f7217a215216bc33d23ed0a46150895a81d3006c150893c815f0b5c00d82dd067a06b405780e905be0d3a074c33d00e606b436480e90c820dd48808a78815f0b5c19e81ad00361024148801b08120b5c19e81ad0da21bec364834f0e0621143e3893305d203dc0968ac910be02bc88042e9959a100481442df89ee35ba16ec2d700360cf40d6834f09ee15547e242d785560b5c3648341067a3d74518854b00e50b5e00d86fb081230fc1558341067a3d741e48a3106ba18e456542ab98da006a148ce65032a13dc76a428999a6174467d423f8b2612e210fc193238508363338b4e83d726f449041ad8c621f8a0cac4a3081206b42ab838f00562a942da418f94062b344b68afc830f15347c186bf003e28220bfc9f313f627fc50186390e0225220b4c48702d239840fd836f0eed05a682f84870cae39848d4856109160c2c06c413d8d92211472d84cf04562a3a057c63d042501ae65984671195006e2d7801a80d307ec057402996ce3c4c772401b867a01a400d804f0bf217bc014401b800a08840c78069003604f41a1899501ca2b7c46e8005010e01ac27c824f15b501ae2e4806b000a08847f2413d868626540728ae315be23740028221027a369c412882110d21f944928ae709f204b456d8aeb0dca128477c82cc827b1f94219401b80d204f42e4801b009e17e4014c5fd00d6290200dc13d003601a40728343132a05a436a817f15ce07fc10f802882ff29ec1878d99125a489c039869b15d62b1c1ab829f0c7a0dda09ec01b00d200141108ae30bde369c40f8ec7027a2b9c1a18293132a05a63448aea827b03941a187e5132902261c78bac80d30cf4034406f9b321f92034c0690bde013c002823b00de02248a5813d010e2aac8d8820d08ae0aaa044cd990fca42ea037cd2d229604f40ff820d005101a60bf8069067a0224002806f127a110c086828923ee1b9425082df047d01be04481690c6e0014110806f21f6397403981870b5a18dc0ca4187830e07aa0cac195052101be0448169000a088487d806e859324b43f24169800a1b1c2ae8bfb09420b7c31b903f0dce0d1c5934089800a08ec31b8d2d059205a400282211cba0224344835e81131a240444169800a0b5c11090190c6e39742248eff072e05a216bc637000a08842c98e5d089227aa164cd2d000a08845988bfb20a22a3404f82c9102e11943d685ba8593088457d9019072e2f44780417f867a05fa155c02903fa1252149c6d71c4105fe0bf86fb0c6e00141108e5d1dfe27ac1c783970b2638145ed885f1b4a47da0bfc6fb0c6e00141108eff13d60e3c1cb85930f5605a657991f7068636942824069867a05fc50780690bf205a45054069800a08840c7817f141e) (q (ReplayFast.packedGroup 6 0x1347c8811682bf05d408bc3f509d902862a9853f01460a2420d8b6b0c7e2da2001c0fb07621bd424d8f450132020c1d6846b0e8e083c2de83db0a2a381c059863d02fa1cfc43382f109da045c001804b207626f46db868915361dec59d815f0072154c59d8a9b16fa20b40508bbb08b229d2050ca9b10ae20fc72980a104f229cc45f88c882bf013c0df80e502be110a0bec49b01f61d1c108820f1c0e18f41d886f51e8a02641d685bd07b60f941c78515016605f401c8ae5040e1b946db8fe906fe0c9c38d8b3b092e15cc2a2843307da07a41058bbb16d60f045c9420b95ca00e41058a9f14b610a413c420b91360faa103c039041e18f402680030cea1b6c2a780d7230a082c699837307ee3be469f8f9109da217443985451d8e1fac50d84f3084a3bbc2368bc082fb0844107863d1e8a118c0df80e502fa000c33a810d04161bec1fb8d3f08de110a0bec0e51b6e3fa41bf83271676110c027846d069103ee07d8159809a0a7207dc49b009a1e6205acf45153600e40278845109e0e7c1a7885f02b206fc0728345085603c204cc49b009a3dcc05f875d0b7e126c0268f73017e1d7407e80c7018603146fc8f0f1c0e02cc37a83db075a0ec41d1874707ce0844107916501f628d41c6857b016a00e4027809902fa356479d817d1ab635246a88d371a8234ac0e082a4816b3dcc51a80fd1f561ffc49e80b481f72cac47c8679115603ec49e82fc81f703ec01c4099840e02644628b9914da289c4eb81ed04d50bf62ab83f3118a0bf40b792010a7d155e51c8a7485fb17d45e482fc8aa71d9c51685f513e102d612980a3085210f429a8e35083615c467e80b519a9028e2bb853f1d4e356c0518d0e8a9b013c29f81bf021a0394322841b1a1d14fe7258eb50ba23a7a21ec43d085214d4236841b209a29d229ace4d0b9e3a82258ce51065e3642238c04f037e0434072884d088510f65ce8a62885719143208a6a8853296c2fa8b6a828717d413c404b8222012c0ba8142879b0f344e989d4879b17bc4fa43478d9218c442e401388120d74009863d0c0a188c2a2829b10963f1c65f431d8f121024238407d803601f2126c24d03e10bee36c835d0f51004e36c835d0e16220c3df8cbf0026216a0c7c62909d105b67a48b2e822f19f45e18678822b3bec19140898db20d743d34039964a00e419c833b14de1f944ec4039822a28a42158b9b15762edc31a811716c6027c2368b250d9a0c5c19d89d9067229bc01c8ba7228e05b41918125031e0224477416d95762edc59286cd0c6a1edc0c7870280732c9419d89d9022a254c1d880870a3e128401c85c7079a3be42584117822a045c5d3818f164a0c5c8a386c915762edc31a87cd1e3a0cec19182fb13b1045e08a8953164a0ce419d8a6f13b2147c1a34115964a0c7418b8b7b0d962aec2148ba7022a2ecc37e862f022e1f3478e85e10645045e55d8115176618bc37e8abb14522d8c04f831d062e2dec36587cd0e060cec78e876f0672276428a8323243629bc0b6822103d2021c0008915185104562148ba7063a0c5c5bd86cb14522aec2ce821516c61adc31d809f0002154c08a81171fd22ee437d87cd1e3a19341914429863a0c5c5bd86cb157618e48a3843d06462d8c3db842917661c0c37d86ff177207245c74429957618e4365842888c30494230443d882e2dec18e8d9d0646406c3da85b90ffa180a215c535171e10ac5a28a2903321a2415b8bb90a8a0d7442d84450f8a2dec3b6843c885710ac5924535964a155415b842a8a570664797879510b514a660691968a3318f43708cbe89831b64260451185362964299442b8676276203bc6cd02d500f634a868f00ee10aa01ac035007a304a03ac99d134e01d44d1450583ba2c720ecc37f03b2080a27fc8e10a5113763c784dc89e72d8c5b58f7916dd139e1698a8a89cb17ec27285f7228a2a2a272ca690bee2ad226fcc5d09e6367a26ac6450db23b1c4158e2106561752261c35d0295130600a835d1d5912f68a78a5089730ce4574426b9bca38041358dda892725a44d38987114e2652248c10d145d122e2218a1e850b09bc1428c46890f1fcc546411f8d8a3be408f875e855b083c1568dfb1936304223ec631163111ce365870c88e31c8c1058f1288cf08ac3a244618a321332224c98f053e26ba21dcd511ec235fa0fbc3d30dce07da21bc9a5162613ec57c409989ee081c04c443389be139c77c406b90c621844028ec700d510be39884c8880f47c44c744058056007412044018d9a45b21f9c4371bfa380c3438de687db3bcc2df43eb97362e845c490c90ade2e7a1ead20113bd0f4691180608753146c43c8731075213121e4c09f00020f167d3858320a20a62054c0a9131d0f0e8bb8bf4866f26945068129013e21c2054c9b7028204a405485d912e5041e36688730ffa041c27d87d7194d05b67d3816d066d0f062cb8808877f301c355921887732a2c31a8b2e874f29d431a8a3a825b1b1c1a7884502590e96039916b07810e7e43a8a70872742741dc83a700610e362ce87d2870f165c27443779e262b4a1bac38f1c6d0d564508072869330047294347874a13542538dba84f318d473490f4835f06bc1308740845308a41308279185d0cde71f8190864b28ac0988b7e863b2dec0988a288623064c39242fb824a134a16ec13114b9) (ReplayFast.packedGroup 6 0x271c18e89dd23063f1c3aa40e1817a02c40708eeb131d038605e80b101c23bac0ad8d2d13bd056e070809f017a105c1e28eeb02ea02c40ad82212442101a0adc0bd013e05d41af809f017a05d405889a5062e229431d80390db6056c09283230f6620946fa885113a9056e3408175114a214468a89d5079a125c5eb816881c302f405880e106723bac05e80b1134903867758984817b0cf400d91330dd202c403586c712d2224407080bd0726268c84e89870c6a264c380815b02de26640cc885d0f7a2e940f5807282df007425784031241056e4c9831b0e02261c05e89a30c6a1ba43638d6b06ba1e8c4cc831d02e601ca070c0b112d2006c899800520a2264c4ca86e900d6261c04f823504421c040708fdb02b6013c159807282b7261c4ca86c70b3a38dc0ad8af481c30c6c380863b0d8e0d74880805d02e618f414d835481630d0c775811f06762b5c0588d6312fa1e5c3d58125160e2ccc0cc885b0f2a06da058ceeb06762b5c271800902be047c0948141031602c41e4817e81633bac63683b9165e038458380b109ee05bc2d2852b166502c624c87010161038625480e11a76100c1fb807312421714599418b86762be20bfc33b15d105d6094892282bf0cfc49e84bc82b70fdc3ed411f86760d0c506406b927a0c244d2405f80be2c140ba8af702b61fec505806b134613f425d406b823e1a24035411f82b61fec432815f00d6047c0838b2300be05d449983cb02fa24920adcad502be047c18d805f160a05d457b815b0332282a0adc8070f822d7a083cb67020d047e56a805f160a282c0cc831b0daa013c039806b02ea2bdc24c86ff0d8e23fc54485ff174a03dc3e087c51622211c405859721aa056c591893715cd01ae5448b3115aa05d457b805f160a057c363835d063605cc039811f162224cc035411f82ea2bdc02f8b0516622b541ae895b141611142a282b680d71674368806b0a5205f4377405f9512047c0398ad5053e282c08f80730dfa017c0af806104422b9c363805d1511047e02f8133023e2cc40ba8af711fe05fc0c58b11032e15142b28569037e1e3c36886fb08e6308490f419782be05d402f806111fe256c0df8237095214f429d840b0a2a22c40438ec92369062e2aa82b712b505fe0ba8af7126613f42aa82b7134505f61c78b4c823f057c2ce85bf02be167402f806109521b946d9811f0339017e0af800d02ea2bdc02f893309fa0a844d1405f95aa0c6c36a804f00e605f4598891f069e0d74431805f10a905f603986fd009e05d457b88ff0bfe03dc5888559128e1aa42be406b893201aa0bacd9302bf006c58d415b8a8a15642978b0482b3054c08d84f0828b268c05ec0bd0dbe05144cf899d20960c3c0bf823b12f217c412480d2817b02f44d241458de61ae44a8411785363b92083c59b178a3c4c2e040a39232028a075d1fb0a09034e7918e0c81972bbc065833b1b5a26ea065d10f16e9028e18a875722a9028612c86e30e95026603e84e4812f422452e40958c5e0a7c18d84c28097012c2e085a119ae000c12b80fe8097488c03086f51476488c03086f52442297436585c10f1229cc66b80390b22012c04a8a76809700942e383b50b821bd4911806111861d749108a5d0f1229cc35c86bf009612341c840958c96296c31684e9053e2952025ca6314b61b2c31686fd14a2041c4c28515029e13bc60c8a5f117e151459040258b8e1bd491180610f12012c5398cd700721bf451d8a5b071e0ec452e86cb004a27c453a806307ee03842848a62804b0e3c53985970a0e0092025ccd7244601843c480030dea025431e8253012e012c09b40978f121bd49118061012a094c372863d0006065c1538718812b000c04b8197237e025204bc7890006246442c830501d5025604a809718ea09d47154097850609dc62140959d16316c13e8e1a80970b8c12c80fe804b46645398a7514b622fc31f87e70c21000e00480030b8e0f9c1d883b507b60f940128003244601843c486f50b82335c025875d1f6e330401c8111023243848e6814f1f56056c06280c70252154c33c80a11ab1012e66b85df04ad009600185c70b820f6c1da83e7198200943ae814f05fe3dca012c0030b8e0ed41f385c107b633047c8922119ae488c03086f5012e009404a88c30196012c0d788b68007013414e80990006126c70380b3009a1bd43ae88770b7e2544603820f07ca0f6c1f382ff0d423dcc41980a308d2129432c40a383563f3431e80d30cfe1ce40ea84ed00960dac05140fb96260ce453140a389da40ec7a28049034a067c051804f0daa110c0868eb709f2148454a8a1a814742a405187410656107a051c491091628440448a1c8133000c24d804d02b21d742df83e50d31000e026829d01f616f41d183b1075a0264041849b1c0e02cc37a87470006028c05ac3f520cd028e10786210a2a020c1f283db0422028c027804d1c0e045c05a853f028a16342818537088505162358e0721c215343ff40b591ce02d42c68433028a062a08bc04d1f2213b436a854503fe11c447380b481471884235804d1c0e00e408b825301463e4427690e103fe057a051c04d1c0e0514051415f8ffe10f425840a384a600e405187ff081e246443683728147028c2148535083633f42e78cd4822f00e470386e51b6e3fa420987ff02be045c0f080a0822f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c33d410982d6264a080c99501fb03f47da899f0da6040437788690e5e0eb471b860700e504063bf80bd17b503f62f985f9133e3ed44ce40f994e60ce403940f39cf244ec05e40b186722c1a04ecbb513b9025625c8a5a80d701cc3258b32808b011403540858c761f32023c9b723be25ca009c1550026057a022c15502bd004e0aa804716661b642718013163a02140bf863b15ae0d74022830f19f2027431e86a51e8a0254603859d00e501160238b3302aa138c0098b1d016205bc042817f0c761bec5978045007242944898f45031610dc1c7818902ca1f62042c1551f6a31b40228038802705540098b2f023e02146cc8039008e2ccc56b835d09c618e436486fb0f462b2c5834013808e2ccc56b835d02aa138c31c86c90db21bec009817f01e62c4c3d3835b160e0d1c3b687a5066d004e0428047166605542718ad706ba18e436486d9002603ce0aa80b080272c4c3d38013160d027637d8b0f0d3502160238b3315ae0d7418d815509c618e403991770b2a052c31e864119f22cba02ac29f06361b6c2cb863f02ba20f40a5404782aa05bc042804700aa00e437184e307722b5c083824322d60c6c039809d01e62e040ad8be281e72b5c18d8b670202241c352870310ae05cc3e3883f06ae19941b9830d0ad90276042805502aa011c01c810700e62b5c18d84e322d61b8c12183b90202166c058816f165e241c0f4825f013a0d5c38c81630c7a151466b85bf023e08840d786a50302017421b83ab02fd02760b986a517e62fb4342814a810b241c18f81a280ff0c3c1b986a10d360d9c178871101fa027202ac155165e011c02a80390dc60f4c89381a1163a16b4039859516ce241c8bb807f026a07942b6801d0e66021490a407f83de419c31e81a480ab0d0c19d8b2f163a3d0c023803900aa2ccc3718ad709c60c6c1e980f91c8e01cc8bb859502e634840d240558db203cc1a1833b165e2c7402a86311e86040403f868321462b5a03fc0bd06860cec023803901f210dc36c816f165e01fc0a08c0a80ff0f4c3739127120e021403f810f02f215147f041018e022b5a079c3430676011c01c83d301e61bec7518e47166503ce05e83430676011c01c8b2f163a03e421b80f303d218c47a18d3102dd03e61e986e708f6142c7a840f383d20d0c19d8b2f163a01547a18047007205bc05e846d0d1a1a0c0bf86e70efe0f4c893843701e603e4194832d0666040459981091b1a2234583410186860cec7238ad700e605cc27140f98efe10dc1e986e701f2391c38991771ae503e65ec81e9165e2ccc36c8109160e12a427a8545195103ce1e986e703d2241c186825f16661b640848b07095224d481784f480ab0d0c02a804706be00e202ac05506860cec5978b1d0202119405e84370316011c01c8907067e1b9c1e9912702ae03cc07c807f04063bb40ed817987a61b9c27a86c30d7e112a07cc6e707a6449c31883ef071e3494427869105e60a42079c0f901e604a40a081751aaa304c01a82be82af0cec1a18b2f008e00e4343810f061a03e4094814102ae10ea080c0bd06860cec21b818b165e18c4023803902de01540f48581102a2064692872f071e1a3c1e9810f02023dc2087c63d120e2aac05a80730c822cca02ac34302de047c09481411f01011e19d8343165e17240228b3302f203ac19d834315ae3d0c58e816f09c6067c0db805506ae0c6c38086310db60d0c19d89051202047c0f6816b09a20d1c6d7870308fa213c3de837b0ede011c111835123ba0ae415a810f037a11d4095839880ab2b5c380863106e60bcc1838733066a35a4039846d00aa05fa0dbc3671b35067e19d834315ae2c743188f430db6067c1b381db03ae1c7427f863d048a05ac131419f8b9202f40cf836506de3724484419f86860cec483819f0dca076412f824d01f224220cfc4ff02a61b94015801d04be45220bcc33b068601145998b2f017a0ee40bc816f06760d0c27185c9120e2b5c380831b033e01cc8b5859702ba052c420883b06ae0cac40d884f035e06940c781b702fe11b434982f306e623cc0f484f7243906de1c98951244600ac35c8c1103e22faa0d7c3b1034b3d140c7419f8b3a1e2471b895115ea0e3c1d8817f07ee3d1423741798c7a18fc0398789114208d47898dfb1e3223c2022c33b06862cbc322819f1c422214443882f0e5e01140bc81a5163905e632286db1e4e18c42ea822102f21a420d2c34306762cbc443872f02de03c40bf8883107625440d28591074a138a022c33b06862cbc2e4819f1c42220c41d80eb034a01cc022916b09c50696444881b11061fe41a1833b02de02f42ce8e3712a20e3c1d8817f031610dc90e8165097d067e1a1833b032f0d7456b416f817a1bd40b7833b06862c4a0b7ce7f139905a600d913282b707b408f40e1861e1a840278b4d0b3a36246cc83e5121102f605e80b101c23bac4b940e19dd602c405e815b13aa03844db806b18da269418b840702d21e5c4c789e313be1bec18b86cd05463c74230832282d302f4058806b18da277c31889a50d9a04a419187b30f6e20946fa803902d241a44f141698c621b342d682810e05056e05880bd01c226dc0358c6d134a1b3418b815b1ad6263c0b789dd02d20d5c1bf416f914a07aa0b4c0bd016205cc4d7415b935e1c044ef898f0c6a1c1436c835d0f46) (ReplayFast.packedGroup 6 0xf5c4e791bd00850836006833d1171024e1a0800c811b024c04680911a0a0d8c671420b867a23b20d2c6c9157104ae3648f2c801b0034775800d116a082c4ab80f312ba04ac49489050c521bf4047808d116504ae45a88cf0416255c006812b129a03cc4ae8629011e024c0468091120a24348d087c30f3e1fa441f81a5058a1f7c30b412b8416255c467812b1209082e48288b5119e0034047808d0122243473e87c30f8a1e7c3f4876d066222a44a6892901e606944ae80110c6a1e12095c08d01221d8c64e8330801b024c047800d041604ac49c820d1252083c3a1420d801a082c095808f011a241445a821103721dac3de820c8423082c006812b1272004c451821112ca023c0498091044e14cc29884970a8a15d428686e50e36077c60a8db4844f0034105812b041f083c4824211801a082c09589051272023c0498bff041f20343e3820d9cfa2432095c6f91b5a083409580130a3a2252095c6f909ee2f941078075025622b2107c093011e1d0c40687c7100e1fec24f8e7d112508366d68013112d082e37a8942801b1bd400642098df2149403a40438a26023404880430416332c666924f0b963352021c513041202340488ce3249e010a105c08d0b9a173c67e861b08690826049808d212a333a006c8b5120a08244b286fb011e023436688cf001a1c0c43988b30ede1e843f589290376069415d400d919e18bc31d863912ae2474006894c8413023c0468967120a243473e87c30f8a1e7c3f4876d116a22a40dd8929024a341c46781a5871e024c0468091066225340d283b71239004e19d83430dea004a057c2cf15ad026e04d80ae840f18842298624840311340d141438bfe01ca012ca8b14a2050c0d1400f8dce0f4c0bc80b30b3608040078e470f9e1d1c84c80248407164c2f8822680d313dc37c82070dca080c05a8437008a0314061830d067605040ef812923da27044e689c7036e066468f84890d1618cc693874900d102fe06180c5017e0c4c3fa8e60840f229449584fb128902d64de86e50eb602d4337856c8407159c277917f1b01060e3808b388227060c3f78113098d080625684268237046c70b41fb8df613541a341f3879a275c4e881eb8bf200e20abc70102ad016e02d903e83c307e48bd41db8b2608220ecc6c92089075e285860c83ab1bd40dbc109135d05ae1ae90ca82cb05ac0b285250df205aa0b2c165130506be31c8466834b18ec81e41a380be2cba06fc08d01bd067e16c9066831718ec65c417f8c5a40b2034c06916e505e641a90b282df164c1cb87ca82d706fc53a41658676293a0b1c28518be09b471c407f8956020403f81f90e99057e0fc8660820f18b41ac40a5820e02945894107820e2a040af804f00e60d0c4cd8443161a058c3f28b1082c718bc02a806c82bf006c585821500362c2c2ce8a030d8e2a0456f8061044201b4380837502a1041e0b18107162a1b1c540815f00e6152c036415f820e057c71b4107820e2a043638a0300e601b414f862f0dfa1c0c3e38ba503322bf418d835106ae1e420b1c01b1615057e1d6806104422b7c540815f00e62c5437d86c71406017414f806c82bf0e3c5408b150df61b1c2ce8a03075a2b7c030822102a301740a8806281af0e8c48940d58b3a45c47e0840d01ae031c06a837682b71b340abc63510e504f61b982e703fa19ca09ac6dd1a42460a06cc68906d102966d6816e80db2b346028b3f1b5a01b203dc3610d2101b619d89aa80870a24687401d8e42156409a813d03fe07ec3a982010086036476c871b0e3a01b433782e50d76470403d802b003a00b4052840f02ae161c0ad83ad0871056e12089a1051e01120abc1350ab204f40fd80430e421d4c38e820101b219bc38d86bb238201ec0168481081d04f609a8559233604f438e848f0f0504f68cd848f027a04d45fc414587c638da09ed19b026a1c8408180230f06366a09ac55901aa04d48cd8451008504d606a8559008611740f9411f844208ac9118b8c821f0cec5834109867a01d2080c87f092a03542eb87ec80eb043c4ce807501fa28cc4d240fd81c2043c4ce80fd028901d603a80e1028a105c08484f702023ba44d2410981c23ed4638807512ce267c0708145134a3ef443189870c6a0422070c0e1133a043e03a811f021d038609a804501c2268c09a89a50d8e26544488075063e267c4c3863b07b233e4039863d0706264a09ac96700e9038603a80e1021f259c4d240e1817a043a03ac075026a011203ac07501c2268c4488135134a047c4ce80fd10a2043a09acf6500eb03844d38135132a04f44ce811f134a3bac03a413d827a02f427b899713361be4748413d8dea04d44ca80e1134631c44d386fb134a0184110813d169a0e3c4c3896909261a3447a413d934a04d409e8994826b1bd420b80e11346269408f8101133903864d386f5134a047c4ce80f301c2364c5ed40e18dea269408f899d01c209a409a413d930e18ec09e4135934a265443186c70df608bc4c340e1923e038402240759346266c23685af0e0a265c1cb80750dbe267a08fc5af02d1043e0878b4d132a266c236896900c2088431986c720a2261c04f8bd71ca6017442b863d05361fa4450845b0c1e01ca087c995133611b44b480610d8e0e3c2de810f009e17cc4cf820d130e0db44d3410f871e265431983b1132e)) (q (ReplayFast.packedGroup 6 0x3144039825d1516018c2728b1d1e8604ac04a90550c7a0bec56b412b867201cc37e8341151608cc50640d3867e0ce403a8063068209746d68b1d007217c4124823b09ca034a031c33f067201d41a0833904ba0bfc6d68907077e3d1457c812b16661bec506816106720d04545825d0b3a3f3c71b895107ee0e3c031809482c30d0419c825d05fe241c0958b33151603e42e98ad682831bec47a9037046504fe19c8013041104ae02290db0ead045e08983410672283412e804506ae045c047409183ce024208bc0af087d044e19f833900ea0d0419c8dad160d02c638280a9814602a4058811317263ba429280131389044e05180a90162259c04980a3015202c44b380a312760c7c00987e5004104263178319170d02c6004865f016103ee00d913081630cf458240a9814602a44b380ab81560cf459e89b3155218d450e80b10606004c05080871cde1f343cf8f1d01f61e24911829917222d4c179829f10f903ee49d8221046a08dc0fa812502622dc428583b1085d02c619e80928157028c055833d171902ae181801b155208ac18b80ab0dc600e44d9847c815708ac3188303167a26cc737812b08fa20fc3e38039026a16b45c840a992ce2c1c054801b15fd02a60548b07015602c418186d5002602843448087014a04240528add08da1b541e8822114fe1a04500905101f6027c4328bd71a121bbc11988f510fe13dc179838f07e20f4c484410981560eb40338e3715da3a8c07b40fb95ba29fc50090510d6a0212055c04f0bf217cc0558aff16023ed437184de81631a0431882010c662bfc71b83ad15b902ae02785f30cce2c02054cb0706822912051c0a3172a1be458480a3172a14944e440a3867a2c22050c1090041027636683c2812f0b745284045808a151403d40938162297a022c04500f71b9438d404592ce027404787911366024c03d837f01f612d402281e906e2028452f8a5113e20e9c366819905b604fc0058181092e025a050c0b1067226cc5458a0d015e0ee417c800b17ba2be416d813f106e0602022c9670f22011425a809d011e0024049837f01f60dcc4408919026e1c3c1728023014649ac07a80a901620ce45458a0d015e0ee40058af90a1a128465891d90436028426291d1060208a40b0892f0af20cac6df40a99366297c52889f114760e9c18d86cd0332002c16d8a5d092e1ac428684c5098e0df48ec91d114d20c041dd409d86fe1e441a08093037e1b9409b871b0a8a029c04e804f0be6199c26d40a7888601f427c8d9307090276363833d148a279c51f84cf146218d423b409392ce011400481ab062627a2048c88105cd023e56b833914a902367a291431e8501ee0d1833902c901a61a0833922b5011e009802080671b6475d40218066011c251802107ee27bc2a0850b0225008605e89cd00d226dc01089dd0dfa01ec4ef80750d9a00cc02381d708dd011e05e89cd00f6277c03489b70042277431686fd00ea1b3404e88570fd2011c5ef407b80f62754019802113ba01d4203808d0a16354c6b68125071e442c10e408d804201a404e808d00d2011a046c07b0042263c4ee89d500ea1124383407b92e600cc03d8591180d01ee01089dd131e112403a8069136e00844ee862d0dfa1b3402e84e9044a18f467c898480d31dfc019c02113ba263c317806900ea04a437e86cd0e061edc10e8221006501a64c789b7028204a44b980690042027c0548175018a03d43dd8dc520a202ac00f82af09ae106469e8d4f056a351a034c02113ba112401089dd00d201d403d802113ba263c31786cd1986165c045ccd7007101ee110802113ba263c31780750dfa1b3438187b702520872034ceab13a9010e0ab87eb17bd00ce9118406804301d40ea80690442008409481f51e3a1c0404589df0d9a0a8c4c7402180d208844b9807503aa1c0402189d50116277c3668021136e263c02380bd139a055c02e87eb053629645ef402180421edc0ea80750e02022c4ef86cd0066263a010c021008627541db8069044201d4452821d024a011425384ca80d3010c4ea8b59008627542ce8f390086275402386b702e9010e0db897300f6278c04589df0c6201d4366870100861a5c2a2808d136e263c023808f0332271c00e89cd07aa09ec47784f70c1a01a2047c6e30cce1c641ab91dd0f861e7c08b8006811b01ec4f180430dc6199c38c83570d2e15144b980751dca1de4109829b138e0fdc84b81990f25010e01c808b0b5e1c0403a831713be101c14981250252010c2d784071bea208c4c780750d9a02144db407b801a022c4ef87050df618c42d780750d9a227c0ec884f11060ce404685a3007207cc5268f791c4206540ed807a811b022c4ef86fb03b2220c09587c703aa14640b5408b836e02444f1808d00ea022c4db808f13aa18dc3668701034a1f1c65f835d0db20a6c8ba8fca8123022c1ec408d931e023c4ea808d011626dc35f85910b46075438080390c6e080c5818985071e0e5c18786a1095627041f484c4811f022c17f8c0f015102361108789080d022e63680448087142c266402d95d2283404f8a8a801b003401686e90d8e023c04880430346235c380831b118e18d43b84043867a0032016c00d005a31b4134807c805b024c006801b0416003404582ff00c2029c106889919f208d4060802d011a013c5a6859d1b32) (q (ReplayFast.packedGroup 6 0x116017830f001247940d5402f808a01fc0148061165a3d0447c8b3b009e1b9454d86c7001e110c07281bf014e21143284029805e01fc38280a90dfe006c0b4808b00a2001411d80290daa1f944af82d100be13dc04886e501110146017800902d2145405a877f010607f4242807d061a064448a80510209022e3448168805f05a4372808b012a006c03f804f0e0a02a437f8515156200ba045c1690116026a04ac08b012a05a404dc7e500f90256045877d1156143c87f868902b100be048877f094200bc00240918daa0cf405280f715e1022e04583670012068403e8169011b1e3c02480c881171b8c38c863d113a01fc0ef804f0e0a02a437f8edb156201f400d808b0d8e394c232900d02d1022e5108b8b16822ea46cb8ab281131284017408185ee105203fc4230a2a01a203bc8b1010e2452038c31f008a01fc67c40698dd2019600980a080c71b9428a920909de159c01a87911ec60bc440787e50cf218641ff405f8e0a02a437f8769009e16b4168405780ae016e02d805f00c61c0456840638daa16745428b230c6a1b1c3b48b4d17de0e3c11083ad15c60544503405f981e217a02dca85164618d40278ea30daa1da46c9885e80af004c03a800f0fca3c82022d0db05fe1e0c022404d835a2a0c31a805e805f3be402d8057099100ae0178689005500be495802f035602fc0178af916fe18bc59c887b009a1f0c41f833914ba018c496803880c72dfc031835715f20c6449581ab0b2e052c31e910c80c704dc44e863d226a00e2026caf90632460c8d083570f222852017c1831e8a2e0c31a885d0f7a20e4026802f16fe1b9457c8b39063204d40ae808b16ed0136017892b016a030c06289bd1706060c57c8f45067229743c48b77045611f419d803900423b9474084dc80931b9c6d283d3224e4042017cb830c6a2be47a28b3900ee003c009888314ba00840178b85011201241e38b710326462a017c22115f22ce47a286350e021c0c3db81f5024a032c18c8e6f0f3e20fc0178b7f02ae1fac4958029007211f45bb8235046e167457a83f71432116c5a8809b016a053c04080ee805f24ac066815d02e60b045c2803906ae0bcc371813d0e3100ae00989c0801b00347b74017801a005a012c7bd10060664288876480473ee401c400f804a003c012825d0056008c7cd85a7042e426a007c3410672003c09f8b330df6018c0d1825d005e02940158023141a2a2c1dc808f05f20d740c6811309461e943738e9d17ee2172012c3410672003c09f8b330df6018c0d1825d0046472c8df8257007208643228621013a0092017c02b067e0ce403a851b0df200ac19f833900ea008c031834104ba241c0ff8817233a01940488736805700bc19c8341067e01d46d68907009a00ac0fc81fd0cd200bc02685a304ba073c011402b86720d0419f80751b5a018c0d1802f04ba008c032894100d201342d191cb22ea00aa034c63119ae2c72015c3410672003c19f80751b5a00ac599406585da0b841b9402b9e8a0974015404d80c60ce419f80751b5a068c1a0800f166601cc32082011e8a440456b402f86820ce4007833f00ea36b459980631e8a068c12e8023239646fc12b80390432191431082010057440404740278aaa0ada007c33904ba008c8e58045054e3b940398357067e01d41a0800f21420234026400f84ba01141b3802b0046308c10b82a7005e009c00f82ed067e0ce403a806300ca0f4c28a800f0ce62f1c12a83bc8057008c12e80451846085c153802b004e007c3c54065804609740228c23042e0a9c84f89270a8a125c19f833900ea36b408b404d951634e404740498df619aa01ac4a9079e1594275402380c60d0412e804904de099c1308249065601a401181631ce201347878caf1b5a04ac01c402380c601241378261065601a412e849b009209bc133832f004635fc0f1806304c20cac0348df7009a09241a0825d02a636b401c80030256009c11e402380c60124137832f049209b41a0825d05c6220448c8caf06de0c5493580db01ea040c60e8c09006a414c0bb86f9004500d6024826d04de30cc19f8339182600d40da8065185607040854065809209bc1368c6f18660cbc60e824700ca0cfc08c917f015a064447d80e709b2071c22080de80d3097413980ff1c3e0b8c79f4023804600e2024c25d067e0d04024807100d2058c022833900ea36b40594069809201c41b58df680930cfc19c807500d231341a08dad0106012401c80630672068c1a0825d15160be4719831505c60b940228e510c8a2cca024c06904ba012404a823b1c1904ae28a8aa307a610b43ba4095867e0ce403a8dad04ba0d0427280498b36012411085c0809309740348c4d067e0ce403a8083068236b4483816500c6068c02482f91515012612e83410b36254404a833916661bec2cd8951141a0124545802d179e08ca011d1b107a6008c2f240b3832e2cca034c0630672097409f8069016636e2069cbb114462e5c0c68b4281132e1406580891671018e12e806301a61b7c11d83390682241c0b08273062604ac0b2c0450ce21d5a095c0d304ba0584031823b01fe0594139830b056204aa0b2c80107be34a2095c25d00c608ec0b0827305e604aa0b0c3390682034c36f825d1516018c7a1890723963144039831f011e152c599412b81a61b7c1a083391666) (ReplayFast.packedGroup 6 0x2bec0438235030e0e2203cc33d0dd2013c0d185f3007604cc002905100521b1c432804d151a121c5eb82a2809b17cc030403b867a1ba402781a3002603f4014800f0036105c15080a50122021c0268fb5075a085402d8b4d0cea01cc31f8e9918ea00ec03c87350fa20e6c1ce837909f21d62026c33d002603f415080a50efe00a4374804f03461b5400d86c7009a2c7c57886fb09f2211407b8709017247ea048c33d002603f4150877f00521ba402781a3001e01f4086844f1f6a3c841458a3e809f00a40278c6d012201f2027c013067a03f400280c901e6029428a80cd010e1f9444c8cf9046e078448990a51b320144330838f009e024c820827111c50336009833d01fa145406480f300ae001482882210052003c36388bd021a28c407283bf013e0504227817d1a1503260028013067a03f403e80490fc9031e907801e80ef057c03b40bf83fe148c1d4805081771b1c3e68865009e458205cc5450a920aa400f405780260cf407e8029001e006c50789e7140a1bec05c89fd01223ed41d682150596050c1d78057169a04b405240b9867a006c502800f13ce0f4411b8235002603f445780b9009e033c00d8a05001e279c1e88237002603f404389ff017613dc27c805103fe029205dc9f30c7600a41a78a0e81730cf400d8a05001e279c4f9863b07a208d400980fd115e303c71b89ff071e0e8c3a385150036281400789e7002603f445783d10172029404380bb024a46d205dc4f90052283c37d8188817307fc2918076816f14ec00f40b18b5e16442d180e30b6d02ae56d89ff02a229f2046c0e10256217a030c6fb0259010e273887b22ee04c44a58324806b177468340338066007c5118b1d006a2d0c3668043119a2ec2019c033004e028a020c7a5003d00d601980a305421382019c0a30086034c00f84a9006a00e40588b43163a1b340218bb1175e010405c86451652087c01940358a2a253c37383d3006a1294007808d14d1010e0308b9700860a840514061808601843bf80aa815b0d2c2868423024a007c0fa819902f61e02021cb5d156a288c04f80a3168601844aa8baf163a3d0c3448b97015a010c5bb83f702620674244801e80c3018416480a281631f9403040ad975e2d7438080ad01620fdc4f78e650a8a13dc13d40b18e020d6c3f5845b156902b65d7870116ba285c381876f08da007c0cc80ad11ea2ad2056c38f015a027c55a40ad837206ec0f68125211633ca055ca23163a25545bb854302622d0c38084891cde217400f883f0f7a07242b3857d1756295c33240a9968e0d745df401d803a007a051c169008d02562a8806c812700a460b40759ed635141fb87f718ba3b1c4b840678c8201ca011c63d0c8a008a00fc6f50606025403a8b07143a0c5c00f8b8d0c62019c05486fb155208ac0498b89028e3c7408783230042142c09284d319e61f245a9409380ea1bd455480a90df6019c50e83030efe2d4c087809b0041019e03a86f5160e007c5c68a1d16e2025418181310c620c5c05481471e3a0c8c1158aa8803f1bd403a809300ea1bd402386f500ea007c5a98095155218d45838317143a0c0c055811f028e019c78e82df16e101063229100803f01d437a8aa9143a2c1c04a8303003e2e24058833b004211b431a831701462a640a388f51e3a0e3c04e8b710a16171c0208cf2813b04c41918221010e42cc8668122803f1bd403a8a1d012a2aa431a8b07062e0c0c05880a31532051c78e810f004207fc04d8b7102620c8c1108523010e0a640288295060e007c05d825a8137205c3d58465024101d604a913d0c6a03ec01480a30df61bd418188570fd201d40278b4d17de16741c783ad07460884103829b1da60cf43468a0103162b7203ac0950052028c37d86d1013644f437a830301f60274867800f002613dc19e8a4500ea0f4404381ff046e014204ec6d10df602740278b4d17de16741d683a30442081c14d833d140229fc02e8adc813b0cf40528a7f15da13e4867409b9b2603ea04ac6f5013a02545c9801b1715025604e80950dea0c0c056809b143a2e345b88317155204c431c822b06461edc83480a881670e5c05b803e815b025419e809d012a1bd45c686f5155208ac31c83170606024c05880a315321b6473a87cd104a3c74087832300420494056806f172102b62ca8df31dba0e3c24b84ca814f24440c5409d812a1bd404d8b9304d21bd45548a1d06062d4c04e8b71136604c419d8021062e021419c8f1d14be0c8c110897e813b0cec010893b077d026e19e80958dea2c14583802900362bfc04a809101e6029457684f914fe00a405188e5000a2b7431d834f01aa013a04ac8e506860efc03a4091a446120c4a88fb5075a1674408843881170e3c0a840898ac60002041c01b227102062f681ea80ff115422f907680d30fdc1634061801e29a202fcbaf03462d2489c81cc80a71bfc8794045968608ac56b402f92ce01940fe8009016900a60298029005e01fc02286e500be0204874405f805e031c21089b480a700a4017807f075a0f440298148808b00bc10a8028805f01141b38365005e036405e404586fe00be014804500c200bc11a800900be0184374859f0b7a1abc032405f808a301c0144045805e00a40228061046e08d4372800900d2021c28a805104be07f414b8101236207c2028c9150c85)))) (q (q (ReplayFast.packedGroup 6 0x11940bd8051024601d4381885d11de1dbc76381bd1c42049401c80f71ac604f207bd19d01ed036e2c581ff00c900a60148158801b07a42c5848d01b603bc006807503d205ec02d80510246068c42e8ec71c4200e414688f5071e1eac07bc38f0232244c01940db801a07a40bd80510246417c42e8ec700e701d409186d90e1605a446680d4801b019433b81a3003a07a40bd805b00a2048c07c80f7233a01ec06986e506ca0d9c24c871701aa066418d844523ba071c3e187c50f3e1db44058743088e11e4077802d1d9e0fec0b781bb00e60a6c175812f024e19b4161820501b60bd4006416f8e860fdc24c867702463b3c03986970e4600e401980eb0db605ba0bdc6fb0dfe007403a416980ea068c31e80290c8a00e40b4821282ef05a4063416b8036151473d84f708621314870816a82eb05940a1801e82db149c0d4401f8a7a007a0b5c541003d05a6204801e82cb12a400f40b38c6e02ca042c6cd01090156317805482c71b2423e41618cee067a0afc6e30f0d048e02d86390c5e18ec0198021042a03ba00bc16102be048c00b81c9003d048e3bf8f44802f00e40af8017042a03aa00bc15f002e02be10a8032802f1dfc06980d502461c043e6882302be068c0528df50bd208b41118395002e12dc2448050802f1dfc069849901aa1c0443987fd10ba200c293860b082e03dc24e8051015e0b6c09387430a8e44ac00b41618b5a057e09181a301aa1c04010815f0c7a18fc01480390dc61c641ab831b23061ef442e8f4304fe3d120afc1290042048c07680330efe3d141c38fb50071056601080d5098201d20abccd70071054e23680ee82a32284010414f9ada007a0a5c09306ba01e20a4cf3503e104d618c8134828b1c5c38d863d0fa9050e2b3801e828303bc11591b8809b1f940514035882e0fdc1fe801f102600d2021c04d0efe0182001c003008504fe00191f28067000c019409580060252011c0030045017e001805e808b000c022402b800600aa016c0030059023e001808e812f000c04b40af800602ba035c00300d504f60018174826f000c273413380060742096c00302d900e600180388257000c2834129800645da091c0030771048600182aa823f000c0ee411d80060b4a08dc0031e91046600191f8822f000c4d8411580062b92089c003142d043e001887a821b000c4aa410b8006153a082c00309c10406001812881ff000c12940fd800645a207dc003215103e6001890681ef000c48040f5800622da079c003127d03be0018ae881d3000c5b540e780062d52072c00313e1038e0018a1281c3000c51640d9800627da06ac00315ad034e0018af8819f000c53b40cd80062a9a064c003158103060018aac817f000c56240bb8006234205cc003174102b60018bc08157000c5b740a980062d2a04dc0031745024e0018b848123000c59a408d80062a4203ec003169101e60018b3880eb000c599407180062842033c00314a9018e0018a2e80c3000c52d405b80062a2a02bc003147501460018a0c809f000c528404d80062972020c003143100ee0018b828043000c01080a3168e2afc0398411006608ac01d8a2b0d9a01345df88cd004d00ee0018a2b06321b340268bbf21c62e7c381885d0f6e0c8c192818d008100860018b4700e61b3455f804d177e438c5158065009e2dfc192805116d242a402b8b9f045e1224441801f01f2021c28a84a9004200ec255405780062afc515805116d2027c854804f16fe01945a38073009a438c4598199004f009c00f405180ca0a840018073009e0c945bf8a2b168e0c640268bbf173e02a401086d901f2340467c82210c7a0452027c00300ca25641df402180060c5c366804d177e2afc8718bbb157a051c19c833b1e3a29cc0108323044208ac019804f24462da2027c6cd0a120e3c04e404d80062d1c001807314561b343808013004201345dd804f157e2af40ab82a30eda3c74056404f800601cc1928b7f008e01340098021173e28ac55e8339091229cc031801e809b000c009802112b201c2023c0030d12011a01dd05d0a8a0f1a014c0031666019c0d1401b8946007a002c1c3003d000e02b803b000a00a4374833d009e068c00980fd00361b1c099800300fa2c7c5708a83080a1bec02880a50a1201341c78da5162d01460ff809b1b6206c2001c33d009e00ec0998057000a088400980fd001e1b1c00180a503fe148c02d86fb00a203945188233108a0bcc441837306ae145c2c440518a4607fc04382371b26014202dc03b000a004c19e80fd005204344858087046a08dc05f4003867a013c01d813300ae001482880290dd2068c36a857100c2016c0018075151a2bac243846d00f2024c5ea814517a501e6363807911e901d6030804f067a15c402d8003007604cc37d80bb0076001437d808d046e08d4009833d01fa0184027857100b6000c2cd82210d8e303c9058e3701820e3c0558075003e12bc08d811c811b0184027833d0ae2016c0018057007604cc37481a30daa003c36380e51462142403cc37507f1000e2b8803b000a004c19e80fd09f201e445e82d70006093a03cc4f70b3600ec0028013067a03f4043823700f203a4028808d201a07845a782510ea101e61d88da480c30cf4027803b02661ba40d186d50be601e437784f900c200ec0028013067a03f4014810d1216) (ReplayFast.packedGroup 6 0x21409287af1e3a1ef430e918302863f5a003c02f000e038a017c67701c1001e092808500323d14380800110ba1ef43e687fb1e3a39bc41f87e908da010406c80f50026003c05080e5006a008401780b50fba0d5c068819302ea481c0034035824a021400c8f451cde20fc372860b08020d5c02a81430e3500461c783970129001e24c81f5231a00fc110838f0066001c0088020800f05fc1fe838f072e23240908032800319dc00080b906fe0d5c074801d0346021401880c901c20b343ca838a8003004c0508689010a001c0588021024a029407380c1062e0a7c040805f1e06027c00082c50f3a1e6c78e87bd107207d43b28615027e064c01a4001813e008414f82210642028c17991890b060b0c66c80010f360cb441c8c990c2a184c0cd81110b22170c01a805881470dcc66b81e9007206f4832815c8103039c0588021010a04941ab91830f861e7c41f815d007202041108cd681030a7c162809f1e05017e31e863f02461c6202ac02107fa021414f812502ba041c76b80390d6218f437186f70e2d001e01980b10042021433b80070072017c04080550181001e05880210066021437180a3014a039c060829f083a04d44218f030f42001a051c689014502c602380c1014a0c5c07380b1006608ac00c80cb027e02ca058c0a5003203040738f03013e04fc04440a782ce00ca044c6e50b3a1adc04440959c6e00ca02ec05d01b6116a042c01301420214344806c810b021404680910cee01f404a8125014e18f4058807101aa1b341ad87eb08b62a4c11983fd0536054402240b1814e18f433b807d01aa1b3409280850c3a208c048809506b61fac046868500e2116c1fb83fd00420174019804502c602c430f40a7812a03543668125012219dc03e88570e5e0d6c3f58085011a03c4038845b07ee0ff4010805d006608c40404085812a049433b801d00fa0234036808f0037024406a815b0fd601c422d83f70d9a14241c7881b010a3c740098317014204bc019805d013a01e400d816b016d025633b807d01221bfc00e806d08da023437e8021012a371435b9051008a2f9a04ac071014e1bf4010802f0cee01f404886ff003a01b423688d9011e2f4c5e5887f012a028404380b5020604cc0a6819b02e904ce1ee8e47121104be1c7839700f2147c0a741258cee0452090d0b30071041611580b281ef25fc03240b3872e0c8c80d87b50ffa02ca002c6ff0dfa050c002802081bb488c01940ab8d9a1f3404bcf1d206501fe71b8789071e08841a9404d812e024a024c07500b60db4028403d8cce00e2016c033008608ac022835d00e9005e33b822b002d00666c9850b196200b40f784a10a1624d40f28019156e0f4c33b81111ec21cac80590d907e211fc75e8185205500b60168f65006600e42c980190cee128401e80ab0df6003c02b831706f900f604c80330b261dfc0828677009e01d42f881ca805b3d9402680199eca00f46c9805f007a364c3d5911f0a161dfc7b284a103ee38fc00c8099047634fc07b802d19910066250850b223e07dc09c803d126a0e041e986e7224e037400c403d8a1600f437383d300920ec40bc4049a23e142c250803d03ee24d439581ef0efe0484806804900fe2992090d11f0a16128401e81f7027204ec1e980090bce1d8201ecf650efe045401c803d1b2600cc28085931eca00cc3648099047616dc5f48efc807b364c28584a1007a131208fc033010640cc0d1403da23e0e3c7b281250efe00cc01c8115023e050404180810ad6209c41288210fd6213c01e822b1cde023201ec25d022a048402d818b0079047e01981330242068c052805b023e04ba099c0390066164c08a85b910521edc819412f80661b2408680d50e0201cc07788ef03a60af477f412ba342008207fc03901fe008207cc05d00a101ce07c807282471b8c01c40738e02048c3648845110601d4028835d00e503e62d7805b01f2005c02f81a7124101a60cc8050801b016c00b80690a8a1dfc7a286e50e360d5c006406980b6005c3bf801d02263d14034801d0246194a02ec8570f121fa4110845b16b60172093c071026201e2090c121014903fe07f83868243054c0d141198c8a00e208bcfcb0159044e24c802b0199040624c8f1f21ad03de007812a80bf017c15080bc80bf00e401985930d9200c405e805f01d6020409080830d120c5c36d80ad06461bec3d987af104a1cb40d78497071e31a408b405f822600e4018805f007203dc019810103f601d2080c689017903de01980bd00620c5c0fd829304561a2405f40db87fa0082055c339019d029e046809f0121025e03a813100c500c604b8031024a3bac46d8100812f00c4775800f00f7025c0724031824a358a016c02d07c60ecc1d083d700121284373824b196204443ba80311e6a2a8a021c133017d00b67b2802d076200cc0758465071e02043bf8f09007203840218120805b00b47b2803908ca19dc03a80bf071e1dfc1d880ab006606bc41387eb0316018a021c0a7035d00b637d8f65007211941c784b307ca0ec401986c90be200b4021805711ea14e2016c77f020a00e4019859301021bec0168083160500b63bf81050066164c37d830f050d007e0c9801e801b036c24080db001a01440168dc501ee007403281ff00f60d9c06a816d194103de06d8dc5005a03bc006848d0346)) (q (ReplayFast.packedGroup 5 0x4248828003021e03641fb8489018d00260048015001e08ec008801301421f946cc8021062e003c00a8009047600441108f450cee002c67c863d00560c8c09b804d0982049a004c015003e004c050800f00de0022015c10b0f61002667c889908ae0c3c33b8087052e0bbc33f891301ae0f8c0048076803f0054008800f04423d1433b800b02161ec40154011802a19dc03a86fb01a6016c00782211e8a007c01a8011047608542ce8e3700a2022c07740118cee0c3c63686a101de11940088048806b00e400a86771e8a002c010812900d60e1a00fc0d5002a016c0078f45055a314401086770a9601d2007c00f003e03dc00a401f809600540278677019e1bec005809900f602aa00ac01500fa00ec070803501721c04365800b10ba200c174884511061c0c3e38165078e216c2a2801e802b01f40d18319015a1b940708035017200ec00580c9002a008414f8037033209948d04037828605d40b281450e360f842c88fe8802b0054005803b00fa04b405781a30e021b2c04185b0806b005400982a1014100963de849903320094095401580761b2c0058001015a1bec38187b7034601f400a8033010604b40fa401580761b2c0058001002a01f405686d90df61c0c3e3835d197e00dc08b4015804200ec365800b000202b437d87030f8e032400080ad002a01f2017c6d9005e04647e5402f8db21c0442e8fcb0f7a18f43208cbf00420a6c7dc400b8016004c050800f022a03ec017863b00de0182017c0130142003c03780568017002c086800b006618e40078c6d00ad002e134800b042a008431780c88057003c03d903280171a0408a8629004218c40574005800a0002003c14302ea0c4438d400180323d1400080850e02049433b8007034603bc069805b10ae217441f872f0f7a00ac010800b20ce1a5c31e80f101f203aa005c01901a602140928545028601a4005402b80323d14042870106b6202c092815d053e00e433285450472050a003c08500323d143808125000e00bc737885d107e1ef40158021006a057414f80390366050c332403580560004003808500320494066811d002612240508165028614540b0402b810a1c040008019024a3d143e68f1d000e1b944de802b019a02ec08e8013016a12240fa80a1001e031406181650286088402b84dd02be0522015c0850e0200640928f450f9a3c7418c802b026207d4115807f006500be00380850632006433b80e90236032401d809f005e00840448105006500be33b80070192006401d811b010a0c647a286e5024a0a7c01781f5044200d40ab811e806b1c0436d8597028a15140a18199020100be00c8f450dca) (q (ReplayFast.packedGroup 4 0x112003c07100071b34004800b000600440078013000e018a009c06500260c64366800b0e021c0c3db800300220c8c007885d002a052c021802d004a009a00ac0130d9a002c380885d0f7a0194166802680271b3400580030022003c004800701350046018813e801f0004032800f05421b34005870110e61db442e87bd100601940aa8003019603cc78184991e5e06cc0cc82cd00a614cc0e282d51166111c06f400f86321b3400587010e061edc19182210002000c00e80c1002e0372001c6cd00161c0400487030f6e0c643408003001e024c02680bf06460884115803300fe03f466b80fe801f0024366800b000f0d7401740038dca1b34005870110ba1ef400380030a8a1b9400087010d9a002c004885d0f7a200c42b8825022614bc29682db07ee03640078357069a1c6431e8011006608540109225031d004631e80ed02ce00f4010400f86321b3484b8173053600843608723014e00e2001c6e500021c04366800b10ba1ef418c87170e360d5c06880030066003c0cc80d902e60854010400f8e021b34005885d0f7a03440c980c702e22542001c7010d9a002c42e87bd0dca1c6c1ab9097053603440c980010006008477281770072044c11f40038e021b34005885d0f7a1b9438d835701a2064c84b87170c7a215c41f860b0b2a) (ReplayFast.packedGroup 3 0x37a80190006002434080050002035400680730065001600180d500b60024340802900ea1bec7a2800b0db20d7442e8fcb0f7a16cc0114003800a000c0464005800a000c0474005800e003c00280030012049c36680970545003e00181270d9a002c0548097028d001e001800700da002403886cd0016011400780a9021639d43f480110122017400d401180061784022400f8006011411092230001001e0238003011a000c054800300f21bec01880030016001c055822500cd001e00586cd028e1fec78e80070062000c05e8027062e4634191838f013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35074 : (runProg 6 (evenMask 217) (s35074,get4 s35074 0) p35074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h94 h96 h100 h107 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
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
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s35074 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z804 96),(R (R Z4944 u78 78) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1897,(R Z6681 u116 116),Z1897,Z1897⟩,⟨(R Z2687 u36 36),(R Z7484 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,⟨(R u28 Z988 28),(R (R Z5201 u86 86) u90 90),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u100 Z2067 100),Z6889,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2878,(R Z7721 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z369 71),(R Z4305 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1204 u32 32),(R Z5392 u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2264 u36 36) u43 43),Z7023,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z585,Z4763,Z585,Z585⟩,⟨(R u65 Z1689 65),Z5785,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7259,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5044 u78 78),Z864,Z864⟩,⟨Z1936,Z6767,Z1936,Z1936⟩,⟨(R (R Z2767 u118 118) u125 125),Z7540,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z268,Z4042,Z268,Z268⟩,⟨Z1038,(R Z5267 u86 86),Z1038,Z1038⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6917,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7826,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4552,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),(R Z5408 u90 90),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2285 100),Z7059,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3317⟩,⟨⟨Z623,(R Z4795 u90 90),Z623,Z623⟩,⟨(R u100 Z1740 100),Z5850,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2542 121),Z7303,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5077 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6804 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,Z7618,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z4179,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u30 30),(R Z5310 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z6939,Z2171,Z2171⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4666,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5574 u93 93),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7105 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u7 Z707 7),Z4866,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,Z5872,Z1777,Z1777⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7371,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z972 28),Z5173,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2022 71),Z6863,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2858,Z7667,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R Z4274 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5367 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),Z6978,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z555,Z4728,Z555,Z555⟩,⟨(R u27 Z1571 27),Z5744,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z7177,Z2435,Z2435⟩,Z3430⟩,⟨⟨(R u71 Z746 71),Z4902,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1853 100),Z6271,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2660 u116 116),Z7438,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R (R Z4948 u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R Z6729 u116 116),Z1905,Z1905⟩,⟨(R Z2692 u36 36),Z7495,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨Z999,(R (R Z5205 u86 86) u90 90),Z999,Z999⟩,⟨Z2071,Z6894,Z2071,Z2071⟩,⟨Z2890,Z7729,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,(R Z5396 u90 90),Z1215,Z1215⟩,⟨(R u107 Z2269 107),(R Z7029 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z594,(R Z4773 u86 86),Z594,Z594⟩,⟨(R u65 Z1698 65),Z5821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7278,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z879,(R Z5049 u78 78),Z879,Z879⟩,⟨(R Z1949 u46 46),Z6775,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2774 62),(R Z7555 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4049 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1049,(R Z5290 u86 86),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6921,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2939 57),Z7833,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z452,Z4583,Z452,Z452⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5412 u90 90),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2310,Z7064,Z2310,Z2310⟩,Z3325⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4815 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1746,Z5857,Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z7316,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z926 27),(R Z5082 u90 90),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,Z7622,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4192 u86 86) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R (R Z5330 u90 90) u93 93),Z1129,Z1129⟩,⟨(R Z2186 u122 122),(R Z6957 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z493,Z4680,Z493,Z493⟩,⟨(R u28 Z1414 28),(R Z5584 u93 93),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2404,(R Z7116 u116 116),Z2404,Z2404⟩,Z3382⟩,⟨⟨(R u7 Z716 7),Z4882,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6031,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2613,Z7384,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z5181,Z976,Z976⟩,⟨Z2033,Z6871,Z2033,Z2033⟩,⟨Z2863,(R Z7676 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z341 7),(R Z4288 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5371 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2235 107),Z6988,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3071⟩,⟨⟨(R u28 Z562 28),(R (R Z4735 u78 78) u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1605 u91 91) u93 93),Z5748,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u107 Z2440 107),Z7196,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3447⟩,⟨⟨Z758,(R (R Z4907 u78 78) u93 93),Z758,Z758⟩,⟨(R u100 Z1862 100),(R Z6395 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2664 u116 116),Z7443,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4977 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,Z6744,Z1921,Z1921⟩,⟨Z2740,Z7506,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3988 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5233 u86 86) u93 93),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2075 100),Z6898,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2900 u64 64),Z7782,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4516,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1227,(R Z5400 u90 90),Z1227,Z1227⟩,⟨(R u107 Z2275 107),Z7038,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3255⟩,⟨⟨(R Z598 u92 92),(R Z4783 u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1717,Z5833,Z1717,Z1717⟩,⟨Z2507,(R Z7292 u116 116),Z2507,Z2507⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,(R (R Z5057 u86 86) u90 90),Z887,Z887⟩,⟨(R (R Z1971 u110 110) u118 118),Z6787,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),Z7582,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4105 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5299 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z7844 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨(R u28 (R u27 Z1350 27) 28),(R Z5416 u90 90),(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R Z2319 u46 46),Z7073,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3337⟩,⟨⟨Z654,Z4849,Z654,Z654⟩,⟨(R u100 Z1752 100),Z5862,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2566,Z7334,Z2566,Z2566⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R Z5086 u90 90),Z950,Z950⟩,⟨(R u71 Z2007 71),Z6818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,(R Z7632 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z329 71),(R Z4248 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5335 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2219 107),Z6967,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u107 Z526 107),Z4703,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1469 u30 30),Z5715,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u43 43),(R Z7126 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3388⟩,⟨⟨(R u7 Z723 7),Z4889,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1797 100),Z6071,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2632,(R Z7393 u116 116),Z2632,Z2632⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z980,Z5186,Z980,Z980⟩,⟨(R Z2052 u36 36),(R Z6879 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2868,(R Z7703 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z361 71),(R Z4294 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5376 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2239 107),Z7005,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u28 Z566 28),(R Z4748 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5766,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2454,(R Z7225 u116 116),Z2454,Z2454⟩,Z3469⟩,⟨⟨(R Z779 u32 32),(R Z4919 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6471,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2670,(R Z7472 u116 116),Z2670,Z2670⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5019 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z6758,Z1925,Z1925⟩,⟨Z2757,(R Z7520 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4020,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5262 u86 86),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2089 57),Z6905,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7817 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4541,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5404 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2279 100),Z7054,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z609,(R Z4791 u90 90),Z609,Z609⟩,⟨(R Z1734 u36 36),Z5844,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2521 57),Z7298,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5070 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6799,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2790 62),(R Z7603 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4127 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5303 u86 86),Z1082,Z1082⟩,⟨(R Z2157 u46 46),Z6932,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2955 121),(R Z7851 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4643,Z470,Z470⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5549 u93 93),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2336,Z7087,Z2336,Z2336⟩,Z3355⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4858,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1757,Z5868,Z1757,Z1757⟩,⟨Z2585,Z7347,Z2585,Z2585⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u91 91),Z5145,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u71 Z2016 71),(R Z6837 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,Z7652,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4260 u90 90) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R Z5339 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2224 107),Z6973,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z551,Z4716,Z551,Z551⟩,⟨(R u27 Z1564 27),Z5739,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,(R Z7161 u116 116),Z2430,Z2430⟩,Z3415⟩,⟨⟨(R u71 Z739 71),Z4896,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1846 100),Z6191,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2655,Z7417,Z2655,Z2655⟩,Z3647⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3877,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z984 28),(R (R (R Z5194 u86 86) u90 90) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u100 Z2057 100),Z6885,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2874,Z7717,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z365 71),(R Z4300 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,(R Z5380 u90 90),Z1195,Z1195⟩,⟨Z2254,Z7016,Z2254,Z2254⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z577,(R Z4752 u90 90),Z577,Z577⟩,⟨(R u1 Z1666 1),Z5778,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z7234,Z2472,Z2472⟩,Z3473⟩,⟨⟨(R u96 Z790 96),(R (R Z4936 u78 78) u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1874,Z6509,Z1874,Z1874⟩,⟨Z2677,(R Z7477 u116 116),Z2677,Z2677⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R (R Z4945 u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1899,(R Z6695 u116 116),Z1899,Z1899⟩,⟨(R Z2689 u36 36),(R Z7488 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3882,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z989,(R (R Z5202 u86 86) u90 90),Z989,Z989⟩,⟨(R u100 Z2068 100),Z6890,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2884,Z7722,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z370 71),(R Z4306 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,(R Z5393 u90 90),Z1205,Z1205⟩,⟨(R (R Z2266 u36 36) u43 43),Z7024,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z587,Z4765,Z587,Z587⟩,⟨(R u65 Z1692 65),Z5786,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z7263 u116 116),Z2487,Z2487⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z5045 u78 78),Z871,Z871⟩,⟨Z1937,Z6768,Z1937,Z1937⟩,⟨(R (R Z2769 u118 118) u125 125),Z7541,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z269,Z4043,Z269,Z269⟩,⟨Z1044,(R Z5273 u86 86),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z6918,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2933 57),(R Z7830 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z436,Z4560,Z436,Z436⟩,⟨(R Z1313 u30 30),(R Z5409 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u100 Z2286 100),Z7061,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3318⟩,⟨⟨Z638,(R Z4796 u90 90),Z638,Z638⟩,⟨(R u100 Z1741 100),Z5852,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2544 121),Z7307,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5078 u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),Z6805,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2829,Z7619,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z320 71),Z4184,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1100 u30 30),(R Z5311 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2177,Z6940,Z2177,Z2177⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z490 u90 90),Z4667,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 (R u27 Z1404 27) 28),(R Z5575 u93 93),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R Z2347 u125 125),Z7110,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩,⟨⟨(R u7 Z710 7),Z4878,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6005,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7377,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z5176,Z973,Z973⟩,⟨(R u71 Z2023 71),Z6864,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2859,Z7673,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z338 7),(R Z4276 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5368 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2232 107),(R Z6980 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u121 Z3055 121)⟩,⟨⟨Z557,Z4730,Z557,Z557⟩,⟨(R u27 Z1572 27),Z5745,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,Z7182,Z2437,Z2437⟩,Z3441⟩,⟨⟨(R u71 Z748 71),Z4903,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1855 100),Z6301,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2661 u116 116),Z7439,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4949 u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,Z6731,Z1914,Z1914⟩,⟨Z2719,Z7496,Z2719,Z2719⟩⟩,⟨⟨Z194,Z3967,Z194,Z194⟩,⟨Z1002,(R (R Z5206 u86 86) u90 90),Z1002,Z1002⟩,⟨Z2072,Z6895,Z2072,Z2072⟩,⟨Z2894,(R Z7732 u116 116),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z392 1),(R Z4312 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),(R Z5397 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z7032 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z595 u92 92),(R Z4778 u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1703 65),Z5825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7279,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5052 u78 78),Z882,Z882⟩,⟨(R Z1950 u46 46),(R Z6777 u116 116),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2777 62),(R Z7566 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4052 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1062,(R Z5295 u86 86),Z1062,Z1062⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6923,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2940 57),Z7834,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z453,Z4584,Z453,Z453⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5413 u90 90),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2313,(R Z7066 u116 116),Z2313,Z2313⟩,Z3326⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4819 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1749 100),Z5858,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2551 121),Z7320,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5083 u90 90),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,(R Z7625 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6959,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u27 Z499 27),Z4686,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5586 u93 93),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2405,Z7120,Z2405,Z2405⟩,Z3384⟩,⟨⟨(R u7 Z719 7),Z4886,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),Z6043,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2619,Z7385,Z2619,Z2619⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z5183,Z977,Z977⟩,⟨Z2038,(R Z6872 u116 116),Z2038,Z2038⟩,⟨Z2864,Z7677,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z342 7),(R Z4290 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5372 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2236 107),(R Z6990 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z563 28),(R Z4744 u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5750,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2444 107),Z7207,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3451⟩,⟨⟨Z762,(R Z4915 u78 78),Z762,Z762⟩,⟨(R (R u100 Z1865 100) u116 116),Z6401,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2665,Z7455,Z2665,Z2665⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5010 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,(R Z6746 u116 116),Z1922,Z1922⟩,⟨Z2741,Z7508,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3995 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1019 u116 116),(R (R Z5234 u86 86) u93 93),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2076,(R Z6899 u116 116),Z2076,Z2076⟩,⟨(R Z2902 u64 64),Z7783,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4524,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),(R Z5401 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7041,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3256⟩,⟨⟨Z599,(R (R Z4785 u90 90) u93 93),Z599,Z599⟩,⟨Z1718,Z5835,Z1718,Z1718⟩,⟨(R u57 Z2509 57),Z7293,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨Z888,(R Z5062 u86 86),Z888,Z888⟩,⟨(R Z1973 u118 118),(R Z6791 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2786 62),(R Z7586 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4108 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5300 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,Z6927,Z2136,Z2136⟩,⟨(R u57 Z2946 57),Z7845,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,Z4632,Z461,Z461⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5417 u90 90),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨(R Z2320 u46 46),Z7075,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3351⟩,⟨⟨Z657,Z4852,Z657,Z657⟩,⟨(R u100 Z1753 100),Z5864,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2576,Z7337,Z2576,Z2576⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u91 91),(R Z5087 u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2851,Z7637,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),(R Z4249 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5336 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2220 107),(R Z6969 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z540 u91 91),Z4704,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1470 u30 30),Z5730,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2427 u43 43),Z7139,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3390⟩,⟨⟨(R u7 Z725 7),Z4891,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6083,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2634,Z7394,Z2634,Z2634⟩,Z3642⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨(R u28 Z981 28),Z5188,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2053 u36 36),(R Z6881 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2869,Z7706,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z362 71),(R Z4295 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5377 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2240 107),Z7010,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z573,(R Z4749 u78 78),Z573,Z573⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5771,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2459,Z7227,Z2459,Z2459⟩,Z3470⟩,⟨⟨Z780,(R (R (R Z4921 u78 78) u86 86) u90 90),Z780,Z780⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6485 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2671,Z7474,Z2671,Z2671⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5031 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6760,Z1928,Z1928⟩,⟨Z2761,Z7521,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4022,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5264 u86 86),Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z6909,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7821 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4546,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5405 u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2281,Z7055,Z2281,Z2281⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z611,(R Z4792 u90 90),Z611,Z611⟩,⟨(R Z1735 u36 36),Z5845,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),Z7299,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5071 u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1977,Z6800,Z1977,Z1977⟩,⟨(R u62 Z2792 62),Z7606,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4128 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1086,(R Z5305 u86 86),Z1086,Z1086⟩,⟨(R Z2159 u46 46),Z6933,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2956 121),(R Z7852 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4644,Z481,Z481⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5562 u93 93),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7089,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4861,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z5869,Z1758,Z1758⟩,⟨Z2586,Z7349,Z2586,Z2586⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),Z5146,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),Z6838,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,Z7654,Z2855,Z2855⟩⟩,⟨⟨Z334,(R Z4270 u90 90),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5363 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2225 107),Z6975,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨(R u28 Z552 28),Z4720,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u27 Z1565 27),Z5740,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u107 Z2432 107),(R Z7172 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3422⟩,⟨⟨(R u71 Z740 71),Z4897,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1848 100),Z6245,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2657,Z7419,Z2657,Z2657⟩,Z3649⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3878,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z985 28),(R (R Z5197 u86 86) u90 90),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2058,Z6886,Z2058,Z2058⟩,⟨Z2875,Z7718,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z366 71),(R Z4301 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R Z5381 u90 90),Z1198,Z1198⟩,⟨Z2255,(R Z7020 u116 116),Z2255,Z2255⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z579,(R Z4754 u93 93),Z579,Z579⟩,⟨(R u1 Z1668 1),Z5781,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7236 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3475⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1876,Z6511,Z1876,Z1876⟩,⟨Z2679,Z7478,Z2679,Z2679⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z4946 u78 78) u90 90),Z811,Z811⟩,⟨Z1900,Z6713,Z1900,Z1900⟩,⟨(R Z2690 u36 36),Z7490,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3883,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z990 28),(R (R Z5203 u86 86) u90 90),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u100 Z2069 100),Z6892,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2885,Z7723,Z2885,Z2885⟩⟩,⟨⟨Z386,(R Z4307 u90 90),Z386,Z386⟩,⟨(R Z1207 u32 32),(R Z5394 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z7025 u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3211⟩,⟨⟨Z590,Z4766,Z590,Z590⟩,⟨(R u65 Z1694 65),Z5788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7267,Z2489,Z2489⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R Z5046 u78 78),Z875,Z875⟩,⟨(R Z1945 u46 46),Z6770,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7552,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4044,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1046,(R Z5274 u86 86),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),Z7831,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,Z4568,Z440,Z440⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5410 u90 90),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u100 Z2288 100),Z7062,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3319⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4797 u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1743,Z5854,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7311,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5080 u90 90),Z917,Z917⟩,⟨(R u7 Z1990 7),Z6807,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z7620,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4189 u86 86) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),(R Z5312 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6953,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4668,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z1409 28),(R Z5579 u93 93),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2401,Z7112,Z2401,Z2401⟩,Z3376⟩,⟨⟨(R u7 Z713 7),Z4880,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u36 36),Z6007,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7379,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z5178,Z974,Z974⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,⟨Z2860,Z7674,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z339 7),(R Z4284 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5369 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2233 107),Z6983,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u28 Z558 28),Z4731,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1588 96),Z5746,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u107 Z2438 107),Z7184,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3443⟩,⟨⟨(R u71 Z749 71),(R (R Z4904 u78 78) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),Z6325,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2662 u116 116),Z7440,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4950 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,Z6733,Z1919,Z1919⟩,⟨Z2723,(R Z7499 u116 116),Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3984 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1008,(R (R Z5207 u86 86) u90 90),Z1008,Z1008⟩,⟨(R u100 Z2073 100),Z6896,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2897,Z7770,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z398 1),(R Z4415 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1225 96),(R Z5398 u90 90),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2272 107),Z7033,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z596 u92 92),(R Z4779 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1704 65),Z5826,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u128 128),Z7280,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R Z5054 u78 78),Z883,Z883⟩,⟨Z1951,Z6779,Z1951,Z1951⟩,⟨(R u62 Z2780 62),Z7572,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4059 u78 78) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5296 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6924,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2942 57),Z7836,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z456,Z4588,Z456,Z456⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5414 u90 90),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2316 u46 46),Z7068,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3327⟩,⟨⟨(R Z651 u93 93),(R Z4822 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1750 100),Z5859,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2556,Z7326,Z2556,Z2556⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z944,(R Z5084 u90 90),Z944,Z944⟩,⟨(R u7 Z1996 7),(R Z6816 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,Z7626,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z4244 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6964,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z515 u43 43),Z4687,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,Z5710,Z1461,Z1461⟩,⟨Z2411,Z7122,Z2411,Z2411⟩,Z3385⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6047,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2620,(R Z7386 u116 116),Z2620,Z2620⟩,Z3627⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),Z5184,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2044,Z6873,Z2044,Z2044⟩,⟨Z2865,Z7697,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z343 7),(R Z4291 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5374 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2237 107),Z7001,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u28 Z3091 28)⟩,⟨⟨Z564,(R Z4745 u78 78),Z564,Z564⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5751,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2446 107),Z7209,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3456⟩,⟨⟨Z771,(R Z4916 u78 78),Z771,Z771⟩,⟨(R u100 Z1866 100),Z6449,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2667,Z7462,Z2667,Z2667⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5016 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,Z6748,Z1923,Z1923⟩,⟨Z2743,(R Z7510 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4011,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5258 u86 86),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2080,Z6900,Z2080,Z2080⟩,⟨(R Z2904 u64 64),Z7784,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u86 86),(R Z5402 u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z7047,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3257⟩,⟨⟨Z602,(R Z4788 u90 90),Z602,Z602⟩,⟨Z1720,Z5837,Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z7294,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R Z5067 u86 86),Z894,Z894⟩,⟨(R (R Z1974 u110 110) u118 118),Z6793,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2787 62),Z7587,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4115 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,(R Z5301 u86 86),Z1077,Z1077⟩,⟨Z2138,Z6928,Z2138,Z2138⟩,⟨(R u57 Z2947 57),(R Z7848 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4636,Z462,Z462⟩,⟨(R u27 Z1358 27),(R Z5540 u93 93),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2332,Z7076,Z2332,Z2332⟩,Z3352⟩,⟨⟨Z663,Z4853,Z663,Z663⟩,⟨(R u100 Z1754 100),Z5865,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2581,Z7339,Z2581,Z2581⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z966,(R Z5113 u93 93),Z966,Z966⟩,⟨(R u71 Z2012 71),(R Z6827 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,Z7639,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z331 71),(R Z4251 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z5337 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2222 107),Z6970,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨Z546,Z4712,Z546,Z546⟩,⟨(R Z1472 u30 30),Z5736,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),(R Z7156 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3412⟩,⟨⟨(R u71 Z733 71),Z4892,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1805 107),Z6087,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2635,Z7398,Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3875,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z982,Z5190,Z982,Z982⟩,⟨(R Z2055 u36 36),(R Z6883 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2872,Z7707,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z363 71),(R Z4296 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1186,(R Z5378 u90 90),Z1186,Z1186⟩,⟨(R u107 Z2241 107),Z7011,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z574,(R Z4750 u78 78),Z574,Z574⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨Z2461,Z7232,Z2461,Z2461⟩,Z3471⟩,⟨⟨(R Z783 u32 32),(R (R Z4931 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6489,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2673,Z7475,Z2673,Z2673⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5034 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z6762 u116 116),Z1931,Z1931⟩,⟨Z2764,Z7533,Z2764,Z2764⟩⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,⟨Z1025,(R Z5265 u86 86),Z1025,Z1025⟩,⟨(R u57 Z2100 57),Z6911,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7822,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z428 65),Z4547,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5406 u90 90),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u100 Z2282 100),Z7056,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z620,(R Z4793 u90 90),Z620,Z620⟩,⟨(R Z1738 u36 36),Z5846,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2538 121),Z7300,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u86 86),(R Z5072 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1981 7),Z6801,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z7607,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4164,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5307 u86 86),Z1088,Z1088⟩,⟨(R Z2161 u46 46),Z6937,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4648,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5564 u93 93),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7090,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3359⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4863,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1763,Z5870,Z1763,Z1763⟩,⟨Z2596,Z7364,Z2596,Z2596⟩,Z3589⟩⟩,⟨⟨⟨Z87,Z3839,Z87,Z87⟩,⟨Z970,Z5155,Z970,Z970⟩,⟨(R u71 Z2019 71),Z6850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2856,Z7661,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z335 7),(R Z4272 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5365 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),Z6976,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u121 Z3045 121)⟩,⟨⟨Z553,Z4723,Z553,Z553⟩,⟨(R u27 Z1566 27),Z5741,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u107 Z2433 107),Z7174,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3425⟩,⟨⟨(R u71 Z742 71),Z4899,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1849 100),Z6249,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2658,(R Z7421 u116 116),Z2658,Z2658⟩,Z3651⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3879,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z986,(R (R Z5198 u86 86) u90 90),Z986,Z986⟩,⟨(R u100 Z2061 100),Z6887,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2876,Z7719,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z367 71),(R Z4303 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1201,(R Z5390 u90 90),Z1201,Z1201⟩,⟨Z2258,Z7021,Z2258,Z2258⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z581,Z4761,Z581,Z581⟩,⟨(R u1 Z1672 1),Z5782,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7242,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3489⟩,⟨⟨(R u96 Z801 96),(R (R Z4941 u78 78) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1879,Z6577,Z1879,Z1879⟩,⟨Z2681,(R Z7481 u116 116),Z2681,Z2681⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4947 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6725,Z1903,Z1903⟩,⟨(R Z2691 u36 36),Z7493,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3884,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z997,(R (R Z5204 u86 86) u90 90),Z997,Z997⟩,⟨Z2070,Z6893,Z2070,Z2070⟩,⟨Z2888,(R Z7728 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4308 u90 90),Z387,Z387⟩,⟨(R u96 Z1213 96),(R Z5395 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2268 u36 36),Z7026,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3231⟩,⟨⟨(R Z593 u92 92),(R (R Z4768 u86 86) u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1695 65),Z5818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7272,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R Z5048 u78 78),Z877,Z877⟩,⟨(R Z1948 u46 46),Z6773,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2771 u125 125),Z7553,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z295 u78 78),Z4048,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1047,(R Z5275 u86 86),Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2938 57),(R Z7832 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z447,Z4576,Z447,Z447⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5411 u90 90),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,Z3322⟩,⟨⟨(R Z647 u78 78),(R Z4798 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7314,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z922 27),(R Z5081 u90 90),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u7 Z1992 7),Z6809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2831,(R Z7621 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4191 u86 86) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),(R (R Z5329 u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6955,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4672,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 Z1410 28),(R Z5582 u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2403,Z7113,Z2403,Z2403⟩,Z3378⟩,⟨⟨(R u7 Z714 7),Z4881,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6029,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7383,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z5180,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2032,Z6870,Z2032,Z2032⟩,⟨Z2862,Z7675,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z340 7),(R Z4286 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5370 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2234 107),Z6986,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u28 Z560 28),Z4732,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1589 96),Z5747,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u107 Z2439 107),Z7190,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3446⟩,⟨⟨(R u71 Z751 71),(R (R Z4905 u78 78) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1859 100),Z6383,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2663 u116 116),(R Z7442 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4951 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,Z6742,Z1920,Z1920⟩,⟨Z2735,Z7500,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3986 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5227 u86 86) u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u100 Z2074 100),Z6897,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2899 u64 64),Z7776,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4416 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1226 96),(R Z5399 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z7036 u116 116),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3254⟩,⟨⟨(R Z597 u92 92),(R Z4782 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1712,Z5830,Z1712,Z1712⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7281 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,(R Z5056 u78 78),Z885,Z885⟩,⟨Z1963,Z6780,Z1963,Z1963⟩,⟨(R u62 Z2781 62),(R Z7576 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4060 u78 78) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u86 86),(R Z5297 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2943 57),(R Z7842 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z458,Z4624,Z458,Z458⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5415 u90 90),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2318 u46 46),Z7069,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3335⟩,⟨⟨Z653,(R Z4824 u93 93),Z653,Z653⟩,⟨(R u100 Z1751 100),Z5860,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,Z7328,Z2560,Z2560⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z947,(R Z5085 u90 90),Z947,Z947⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,(R Z7630 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z327 71),(R Z4247 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2217 107),Z6965,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3018⟩,⟨⟨(R u107 Z523 107),Z4688,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1464,Z5713,Z1464,Z1464⟩,⟨(R Z2423 u43 43),Z7123,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3386⟩,⟨⟨(R u7 Z722 7),Z4888,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6049,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2623,Z7387,Z2623,Z2623⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),Z5185,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2045,(R Z6876 u116 116),Z2045,Z2045⟩,⟨Z2866,Z7699,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z344 7),(R Z4292 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5375 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2238 107),Z7003,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z565 28),(R Z4746 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1640 96),Z5752,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2451,Z7221,Z2451,Z2451⟩,Z3458⟩,⟨⟨Z773,(R Z4917 u78 78),Z773,Z773⟩,⟨(R (R u100 Z1867 100) u116 116),Z6469,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2668,Z7468,Z2668,Z2668⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5018 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6749,Z1924,Z1924⟩,⟨Z2744,Z7518,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4019,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5261 u86 86),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,⟨Z2914,(R Z7785 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),Z4540,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5403 u90 90),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u107 Z2278 107),Z7049,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z605,(R Z4789 u90 90),Z605,Z605⟩,⟨Z1729,Z5841,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z7295,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,(R Z5068 u86 86),Z906,Z906⟩,⟨(R (R Z1975 u110 110) u118 118),Z6795,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z7599,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4116 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R Z5302 u86 86),Z1079,Z1079⟩,⟨Z2151,(R Z6930 u116 116),Z2151,Z2151⟩,⟨(R u57 Z2948 57),(R Z7849 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z464,Z4640,Z464,Z464⟩,⟨(R u27 Z1367 27),(R Z5541 u93 93),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2334,(R Z7080 u116 116),Z2334,Z2334⟩,Z3353⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4857,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,Z5866,Z1755,Z1755⟩,⟨Z2582,(R Z7341 u116 116),Z2582,Z2582⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u91 91),Z5144,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u71 Z2013 71),Z6833,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2853,(R Z7641 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4259 u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2223 107),Z6971,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z549 28),Z4715,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨Z2429,Z7158,Z2429,Z2429⟩,Z3413⟩,⟨⟨(R u71 Z736 71),Z4895,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1845 100),(R Z6095 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2652,Z7405,Z2652,Z2652⟩,Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3876,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,Z5192,Z983,Z983⟩,⟨(R Z2056 u36 36),Z6884,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2873,Z7712,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z364 71),(R Z4298 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1194,(R Z5379 u90 90),Z1194,Z1194⟩,⟨Z2242,(R Z7014 u116 116),Z2242,Z2242⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z576,(R Z4751 u86 86),Z576,Z576⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z7233,Z2463,Z2463⟩,Z3472⟩,⟨⟨(R Z784 u32 32),(R (R Z4935 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1871,Z6497,Z1871,Z1871⟩,⟨Z2675,Z7476,Z2675,Z2675⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5040 u78 78),Z859,Z859⟩,⟨Z1934,Z6765,Z1934,Z1934⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7537 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z267,Z4041,Z267,Z267⟩,⟨Z1032,(R Z5266 u86 86),Z1032,Z1032⟩,⟨(R u57 Z2102 57),Z6912,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7825 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4548,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1291 28),(R Z5407 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2283 100),Z7057,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R Z3263 u125 125)⟩,⟨⟨Z621,(R Z4794 u90 90),Z621,Z621⟩,⟨(R u100 Z1739 100),Z5848,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2541 121),Z7301,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u90 90),(R (R Z5074 u90 90) u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1984 7),Z6802,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z7612,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z4177,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1092,(R Z5308 u86 86),Z1092,Z1092⟩,⟨(R Z2162 u46 46),Z6938,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z488 u78 78),Z4665,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 (R u27 Z1402 27) 28),(R Z5570 u93 93),(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7101,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3372⟩,⟨⟨Z705,Z4865,Z705,Z705⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7366,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z971,Z5170,Z971,Z971⟩,⟨(R u71 Z2021 71),(R Z6854 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z7662,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),(R Z4273 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5366 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2228 107),Z6977,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u28 Z554 28),Z4724,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1569,Z5742,Z1569,Z1569⟩,⟨(R u107 Z2434 107),Z7175,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z4901,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),Z6269,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2659,Z7428,Z2659,Z2659⟩,Z3661⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3880,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z987 28),(R (R Z5200 u86 86) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z2062 100),Z6888,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2877,Z7720,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z368 71),(R Z4304 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u32 32),(R Z5391 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2261,Z7022,Z2261,Z2261⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z583,Z4762,Z583,Z583⟩,⟨Z1680,Z5784,Z1680,Z1680⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7246 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3491⟩,⟨⟨(R u96 Z803 96),(R (R Z4942 u78 78) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1894,Z6579,Z1894,Z1894⟩,⟨Z2684,Z7482,Z2684,Z2684⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35074 ok35074)
